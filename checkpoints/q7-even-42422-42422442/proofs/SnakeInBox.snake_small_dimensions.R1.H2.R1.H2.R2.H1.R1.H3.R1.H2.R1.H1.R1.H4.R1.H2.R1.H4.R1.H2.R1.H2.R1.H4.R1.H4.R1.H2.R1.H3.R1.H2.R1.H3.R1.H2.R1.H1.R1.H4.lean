import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s16439 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855355984270085161004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1614019) (lf 9002749779680795328532) (lf 1614019) (lf 1614019)) (lf 136905641320661) (lf 9371657637358869921808)) (node (node (lf 114908697059469) (lf 1080973869248479284) (lf 114908697059469) (lf 114908697059469)) (lf 62127843434573) (lf 3408145) (lf 6346391613663047041048)) (node (node (lf 15369347237) (lf 1116994970491748410) (lf 15369347237) (lf 15369347237)) (lf 778333) (lf 3375481) (lf 7600977376260437671960)) (node (node (lf 93696104730989123407855638) (lf 9150539936938691559502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16175145189) (lf 900827140072210486) (lf 900806795214782494))) (node (node (node (lf 10000343173) (lf 1144008871808827436) (lf 10000343173) (lf 10000343173)) (node (lf 44535120453701) (lf 9002812838871671652388) (lf 44535120453701) (lf 44535120453701)) (lf 16577781943) (lf 1143993478645399568)) (node (node (lf 12282175639) (lf 116556554731572) (lf 12282175639) (lf 12282175639)) (lf 16174948553) (lf 3522847) (lf 7600833261072361553944)) (node (node (lf 1053944578863022218) (lf 954876376337989696) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 137453047988378) (lf 107212047810576) (lf 1116976278794076184)) (node (node (lf 35737953542169) (lf 9372063014101892137072) (lf 35737953542169) (lf 35737953542169)) (lf 15772246187) (lf 131954482479168) (lf 1116979577328959518))) (node (node (node (lf 7379382255801213173892) (lf 1080976068271767598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 5167996939) (lf 8523833403) (lf 7822257235954015617040)) (node (node (lf 1269907) (lf 9150503894947532996662) (lf 1269907) (lf 1269907)) (lf 729171) (lf 3375433) (lf 1080947480969248792)) (node (node (lf 61026184060967) (lf 9150503904843137646664) (lf 61026184060967) (lf 61026184060967)) (lf 1876163) (lf 107212584779800) (lf 86865713987614)) (node (node (lf 105015911211163) (lf 1062937482117349384) (lf 105015911211163) (lf 105015911211163)) (lf 69826572574799) (lf 1117005970372755534) (lf 94562295382060))) (node (node (node (lf 43433863553039) (lf 900822184887795764) (lf 43433863553039) (lf 43433863553039)) (lf 100948774286038799349235726) (lf 140204243271870) (lf 9150503874056812068880)) (node (node (lf 105014166282383) (lf 7822320309438543102010) (lf 105014166282383) (lf 105014166282383)) (lf 2023575) (lf 3375445) (lf 837753101896597528)) (node (node (lf 1089973376418857106) (lf 9372062992111659581512) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7449927719) (lf 1080971123556745246) (lf 837756396404949022)) (node (node (lf 69823216705567) (lf 6493920524759159963662) (lf 69823216705567) (lf 69823216705567)) (lf 132507192107185) (lf 684626312492679184) (lf 9150422824656682041388)))) (node (node (node (node (lf 1335429) (lf 8855364991469339918380) (lf 1335429) (lf 1335429)) (node (lf 46734412161093) (lf 8707745989688981749780) (lf 46734412161093) (lf 46734412161093)) (lf 134706416615636) (lf 774698305040252944)) (node (node (lf 12013723795) (lf 927853678659469364) (lf 12013723795) (lf 12013723795)) (lf 62127843434513) (lf 3522833) (lf 7526983234382605828120)) (node (node (lf 1035927981061849222) (lf 927851479636181056) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 680011) (lf 3219847) (lf 918817895189413912)) (node (node (lf 105015642841239) (lf 1080977168588996686) (lf 105015642841239) (lf 105015642841239)) (lf 16712081641) (lf 1144021519950659638) (lf 918821193724297246))) (node (node (node (lf 13221666949) (lf 136347495333934) (lf 13221666949) (lf 13221666949)) (node (lf 57729259970569) (lf 7231916403891613597738) (lf 57729259970569) (lf 57729259970569)) (lf 8121131065) (lf 918813493921480720)) (node (node (lf 6715326495144419672198) (lf 136347764326452) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 696403) (lf 3359031) (lf 774702707113295896)) (node (node (lf 59926672416811) (lf 1144027563506122816) (lf 59926672416811) (lf 59926672416811)) (lf 778319) (lf 918841536031588368) (lf 774706000816341022)) (node (node (lf 12416639129) (lf 950356287928270862) (lf 12416639129) (lf 12416639129)) (lf 68727060930605) (lf 13087244352) (lf 819749693805674540))) (node (node (node (lf 13624500363) (lf 113258019799086) (lf 13624500363) (lf 13624500363)) (lf 8634004080183119200394) (lf 16846315707) (lf 900799095143661584)) (node (node (lf 10805797005) (lf 9150666024534118629430) (lf 10805797005) (lf 10805797005)) (lf 680007) (lf 3539273) (lf 7527091320773662916632)) (node (node (lf 62126769446959) (lf 8855365006862502707272) (lf 62126769446959) (lf 62126769446959)) (lf 1925315) (lf 1080953530968047640) (lf 954849988058710046)) (node (node (lf 1564735) (lf 8707745983091911983112) (lf 1564735) (lf 1564735)) (lf 140203907735783) (lf 1117009268907638868) (lf 954857684640104492))) (node (node (node (lf 711647915559436422) (lf 1144016568389681204) (lf 711647915559436422) (lf 711647915559436422)) (lf 131405666967755) (lf 8523849793) (lf 927820696397660176)) (node (node (lf 855771350710796430) (lf 9371846811632964010042) (lf 855771350710796430) (lf 855771350710796430)) (lf 8120901717) (lf 3490133) (lf 927825091357048856)) (node (node (lf 64325255864371) (lf 9371873843126332932172) (lf 64325255864371) (lf 64325255864371)) (lf 16040911015) (lf 1080958479508570156) (lf 900806791725056030)) (node (node (lf 69823216607263) (lf 7010528438015769264142) (lf 69823216607263) (lf 69823216607263)) (lf 132507057856689) (lf 8855121781696298680336) (lf 927836086473326636)))) (node (node (node (node (lf 1335431) (lf 8855392013067104190508) (lf 1335431) (lf 1335431)) (node (lf 8412634141899923931268) (lf 1044942876427747396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523800631) (lf 9150359758868735950864)) (node (node (lf 46732801155093) (lf 1144026463994478644) (lf 46732801155093) (lf 46732801155093)) (lf 62127843385361) (lf 3473689) (lf 9150296712871999160344)) (node (node (lf 15637815433) (lf 109959484866624) (lf 15637815433) (lf 15637815433)) (lf 614427) (lf 3441021) (lf 9150512885654113337368)) (node (node (lf 9076626847213796245654) (lf 1144027563506499662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449960491) (lf 1116999922454822970) (lf 927828392979054622))) (node (node (node (lf 10134610055) (lf 100063880069166) (lf 10134610055) (lf 10134610055)) (node (lf 99135754527527676485861384) (lf 8707691961886615994416) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1121531563521933528) (lf 79173159125008)) (node (node (lf 10330573028832560988180) (lf 900819985864589366) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1744981) (lf 3391803) (lf 1080947480969199640)) (node (node (lf 26941055082509) (lf 1144030862041055296) (lf 26941055082509) (lf 26941055082509)) (lf 1769680) (lf 1080971122617221136) (lf 774706005648179230)) (node (node (lf 11584834533905444192282) (lf 6272523563778688778248) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132507057823949) (lf 1117002671837872200) (lf 918828887084220460))) (node (node (node (lf 11610988683) (lf 131949717749806) (lf 11610988683) (lf 11610988683)) (lf 100344827939109294114947084) (lf 2089087) (lf 1080943082922835984)) (node (node (lf 87971266199692) (lf 900822184887844922) (lf 87971266199692) (lf 87971266199692)) (lf 974871) (lf 3490125) (lf 819738703387082776)) (node (node (lf 62126769446929) (lf 8855392028460266979400) (lf 62126769446929) (lf 62126769446929)) (lf 15906709733) (lf 89620399226904) (lf 1144001175226843166)) (node (node (lf 69823350956091) (lf 8707601870102859120652) (lf 69823350956091) (lf 69823350956091)) (lf 1080995317913796814) (lf 131954482577520) (lf 819749694476828716))) (node (node (node (lf 927828394321764486) (lf 116553870213172) (lf 927828394321764486) (lf 927828394321764486)) (lf 131405532717199) (lf 8389599345) (lf 954842294161932304)) (node (node (lf 1319065) (lf 7822347331036307374138) (lf 1319065) (lf 1319065)) (lf 8120901657) (lf 3473751) (lf 83571205734424)) (node (node (lf 31339638464533) (lf 9371900864724097204300) (lf 31339638464533) (lf 31339638464533)) (lf 1908841) (lf 107214866432046) (lf 1080950779504230430)) (node (node (lf 140200551833759) (lf 7010564466812788293646) (lf 140200551833759) (lf 140200551833759)) (lf 1085498367919587504) (lf 711647909451644944) (lf 94566322012204)))) (node (node (node (node (lf 1597579) (lf 1080958476891324460) (lf 1597579) (lf 1597579)) (node (lf 4899528711) (lf 8707628904894762926116) (lf 4899528711) (lf 4899528711)) (lf 17114783987) (lf 79169132544016)) (node (node (lf 1237015) (lf 113258019799092) (lf 1237015) (lf 1237015)) (lf 14027448465) (lf 3408159) (lf 6715389545532692463640)) (node (node (lf 1044936280432214152) (lf 1080976068271767616) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 2056403) (lf 3539327) (lf 954846692208443416)) (node (node (lf 66524279136309) (lf 1117009264142909524) (lf 66524279136309) (lf 66524279136309)) (lf 16846282987) (lf 109964249595968) (lf 9371900839435329765406))) (node (node (node (lf 13356032135) (lf 116553870213166) (lf 13356032135) (lf 13356032135)) (node (lf 8560262142083443769540) (lf 9002893914660080746552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1121530463204868280) (lf 8855256889685120040976)) (node (node (lf 119307817394313) (lf 100063880151094) (lf 119307817394313) (lf 119307817394313)) (lf 102762974708232082422267924) (lf 3440961) (lf 900803493190074392)) (node (node (lf 11879686309) (lf 136347764326464) (lf 11879686309) (lf 11879686309)) (lf 14497218720) (lf 107212584632344) (lf 86865713938462)) (node (node (lf 12819325107) (lf 8707529810309797806088) (lf 12819325107) (lf 12819325107)) (lf 1080994218401956012) (lf 1080976073842098252) (lf 1116987273641312300))) (node (node (node (lf 1171471) (lf 1116992771199516724) (lf 1171471) (lf 1171471)) (lf 1062963875027697804) (lf 140204578889919) (lf 9150485859658302554128)) (node (node (lf 10551960982613777399822) (lf 1080966172667019322) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 2023641) (lf 3440975) (lf 7600896311467144855576)) (node (node (lf 32439284441139) (lf 9150666034429723279432) (lf 32439284441139) (lf 32439284441139)) (lf 15906676933) (lf 878304192522305566) (lf 7527091324072197799966)) (node (node (lf 35738356146207) (lf 6789194529629104635916) (lf 35738356146207) (lf 35738356146207)) (lf 7584210993) (lf 139651063988348) (lf 9150404810258172526636))) (node (node (node (lf 10035389073414974177288) (lf 139646432968756) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1071971074416656526) (lf 3326211) (lf 9372026932528314974224)) (node (node (lf 1351843) (lf 954865383906115642) (lf 1351843) (lf 1351843)) (lf 2040025) (lf 3539291) (lf 8855337958876459368472)) (node (node (lf 11363716797751741530132) (lf 1117004866096398412) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16175145191) (lf 13086752820) (lf 7527172388865490616350)) (node (node (lf 4362592313) (lf 8781505941087655018510) (lf 4362592313) (lf 4362592313)) (lf 68727597867093) (lf 7822131135164449013776) (lf 8855337969871575646252))))) (node (node (node (node (node (lf 1106053) (lf 9150503889449974857772) (lf 1106053) (lf 1106053)) (node (lf 1630403) (lf 6789203541226405904404) (lf 1630403) (lf 1630403)) (lf 136905641205973) (lf 774698303832293392)) (node (node (lf 114908697059465) (lf 1117002666804314164) (lf 114908697059465) (lf 114908697059465)) (lf 44535523155985) (lf 3440913) (lf 711652307498156056)) (node (node (lf 1026915284114751620) (lf 9372062984415078187066) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 761931) (lf 3408249) (lf 7822338305145354944536)) (node (node (lf 101717107957911) (lf 954876379022393422) (lf 101717107957911) (lf 101717107957911)) (lf 136904835899593) (lf 918841538581725238) (lf 9371846796239801221150))) (node (node (node (lf 13221568645) (lf 4295393326) (lf 13221568645) (lf 13221568645)) (node (lf 57729259987013) (lf 8707691955289546227748) (lf 57729259987013) (lf 57729259987013)) (lf 8121147497) (lf 837748699420852240)) (node (node (lf 10671546515) (lf 1117024657037197364) (lf 10671546515) (lf 10671546515)) (lf 14027399313) (lf 3211559) (lf 7822194189957278826520)) (node (node (lf 1417261) (lf 1080977167783411776) (lf 1417261) (lf 1417261)) (lf 6241820749) (lf 878301992559493136) (lf 9372062965723380514840)) (node (node (lf 66524816023605) (lf 1144046255204171888) (lf 66524816023605) (lf 66524816023605)) (lf 9224444023324234301610) (lf 136352529055808) (lf 9372062969021915398174))) (node (node (node (lf 10403045515) (lf 112158508154926) (lf 10403045515) (lf 10403045515)) (lf 13893214411) (lf 17114816755) (lf 8855274904083629555728)) (node (node (lf 1269899) (lf 7822347328837284118582) (lf 1269899) (lf 1269899)) (lf 778329) (lf 3408201) (lf 1116976278525083672)) (node (node (lf 61026049810471) (lf 918844283468480584) (lf 61026049810471) (lf 61026049810471)) (lf 1990887) (lf 900827138058944536) (lf 900806791724957726)) (node (node (lf 138001528610987) (lf 8707601867903835865096) (lf 138001528610987) (lf 138001528610987)) (lf 62129856700463) (lf 113262784905294) (lf 900814488306352172))) (node (node (node (lf 43433863667727) (lf 1080966172666970164) (lf 43433863667727) (lf 43433863667727)) (lf 100949364644900102929465358) (lf 1148555360443678910) (lf 918813497142902800)) (node (node (lf 720663361889681550) (lf 8855337977568157040698) (lf 720663361889681550) (lf 720663361889681550)) (lf 1108004269683425430) (lf 3391829) (lf 9371783742546483036184)) (node (node (lf 8929061901273685835922) (lf 1144024264971616328) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040927463) (lf 1116999920575774750) (lf 7822257243650597011486)) (node (node (lf 34638307647519) (lf 8707529813608332689422) (lf 34638307647519) (lf 34638307647519)) (lf 132507192074449) (lf 7379382255796850196496) (lf 837764097012875308)))) (node (node (node (node (lf 1597573) (lf 9150512896649229615148) (lf 1597573) (lf 1597573)) (node (lf 125908377247941) (lf 882806692772347960) (lf 125908377247941) (lf 125908377247941)) (lf 136355885383892) (lf 7600833256674315042832)) (node (node (lf 1220629) (lf 1080976068271767604) (lf 1220629) (lf 1220629)) (lf 62127843418185) (lf 3375385) (lf 7600770210677578252312)) (node (node (lf 15637815461) (lf 954873077803057216) (lf 15637815461) (lf 15637815461)) (lf 1007699) (lf 3375485) (lf 9371864807339775852568)) (node (node (lf 135802505322675) (lf 9372026966613175435342) (lf 135802505322675) (lf 135802505322675)) (lf 16175145161) (lf 107214866481210) (lf 9371864810638310735902))) (node (node (node (lf 13221798021) (lf 8321925166) (lf 13221798021) (lf 13221798021)) (node (lf 99135754527527676485877828) (lf 8707655929791062081578) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8121032761) (lf 927820693310439440)) (node (node (lf 1253401) (lf 1144050653250650164) (lf 1253401) (lf 1253401)) (lf 1745107) (lf 3408183) (lf 9371720692151699734552)) (node (node (lf 24741897609229) (lf 1080980466318344256) (lf 24741897609229) (lf 24741897609229)) (lf 1040479) (lf 954852740864573456) (lf 774706001621647390)) (node (node (lf 16711622839) (lf 1098979471933562936) (lf 16711622839) (lf 16711622839)) (lf 62129722466349) (lf 139651063988288) (lf 837764092583591980))) (node (node (node (lf 1155085) (lf 1080980466318344238) (lf 1155085) (lf 1155085)) (lf 100344827939109294114947140) (lf 16846250171) (lf 918813493921579024)) (node (node (lf 1319067) (lf 1080963974449463350) (lf 1319067) (lf 1319067)) (lf 679959) (lf 3375437) (lf 7822239225953552613400)) (node (node (lf 62125695688721) (lf 9150512912042392404040) (lf 62125695688721) (lf 62125695688721)) (lf 1990851) (lf 1080971123154092056) (lf 1080950779504132126)) (node (node (lf 35738356244535) (lf 6272631652368769122316) (lf 35738356244535) (lf 35738356244535)) (lf 140203907735759) (lf 116561319788628) (lf 1080958476085526572))) (node (node (node (lf 7600770206283894702214) (lf 109955995140148) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 114912858300559) (lf 8523817073) (lf 9371873810140984098832)) (node (node (lf 10805829777) (lf 8855355991966666555450) (lf 10805829777) (lf 10805829777)) (lf 5973385241) (lf 3539285) (lf 954846689523925016)) (node (node (lf 29140480991253) (lf 8855392030659290234956) (lf 29140480991253) (lf 29140480991253)) (lf 16577781927) (lf 1080971124496269356) (lf 918821190502973470)) (node (node (lf 105015911309471) (lf 6567833601843698991118) (lf 105015911309471) (lf 105015911309471)) (lf 132507057660081) (lf 9150269686876188377104) (lf 954857684640202796)))) (node (node (node (node (lf 1597575) (lf 9150539918246993887276) (lf 1597575) (lf 1597575)) (node (lf 8412670170696942895236) (lf 1099005863165591656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114800375) (lf 774698309066784784)) (node (node (lf 14295408787) (lf 954876376337989684) (lf 14295408787) (lf 14295408787)) (lf 14027448525) (lf 3490073) (lf 711652312329994264)) (node (node (lf 15637880969) (lf 1144024264971190336) (lf 15637880969) (lf 15637880969)) (lf 1007643) (lf 3506557) (lf 927825094444171288)) (node (node (lf 1515577) (lf 9150666041026793046100) (lf 1515577) (lf 1515577)) (lf 16040960235) (lf 107214866972730) (lf 8855392005370522796062))) (node (node (node (lf 11208351879) (lf 1080966172666970158) (lf 11208351879) (lf 11208351879)) (node (lf 114912455614661) (lf 9002839867066505691184) (lf 114912455614661) (lf 114912455614661)) (lf 1121531563521933496) (lf 1143993478645448720)) (node (node (lf 84628054252196339615170568) (lf 918834384642506806) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 102762974726248130400632900) (lf 3350935) (lf 83571205586968)) (node (node (lf 59926672416805) (lf 1117024657037197376) (lf 59926672416805) (lf 59926672416805)) (lf 14497218720) (lf 1116999919636250640) (lf 9371720695450234617886)) (node (node (lf 11585104751532957909034) (lf 6493884492663606050824) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 132507057627309) (lf 109964250021960) (lf 927836086473179180))) (node (node (node (lf 95117487743109) (lf 136347764326446) (lf 95117487743109) (lf 95117487743109)) (lf 100344827939109294114897932) (lf 8523800687) (lf 1116971880478670864)) (node (node (lf 1302559) (lf 918836583665762362) (lf 1302559) (lf 1302559)) (lf 103367511432038938879508502) (lf 3539277) (lf 837753097870065688)) (node (node (lf 11879686289) (lf 9150539933640156676168) (lf 11879686289) (lf 11879686289)) (lf 16443580645) (lf 107212585271320) (lf 6863008537417445982238)) (node (node (lf 35738356211759) (lf 6494019602851450667020) (lf 35738356211759) (lf 35738356211759)) (lf 1144045712696983758) (lf 1144046259834699888) (lf 7379517379178834346028))) (node (node (node (lf 927828394254614662) (lf 131948912050228) (lf 927828394254614662) (lf 927828394254614662)) (lf 131405532684431) (lf 8389599297) (lf 9371900831738748370960)) (node (node (lf 1319057) (lf 8855364999165921312826) (lf 1319057) (lf 1319057)) (lf 1777877) (lf 3539287) (lf 1143997876692058136)) (node (node (lf 64325255864357) (lf 9150666036628746534988) (lf 64325255864357) (lf 64325255864357)) (lf 66528037642313) (lf 13087244334) (lf 1116979577060065310)) (node (node (lf 105015844192414) (lf 8707664921597154050062) (lf 105015844192414) (lf 105015844192414)) (lf 16443662515) (lf 6715326490739862650896) (lf 1144008871808335916)))) (node (node (node (node (lf 1597587) (lf 9372026947921477763116) (lf 1597587) (lf 1597587)) (node (lf 15503843527) (lf 6789194542823244169252) (lf 15503843527) (lf 15503843527)) (lf 16577880247) (lf 954842291477266448)) (node (node (lf 2080579607) (lf 1144027563506122804) (lf 2080579607) (lf 2080579607)) (lf 14027432137) (lf 3440927) (lf 774702703086764056)) (node (node (lf 32438747504683) (lf 1117004865827602496) (lf 32438747504683) (lf 32438747504683)) (lf 2056395) (lf 774708755769425936) (lf 9150666008041444212760)) (node (node (lf 35737953558553) (lf 9372062998708729348180) (lf 35737953558553) (lf 35737953558553)) (lf 16040943819) (lf 112163272884288) (lf 9150666011339979096094))) (node (node (node (lf 1122313) (lf 136347495432238) (lf 1122313) (lf 1122313)) (node (lf 7969930299079227113608) (lf 9003074058645175894072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2056315) (lf 819734305340571664)) (node (node (lf 1269787) (lf 1144014369366474806) (lf 1269787) (lf 1269787)) (lf 1098997070630109380) (lf 3473729) (lf 918817891967991832)) (node (node (lf 15906250925) (lf 1144050653250650176) (lf 15906250925) (lf 15906250925)) (lf 1892581) (lf 89620398637080) (lf 954849988058660894)) (node (node (lf 12819325099) (lf 792721504474628104) (lf 12819325099) (lf 12819325099)) (lf 1067481769849749676) (lf 1117004870861127756) (lf 94566321864748))) (node (node (node (lf 43431850270731) (lf 100063880069172) (lf 43431850270731) (lf 43431850270731)) (lf 1062963875027648652) (lf 140204578824383) (lf 900799098633388048)) (node (node (lf 10551960982613777367054) (lf 1116994970222854202) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1777815) (lf 3457359) (lf 7822257240352062128152)) (node (node (lf 133603213631667) (lf 1080973870054113352) (lf 133603213631667) (lf 133603213631667)) (lf 16443547845) (lf 89620801388574) (lf 7822239229252087496734)) (node (node (lf 69823350956063) (lf 8707655913298387664908) (lf 69823350956063) (lf 69823350956063)) (lf 7584194665) (lf 5829855753602429288464) (lf 819749698503360556))) (node (node (node (lf 10035389090457605750796) (lf 918844280247222324) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1071970524325265550) (lf 3514795) (lf 1116971880747565072)) (node (node (lf 1368227) (lf 9150666026733141884986) (lf 1368227) (lf 1368227)) (lf 1777817) (lf 3514795) (lf 9150485864056349065240)) (node (node (lf 31339772796967) (lf 9372062994310682837068) (lf 31339772796967) (lf 31339772796967)) (lf 136904835915977) (lf 113260637044788) (lf 7822320294045380313118)) (node (node (lf 4362592305) (lf 7674728318260832927758) (lf 4362592305) (lf 4362592305)) (lf 68727597867061) (lf 8855148803294062952464) (lf 9150485875051465343020))))) (node (node (node (node (node (lf 1138821) (lf 918828890305691692) (lf 1138821) (lf 1138821)) (node (lf 1663171) (lf 9002812830075578630164) (lf 1663171) (lf 1663171)) (lf 136355885498596) (lf 774698304234946576)) (node (node (lf 97317584773263) (lf 109959484866612) (lf 97317584773263) (lf 97317584773263)) (lf 62127843434569) (lf 3457297) (lf 711652308303462424)) (node (node (lf 10847144907794593103878) (lf 1144016568390221882) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1007709) (lf 3449251) (lf 8855355973274968883224)) (node (node (lf 105015777091735) (lf 9371900865823608832078) (lf 105015777091735) (lf 105015777091735)) (lf 16712016101) (lf 1080963977066709046) (lf 7822338308443889827870))) (node (node (node (lf 13221601413) (lf 112155286732846) (lf 13221601413) (lf 13221601413)) (node (lf 40136939708425) (lf 9002839860469435924516) (lf 40136939708425) (lf 40136939708425)) (lf 8121147449) (lf 79169132593168)) (node (node (lf 10671546503) (lf 131949717749812) (lf 10671546503) (lf 10671546503)) (lf 16174948497) (lf 3195179) (lf 8855211858086892765208)) (node (node (lf 26941055131685) (lf 1117005965339246656) (lf 26941055131685) (lf 26941055131685)) (lf 8389369941) (lf 878304191582781456) (lf 1143997876692549656)) (node (node (lf 66524279119897) (lf 1144050653250683000) (lf 66524279119897) (lf 66524279119897)) (lf 1941613) (lf 8322023459) (lf 1144001175227432990))) (node (node (node (lf 11476787339) (lf 954876376337989678) (lf 11476787339) (lf 11476787339)) (lf 13758980235) (lf 17114816747) (lf 9150422809263519252496)) (node (node (lf 1532059) (lf 8855364996966898057270) (lf 1532059) (lf 1532059)) (lf 974937) (lf 3424585) (lf 83571205636120)) (node (node (lf 1450033) (lf 9371864833728054919240) (lf 1450033) (lf 1450033)) (lf 1892547) (lf 918823944382414872) (lf 918821190502875166)) (node (node (lf 1532077) (lf 8707664918298619166728) (lf 1532077) (lf 1532077)) (lf 69826438094895) (lf 1144027568137027662) (lf 918828887084269612))) (node (node (node (lf 87420906365067) (lf 1116994970222805044) (lf 87420906365067) (lf 87420906365067)) (lf 100949364644900102929432590) (lf 8523849849) (lf 9371864802941729341456)) (node (node (lf 855771900802187414) (lf 9150485882748046737466) (lf 855771900802187414) (lf 855771900802187414)) (lf 1777753) (lf 3424597) (lf 900803493190172696)) (node (node (lf 31339638579237) (lf 7822347340931912024140) (lf 31339638579237) (lf 31339638579237)) (lf 15638257863) (lf 107212987924510) (lf 8855274911780210950174)) (node (node (lf 69823216672815) (lf 8707601871202370748430) (lf 69823216672815) (lf 69823216672815)) (lf 132507192074417) (lf 7526956208386795044880) (lf 900814488306450476)))) (node (node (node (node (lf 1138823) (lf 927836089560449068) (lf 1138823) (lf 1138823)) (node (lf 8412670172896167502018) (lf 1044936279357980728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023543) (lf 7822194185559232315408)) (node (node (lf 46730922074131) (lf 1117004865827602484) (lf 46730922074131) (lf 46730922074131)) (lf 44535388905489) (lf 3408153) (lf 7822131139562495524888)) (node (node (lf 12416589961) (lf 1080973869248479296) (lf 12416589961) (lf 12416589961)) (lf 679963) (lf 3391869) (lf 7822347312344609701912)) (node (node (lf 105015642742935) (lf 1117005965608026190) (lf 105015642742935) (lf 105015642742935)) (lf 16712016073) (lf 900827140340645946) (lf 7822347315643144585246))) (node (node (node (lf 2617319431) (lf 837769590141796398) (lf 2617319431) (lf 2617319431)) (node (lf 99135164195684672269221896) (lf 8707691958588081111082) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 113643491687329514818043960) (lf 1080943082922737680)) (node (node (lf 10330428896601853558792) (lf 139646433460276) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1728707) (lf 3506487) (lf 83567179055128)) (node (node (lf 59926403964965) (lf 1117009263874179136) (lf 59926403964965) (lf 59926403964965)) (lf 778271) (lf 954870333050617872) (lf 8855211861385427648542)) (node (node (lf 16711622809) (lf 1062965523690389572) (lf 16711622809) (lf 16711622809)) (lf 68726792233005) (lf 918844288233209928) (lf 94562295332908))) (node (node (node (lf 42334217707533) (lf 1117009263874179118) (lf 42334217707533) (lf 42334217707533)) (lf 100344237589254090412032012) (lf 8389566573) (lf 927820693310537744)) (node (node (lf 1319061) (lf 9372026953419035902006) (lf 1319061) (lf 1319061)) (lf 974919) (lf 3391821) (lf 8855256894083166552088)) (node (node (lf 35737416605713) (lf 927851482723237960) (lf 35737416605713) (lf 35737416605713)) (lf 8929278100447367282850) (lf 1116982327987077144) (lf 1116979577059967006)) (node (node (lf 35738356244527) (lf 6493992581253686394892) (lf 35738356244527) (lf 35738356244527)) (lf 140203773485263) (lf 1117024659922944112) (lf 1116987273641361452))) (node (node (node (lf 927820697673220230) (lf 112155286831156) (lf 927820697673220230) (lf 927820697673220230)) (lf 114912858267791) (lf 8523817025) (lf 8855391997673941401616)) (node (node (lf 1319071) (lf 9150503897146556252218) (lf 1319071) (lf 1319071)) (lf 8120901705) (lf 3359063) (lf 1080947480969347096)) (node (node (lf 64324987412517) (lf 9150539935839179931724) (lf 64324987412517) (lf 64324987412517)) (lf 15503777959) (lf 94568939749420) (lf 927828389891932190)) (node (node (lf 140200551866551) (lf 7010555459613533536270) (lf 140200551866551) (lf 140200551866551)) (lf 132506789224625) (lf 684626316519211024) (lf 1080958476085624876)))) (node (node (node (node (lf 1204363) (lf 954857687324721196) (lf 1204363) (lf 1204363)) (node (lf 5302198343) (lf 6494019616045590200356) (lf 5302198343) (lf 5302198343)) (lf 16712130791) (lf 9371720687753653223440)) (node (node (lf 14295408773) (lf 1080977167783411764) (lf 14295408773) (lf 14295408773)) (lf 14027448521) (lf 3522841) (lf 9371657641756916432920)) (node (node (lf 1044931881714614408) (lf 927853678659469376) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 104576584825608356753915930) (lf 3383707) (lf 9371873814539030609944)) (node (node (lf 35737953558581) (lf 1080980467123880020) (lf 35737953558581) (lf 35737953558581)) (lf 16846266603) (lf 1144021520219095098) (lf 9150539910550412492830))) (node (node (node (lf 13355835527) (lf 102262903357486) (lf 13355835527) (lf 13355835527)) (node (lf 128107132035269) (lf 8707746005082144538672) (lf 128107132035269) (lf 128107132035269)) (lf 1121531563521802424) (lf 819734301314039824)) (node (node (lf 10330573028832560988168) (lf 1080963973643763766) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 102762089264516544363790356) (lf 3375425) (lf 819738698689445912)) (node (node (lf 59926672416781) (lf 131949717749824) (lf 59926672416781) (lf 59926672416781)) (lf 1769632) (lf 107212048400400) (lf 819741997224280094)) (node (node (lf 11585104751532957909018) (lf 8707493781512778776584) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1080994218402152652) (lf 954875282128011340) (lf 954857684640055340))) (node (node (node (lf 11610988677) (lf 100059853537332) (lf 11610988677) (lf 11610988677)) (lf 114912724082885) (lf 8523735103) (lf 79173159223312)) (node (node (lf 10551960965571011592206) (lf 927843783054721082) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1777875) (lf 3359055) (lf 7379535382582227583000)) (node (node (lf 16174686381) (lf 954873080487510088) (lf 16174686381) (lf 16174686381)) (lf 15638241477) (lf 1144021517937393688) (lf 819741997895434270)) (node (node (lf 35738356211743) (lf 6789167508031340363788) (lf 35738356211743) (lf 35738356211743)) (lf 1974385) (lf 136352529088632) (lf 7527091331768779194412))) (node (node (node (lf 1187857) (lf 136347495432244) (lf 1187857) (lf 1187857)) (lf 1071971074416656582) (lf 8389533761) (lf 9150666003643397701648)) (node (node (lf 319523) (lf 927843786141843514) (lf 319523) (lf 319523)) (lf 16711885013) (lf 3359067) (lf 7527172385566955733016)) (node (node (lf 64325255864341) (lf 1080976069077368908) (lf 64325255864341) (lf 64325255864341)) (lf 13282196226605860044900) (lf 139651063988270) (lf 86869740617758)) (node (node (lf 139650796044446) (lf 7010591488410552565774) (lf 139650796044446) (lf 139650796044446)) (lf 9224480056519836713138) (lf 711647910256951312) (lf 7527172396562072010796)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116987273910353964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 13893165191) (lf 8707655926492527198244) (lf 13893165191) (lf 13893165191)) (lf 17114783975) (lf 1116971880478523408)) (node (node (lf 3691192343) (lf 1080980466318344244) (lf 3691192343) (lf 3691192343)) (lf 16174948557) (lf 3473695) (lf 7379472332187444281368)) (node (node (lf 90068884478223274941366282) (lf 112158508154944) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1663131) (lf 878296495001272336) (lf 1080947481775046680)) (node (node (lf 66524816023607) (lf 1144030862041382996) (lf 66524816023607) (lf 66524816023607)) (lf 16040943787) (lf 113262784528448) (lf 1080950780309930014))) (node (node (node (lf 40133852274697) (lf 8322023470) (lf 40133852274697) (lf 40133852274697)) (lf 1663051) (lf 8523849851) (lf 9371765723749927010320)) (node (node (lf 3959676955) (lf 8855337975369133785142) (lf 3959676955) (lf 3959676955)) (lf 972894631594852500) (lf 3506497) (lf 927825091356950552)) (node (node (lf 11611185293) (lf 139646433460288) (lf 11611185293) (lf 11611185293)) (lf 1925349) (lf 878301993096364056) (lf 1080950779504082974)) (node (node (lf 16845889723) (lf 828750301493657608) (lf 16845889723) (lf 16845889723)) (lf 1080994217999302828) (lf 112163273277516) (lf 1144008871808188460))) (node (node (node (lf 25840603766799) (lf 1144014369366392884) (lf 25840603766799) (lf 25840603766799)) (lf 1695823) (lf 140204511772910) (lf 9371846788543219826704)) (node (node (lf 86441664369572064459407374) (lf 102262903406650) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 2023635) (lf 3490127) (lf 8855274908481676066840)) (node (node (lf 837769598262853778) (lf 9372026963314640552008) (lf 837769598262853778) (lf 837769598262853778)) (lf 16443547813) (lf 107212987432990) (lf 8855256897381701435422)) (node (node (lf 34638576148511) (lf 8707691942095406694412) (lf 34638576148511) (lf 34638576148511)) (lf 7584161841) (lf 684626311284719632) (lf 9371765739143089799212))) (node (node (node (lf 10035389090457605750792) (lf 927851479636181044) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1712209) (lf 3547567) (lf 9372062961325334003728)) (node (node (lf 1400995) (lf 1080966173472718906) (lf 1400995) (lf 1400995)) (lf 16711885001) (lf 3342697) (lf 900803496679899160)) (node (node (lf 93694038668630720082395158) (lf 1144026463994871884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16712016103) (lf 131954482479156) (lf 8855337962174994251806)) (node (node (lf 4362543153) (lf 6567779561946705330196) (lf 4362543153) (lf 4362543153)) (lf 66528305913909) (lf 9150296708473952649232) (lf 900814491796176940))))) (node (node (node (node (node (lf 1204357) (lf 9371864818334892130348) (lf 1204357) (lf 1204357)) (node (lf 1613893) (lf 9002839851673342902292) (lf 1613893) (lf 1613893)) (lf 136355885498580) (lf 6715389541134645952528)) (node (node (lf 6493974569610265067656) (lf 1144024264971190324) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 44535523123217) (lf 3490065) (lf 7379409281792660979736)) (node (node (lf 15503646887) (lf 918844280247222336) (lf 15503646887) (lf 15503646887)) (lf 761883) (lf 3539321) (lf 9150503878454858579992)) (node (node (lf 135802505339063) (lf 9150666037728258162766) (lf 135802505339063) (lf 135802505339063)) (lf 136905372803273) (lf 1080971125167358006) (lf 8855355976573503766558))) (node (node (node (lf 11074183301) (lf 131948911951918) (lf 11074183301) (lf 11074183301)) (node (lf 57729259986953) (lf 6789194546121779052586) (lf 57729259986953) (lf 57729259986953)) (lf 8121131113) (lf 900799095143563280)) (node (node (lf 12282224791) (lf 1144046255204073524) (lf 12282224791) (lf 12282224791)) (lf 8855378520966094717072) (lf 3506485) (lf 9150359763266782461976)) (node (node (lf 26941055131661) (lf 113258019799104) (lf 26941055131661) (lf 26941055131661)) (lf 8389369933) (lf 107212047908880) (lf 774706000413687838)) (node (node (lf 66524816023577) (lf 950356287794053132) (lf 66524816023577) (lf 66524816023577)) (lf 68727060930637) (lf 8322048064) (lf 94561490026540))) (node (node (node (lf 13624270987) (lf 1080977167783411758) (lf 13624270987) (lf 13624270987)) (lf 15772278987) (lf 17114816699) (lf 837748703850086416)) (node (node (lf 12550660251) (lf 927841587118587958) (lf 12550660251) (lf 12550660251)) (lf 729111) (lf 3457353) (lf 819738699360550936)) (node (node (lf 35737416622097) (lf 7822347338732888768584) (lf 35737416622097) (lf 35737416622097)) (lf 1990891) (lf 918841536568459288) (lf 927828389891833886)) (node (node (lf 1523884) (lf 7231952413996934955016) (lf 1523884) (lf 1523884)) (lf 140203907735787) (lf 1080980471888609364) (lf 927836086473228332))) (node (node (node (lf 87420906365063) (lf 102262903357492) (lf 87420906365063) (lf 87420906365063)) (lf 100949364644899552838074382) (lf 8523849841) (lf 7822347307946563190800)) (node (node (lf 855771900802187406) (lf 900822188377571386) (lf 855771900802187406) (lf 855771900802187406)) (lf 5973385289) (lf 3473749) (lf 918817891968090136)) (node (node (lf 31339638579221) (lf 927853681746493516) (lf 31339638579221) (lf 31339638579221)) (lf 16040911047) (lf 1144021518340046878) (lf 837756400431480862)) (node (node (lf 69823216672799) (lf 7010510423617259749390) (lf 69823216672799) (lf 69823216672799)) (lf 132507191877809) (lf 7600743184681767469072) (lf 918828887084367916)))) (node (node (node (node (lf 1204359) (lf 9371873825534146887724) (lf 1204359) (lf 1204359)) (node (lf 7822338331541218279556) (lf 1098979474886524984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121147447) (lf 8855211853688846254096)) (node (node (lf 46730922074117) (lf 112158508154932) (lf 46730922074117) (lf 46730922074117)) (lf 62127843418129) (lf 3424537) (lf 8855148807692109463576)) (node (node (lf 15637881009) (lf 1117002666804314176) (lf 15637881009) (lf 15637881009)) (lf 1007691) (lf 3416479) (lf 8855364980474223640600)) (node (node (lf 135802505322663) (lf 9372062995410194464846) (lf 135802505322663) (lf 135802505322663)) (lf 9150666052579048063176) (lf 1080971125435793466) (lf 8855364983772758523934))) (node (node (node (lf 9597689991) (lf 1080963973643681838) (lf 9597689991) (lf 9597689991)) (node (lf 99135754527527676485877768) (lf 8707746001783609655338) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905775554745) (lf 1116971880478572560)) (node (node (lf 10330573011789929414664) (lf 8855274924974350483510) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1990867) (lf 3359035) (lf 927825091356901400)) (node (node (lf 59926403964941) (lf 116556554731584) (lf 59926403964941) (lf 59926403964941)) (lf 14564335777) (lf 1080953530431176720) (lf 9150359766565317345310)) (node (node (lf 136351858475160) (lf 6051162634893771505672) (lf 136351858475160) (lf 136351858475160)) (lf 132507057873101) (lf 1080973874818842696) (lf 900814488306303020))) (node (node (node (lf 95117487743115) (lf 1117024657037197358) (lf 95117487743115) (lf 95117487743115)) (lf 100344827885064449117683724) (lf 14020088513050675347548) (lf 954842291477413904)) (node (node (lf 1319053) (lf 1116992771468492854) (lf 1319053) (lf 1319053)) (lf 581655) (lf 3457357) (lf 9150404799263056248856)) (node (node (lf 62125695672337) (lf 9371873840927309676616) (lf 62125695672337) (lf 62125695672337)) (lf 7852597349) (lf 1116999920173121560) (lf 86869740519454)) (node (node (lf 35738356244511) (lf 6789140486433576091660) (lf 35738356244511) (lf 35738356244511)) (lf 140203773452495) (lf 1117024662070427760) (lf 94566321913900))) (node (node (node (lf 927828394321764490) (lf 113254932676660) (lf 927828394321764490) (lf 927828394321764490)) (lf 131405666967695) (lf 8523751489) (lf 9150539902853831098384)) (node (node (lf 10805829777) (lf 918836586887086138) (lf 10805829777) (lf 10805829777)) (lf 5973286937) (lf 3424599) (lf 1116976278525181976)) (node (node (lf 64324987412501) (lf 954875279510765644) (lf 64324987412501) (lf 64324987412501)) (lf 9076870068535266164902) (lf 107213927448620) (lf 954849988058808350)) (node (node (lf 140200551866527) (lf 8707655914397899292686) (lf 140200551866527) (lf 140200551866527)) (lf 1085498367919587536) (lf 9371630615761105649680) (lf 1116987273641459756)))) (node (node (node (node (lf 1335435) (lf 9150666019036560490540) (lf 1335435) (lf 1335435)) (node (lf 6912811079) (lf 6789167521225479897124) (lf 6912811079) (lf 6912811079)) (lf 16712130743) (lf 819734300642885648)) (node (node (lf 954846693886673028) (lf 1117005965339246644) (lf 954846693886673028) (lf 954846693886673028)) (lf 16174948559) (lf 3359007) (lf 774702701878804504)) (node (node (lf 1044936279761125512) (lf 954875276826345536) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1728715) (lf 3473791) (lf 8855392002071987912728)) (node (node (lf 31339772813337) (lf 9372026969911710318676) (lf 31339772813337) (lf 31339772813337)) (lf 15906726091) (lf 109962102112320) (lf 954849990743326750))) (node (node (node (lf 11208417415) (lf 113254932676654) (lf 11208417415) (lf 11208417415)) (node (lf 114912455598217) (lf 9002839868166017318962) (lf 114912455598217) (lf 114912455598217)) (lf 1121531562716496056) (lf 7822239221555506102288)) (node (node (lf 10330573028832560971784) (lf 1116992771199598646) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 102762974726248130400632852) (lf 3408193) (lf 83567179104280)) (node (node (lf 59926403915789) (lf 1144046255204073536) (lf 59926403915789) (lf 59926403915789)) (lf 1704096) (lf 878288798956634136) (lf 837756396002197534)) (node (node (lf 11585104751532957843482) (lf 7674485120582419595272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8855504637150434525356) (lf 954875284275494988) (lf 1080958476085477420))) (node (node (node (lf 13758734477) (lf 1080963973643681844) (lf 13758734477) (lf 13758734477)) (lf 936861435992506508) (lf 115457101795695841518534718) (lf 1143993478645547024)) (node (node (lf 10551960982613777399830) (lf 954865381221597242) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1777863) (lf 3408207) (lf 7527109335172172431384)) (node (node (lf 131953275011216) (lf 9371900862525073948744) (lf 131953275011216) (lf 131953275011216)) (lf 16443613413) (lf 89620801290270) (lf 7379517371482252951582)) (node (node (lf 69823350956087) (lf 8707628891700623392780) (lf 69823350956087) (lf 69823350956087)) (lf 7584211049) (lf 1144050657881211000) (lf 7600878308063751618604))) (node (node (node (lf 9346855575561) (lf 8322023476) (lf 9346855575561) (lf 9346855575561)) (lf 936862535504150670) (lf 8121098305) (lf 1080943083728535568)) (node (node (lf 352291) (lf 8855392020763685584954) (lf 352291) (lf 352291)) (lf 1777865) (lf 3391835) (lf 7600959361861928157208)) (node (node (lf 64324987297813) (lf 9372026965513663807564) (lf 64324987297813) (lf 64324987297813)) (lf 136905372803303) (lf 10939269172) (lf 1144001175226941470)) (node (node (lf 139650796011678) (lf 9002839848374808018958) (lf 139650796011678) (lf 139650796011678)) (lf 2007157) (lf 7526983229984559317008) (lf 7600959372857044434988)))) (node (node (node (node (lf 9463472261) (lf 9372062976718496792620) (lf 9463472261) (lf 9463472261)) (node (lf 8486430125394151096454) (lf 6789203550022498926628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114783927) (lf 79173159075856)) (node (node (lf 3691241495) (lf 1117009263874179124) (lf 3691241495) (lf 3691241495)) (lf 14027432081) (lf 3490079) (lf 7527046284777389129752)) (node (node (lf 1053936882281627786) (lf 1144026463994478656) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 2056347) (lf 89619861766160) (lf 9372026936926361485336)) (node (node (lf 66524279136281) (lf 1117024657305698416) (lf 66524279136281) (lf 66524279136281)) (lf 16846250155) (lf 116561319460928) (lf 9372026940224896368670))) (node (node (node (lf 13490069641) (lf 1080973869248479278) (lf 13490069641) (lf 13490069641)) (lf 5302231115) (lf 8389615675) (lf 837748699823554576)) (node (node (lf 1302683) (lf 8855355989767643299894) (lf 1302683) (lf 1302683)) (lf 1098997070630109332) (lf 3547567) (lf 954846689523826712)) (node (node (lf 8707655931444491223180) (lf 7822338331533634011208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1990885) (lf 878304192119652376) (lf 86869740470302)) (node (node (lf 16845856939) (lf 882793497022201864) (lf 16845856939) (lf 16845856939)) (lf 1957999) (lf 1080977173353726030) (lf 819749693805723692))) (node (node (node (lf 43432789811215) (lf 102258876825652) (lf 43432789811215) (lf 43432789811215)) (lf 100949364644900102929465414) (lf 140204511772862) (lf 7822338300747308433424)) (node (node (lf 88521357615247) (lf 1144016568389730362) (lf 88521357615247) (lf 88521357615247)) (lf 1728663) (lf 3539279) (lf 9150422813661565763608)) (node (node (lf 1089971177395601554) (lf 1117002667073142856) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15369543845) (lf 1080953531370700830) (lf 9150404802561591132190)) (node (node (lf 34638576082975) (lf 8707745985290935238668) (lf 34638576082975) (lf 34638576082975)) (lf 132507192107217) (lf 684626311687372816) (lf 837764092986343468))) (node (node (node (lf 10035389090457605734408) (lf 954873077803057204) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 44535523156041) (lf 3375377) (lf 1143993478646038544)) (node (node (lf 1466531) (lf 9372026955618059157562) (lf 1466531) (lf 1466531)) (lf 16711884953) (lf 3482023) (lf 9371846792941266337816)) (node (node (lf 93696104730989123407855654) (lf 8855392031758801862734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 136905372803301) (lf 878304194132918326) (lf 9150485867354883948574)) (node (node (lf 1441187619047669808) (lf 6789140490831622602772) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 68727329169461) (lf 711647914283483152) (lf 9371846803936382615596))))))
set_option maxRecDepth 524288 in
private def p16439 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x123c1178a8701691f7e3f887ed159a03b402582950fd20a6c3f3823f0fe21fb413e84f50c121a6c395809b00be2aec0e384670fe61eb622384e988be11740e483bf01b6098c212c4db0939088634d8ac1086d060e0488a74815b29cc05640798306131c117404b8fe213d4304869b0a1e1fbc1788ad10fca00f402587e7051a0c9c19882f30fd60fe41048acb056610ac275847d1585012e34d84f50c122b443f2803d159e143c3f782f101da1cac04d832d0fe2119419887f305ae0bcc3d687eb05520c941fc84e90fa212543ef843f017a035424c849b093a292c169848f090a0acc11e80b5040e109412b815f0096088403c44e985e2026c196840f156e122c53584ed09d22aa2568ca9b159d00860108040959f1fc43f6850f159b11c43f747ad80ba1eb2565c23114f20aca564c15f023b126c26c811c958f06ac3e84ac5873209c41244abf813a065c05a4ab7813a067c05a4a45842a098228ac023041d143e17c833084bf145c12f450584120ad412584ff8966139a27ec45d04d20c8227dc32304122adc15a44f589ea13e41528ac489f30be454540a38146007219cc2f7067113de1ad82108817090c13a44078786099219fc40b067e101a27ac0f3066d13ce188826089e329cc057435f85e60cc2015c02b06be040a277c23f04bd133e53982b4899b008401182bc8417082c15d449785020e9c125825f016e132a08ec329157d0416196849681b30cb406c40f581ea041207bc0f702390ae615482b884c30ca413042b785520ada159c2a90565037619680dc81ab0cb406a40db865a036a22bc32b08ad099e194826684cb0ca4132425f8652097a131c32904c5121e27d8486896713fc267448589fe12120afc50502bd0b4e28782d2895f143c26643f38a2a0fca23cc515095d0fd625984fc862b13e418a43f389ea0c52169c4f70629060e27882d282c313cc169415f89de0b4a000c4790001035e04f832d01ad02261f980890306057a08fc0ff02c103f607e811e855f03f4522420d84020832109c2010425042615783f481f703ec08442bd85560af2124c2050491083e100820e84230804108421f8406087a090c0fd0241058e07f816282bf03fc0af4ab985ee2ae2523c2f7148d13a6196844b0486016413a80db079613a43f94a9781e62a5a562c7ef0fda11c43f84ac381da02d404d872a958310c41fb819314ea02443e04abf81aa0c441304abd801e025a557c091155d2aee20984670fe52ae614d833289a3144c27d84d094ef085426e822d14ee133255bca7904552ad6196809b01ad131628284c489c707fc55180b4893f127c27181fe956712d40ff437583e20dd2558c0b709810ad615482b4955f0ff453a4aad842a08ba555c0b708fd2aa610a87e886cb10dc1b282e2954f104c21a44e983d21eb2058c09b016112fe27d84e8891312fc2444aa5815a13562478482816f145426a40ad816e0b1c0564aa3891e12e2550c23d064112ae04d8a7484df09bc0374181830206d425584b18a1e12c254fc2a904120aca254c51509512a7617d833489db145427682d2883b106420e834c95370a8417b83308a2f145c26dc4ff09b52a6601e80b48603103c0cc8300952f0a9419b40c783de031a54ac091015d2a4e0ba80ae95230a741984a8f807a02ba250c4bf0941123e282848e951b1114221834c88c7111c0f78462857f0aac15f42bb85560aea545c0f306692a2652080b086ff026c53e437786fe0dda543c371150b064c21b4a83878e0f241a64067814a019a540c0f11499125e0d0849694eb0bac1548a7489c713ec25e449785520bac04d80910162122c24685150a1e125c27180d7060e0ada0f5c1eb014e031a24ac1ed092929fe05e843f065a027c0ac81dd036a12c4287849901ad1436287850c94fb0cb40e780bd01ad05e60ac817894f708c453cc4e314ef143c26144e58a0a139253ac2b7016229ce271850f09190dde2098377069a11141e3845c94e313ec24f4a53892e145425a436d834e0bc405a436b86da0dac1714495888e0dd620f845e869f0d3c2138374892713ec24943bb86ae0eea0aec0ff02b910e616b82d914a510ce21982d9087111f623e849486cf0c6c12c403980720b8a139c203006a09cc1b3821e8a130ed41cbc395072e0c82252c2050641128e25185090949040e07c8102877b0804015835f04210ee6100802b06be084a0b0c3f302c10cf61dc833d077929be49d8467127129b623f8a6b8a2a125a534c47108d611dc49e4a679266297449a407185a6126c28284ee80df01bc006807094cb1e6c239879c94c711cc33b4a6188e2244252fc47512bd2976238846508e624da52dc62f0cde0ffc33d4a598c5e1b0c01e888294af0b540218047064129560798299066d294e197845d063609d2263c4ff098d294617b82a30665019e033839e949f05440a386b0949b0be419a444b8526090c13b439f817e038a08fc39f023d0e6e225844906990e661cd83990641030606080c30039292e28784e289bb08fc126445985c61164190447b88f61372524c2f7052a0cc2523c29b066129161ce8120948702d4520c4970a2a122a51fc353071d031e06380e4947b06540e5830182b20602161c2a905860c0415b49c5817e039242cc9c510b222dc0cb8874938b1bbc36781950d8521660d0819b10b126e64dc816b1389) (q (ReplayFast.packedGroup 6 0x2af61e58297097e2abe21c8330954f0cb45534aa9883e1172553c23f00be0a0c3f880d505920b4c24c424f887a10fc46f40c3855e093c0618320871f06dc1fe899486830d041a2838e87bf0f7c22e4a8984121b6a26ac4d500f913de1798303857e13dc3af4211846e133410842538756053c02689da849f0124090418b849e0c0c1294189831606241714a75883e1182528c23f09d127f619689fc86b70d6c15f4a41867e281a44ec3ad009a094200ec5850b0e00720dbc3f907f6227208dc11b036d28de0d181a70d7128d61e1835c945f000c00280688fe308fc02f80d5084a0982182c3050fe128a61918aae812b024c04a801c86db073c04d817f14820db2510c733101e017c30a4a1f86f20e045464a05940a0fec1fc8870940b21dc1fe892e80a7080c15682e2809f013c029801c9407280c09a8127145d280e51a812f14512806154832305a527f605e8aa88fcf0e9c1d6872c856b0c8c15a422787fe089a27dc2eb0fcd0a2e173828a85870b9c27d41e3813e078a01bc03705851fbe17c8aa68f83029c3e0411385d6044a3afc2f3057903ae0788a9c80cf03ac03343f394d60cb421f8a7d017a0b2c1f945c9808e2b12283c0f314a1125e11f8327092d141601e8adc880b08041a5834108090a8e17982ba807f080410182f7054600fc11d4405880a0aea281c2e705da17220b2c171140e059450043b587860f042ba41c183820c82050c41f01410e560f087ee872708141018ad0870f0804101838685ff0bfc1568203082e028605082e28367166c104859e82ef05dc1da839508b906c60d9831303610e161be838486d30be42098acc86c30d843d9805d0c150d86031805f0c050d46042806e82ff02f455a417d8ede08243b440f5906e017c30c402d805a0d8407a411982fe0b440be4023877a0844011811885870b8422e845f06d2063407d417787260ed20bac2e70585037e1a883570861010e06f804300d105ce149833082e305dc0b88a2102ea27f20b8c17302e228120bbca37140605dc50f45018a020ea41d387c48a03223c1d587ce8613127426d849b065a017c10a815f061209821adc40506b60af212fc3c5042a08fc12f845689ff1074230435d847e098a0eec1dd06ba035a113c091044d029604e875e8147029405144ad898208b203cc329042a01e2253c29f066d077604f81dc885b024456c435d94e212b2180cadb01b90b0e191820909fd07760ee8300844f0c9453a4223842a2ba20bcc4a702f1040e0018abc804f009c1ae8102812f001400a809681670aa411184e109d6292c276847d0a0602cc113842c8573026c5448ab4844b0c8c11f84fb07b61412111c2a905860ae411280b3091611f4276850704450896112822909da14042164ae9807a1822395c09f013a1a42145c28b0e550ad610482b495cf0ff43184ae589ca1444227475f81361d7a56cc32515b112fe14b8336894f12fc2534ae3853a0cda570c06309d10e1e17e838704712b6604e83ff15b12b7e002804095bb052c03e4adb884a099256cc19714e906d624c849b0962123c057c0af016a059c0da43f595061172111c223085900061fa800095af0acc103825695ab0fdc54f4ac983d22b22569c21500c209923fbc7f907961fda568c3cb04e92b3e0a5805d00f90d8e1b18a8c959b117c2308aa7086e1114221836306a60d320f1c1e31593017406d4ac7951a1172561c0bd1583077c06c47d180be1f441314abb871a10da1e7c05f01a90ade05e82b68097012c17d833501e2012a1e6c3cf079a0d3253dc45d08be0efc0e48a7b04c9087e10f82e2956f017c52244ff856613fc12944dd8646137427f82b2955310fc1f94a7b89be128406c47e58fca035251fca6b01b127261a98a3f068610123f9c35b04191fc61878250804b009410747ef80be03623f6c21509dd084e109835904b11fae20984368fd3104c22e415b82b604221c2c38506991f96167826081af077405e80d68fa30c4406a47c183e20392395c209064629ec15a42b783c22ad2025c04b056e0b9419a42b7856e1fac025869b85e60cd2304c09b00be02bc27ac48f02390ade3f8804b0d360c943f484f50f8202441ff82b7013a026c3e8872b03d6071a27ac04b09ea182434d803d0fca0ce615083388fd31fc43f687ef159913c610a805f0fd2047215bc4f1056d1fbe0258a4c8fd3131411747e7812213c4089422185ee0cd2089c32501220ffc15b404b8fe21a6c3f987e505de13d4304803d0226012c13e82210fd60cbc14b80ed0fd21cac10a805f01360474262848f045a02bc103808b0579088619282210fde0fe434d87f30fca0bbc089804b04fa13d4304829d052e03b43f387e90e56082410a805f01360acc272811c84430c94089838905521a6c3f987e505de012c13e84f50c120cbc14b80ed04421fa4395840d0652085402f809b15911086083842106dd1fce08982a10095088634d8221086e027456341138fda1fc456680ed02251f7e0f784fd888e117a089c69b0fbe1fc402587ed0e56026c55487e905261f9c19e83a7064e119c3f9841302261fac15581c7086b031422384fc82271f9c34d87e505de13d4304803d00960cbc13e82b1041208841b88385159608341fb89c9022610d2554c69b01361f7c3f282ef09ea182401e87f100960cbc3f6827d042a017c08e8abb098a) (ReplayFast.packedGroup 6 0x120c53584c5058e036a34bc04d075a062a339c215050e0992338c23f113919be27080b70fd918e620984fc8b0f00f44ff81fd00f916160d0836981220ae20cfc8cb116a067c23988c8833f22d41b481ad0d9a064c33886730c7219bc4578469119a03b422384130eba117c0cf882f0136072402e8ae903fd0da633886730c7222d42c285870d2e1b342348473119a2324076850f08260da417c875d04fa07244178437013601741c680db117a127401e848515e91a5e07886708cdf19bc42b467381e619c645a8473149a2322337c8b508e62324075850f05f21b342298a8b03421d7431c80bd039e026c55a849b091e27fc45e8a47052a22fc16588c4890f121c25e466d86aa10c2333c2db08a5197e0ed809b15d508a64db822913f5074e0e484fd03a5193e3a182090e91190605f87c08c6f082451c461b8ca624cc0a5883a8a0b213c0a38674833f067c28246038ba211cc2e7455b864e22720e9c60303a61d4c0e6873483a7072c0e98736818302fc2ae855b0181180e0e7882c8bf304bc50a436194b60d841334399940a24e449683ff10e906de0db899f11460ffc4c94249873209a4124436187f22b9a19cc3610d2e03c419c452d852e055a1b0c3390a5a1ee4025850f01e603b413e8727013617e43d487bb0f4e11a42168a7f0f7a1ed43d58413088e0aac0628321086a08f43d9836109d117e63dd804b0f4e068419c80ed0e4e026c07986030a5a1ee42878b030f7a12543d58a7d08ea126c3db848f054227fc3d7452d809611cc3dd44bf807a0db219cc5f915c614b434d87b50f6217e419c87af0f760fe457684e7098e1a6c3da87b10bf20ce43d78209153a1a5c1758337097e0a943d98603007a0d622fcc7bb149a28d43dc452d949a1ee21f1c28d04122b2a1bbc3e306ed0d460708350866703cc19944d1875a0e9c408426784ce193a1f8c4d1089d0b2617c8b0884cf294c2fc832d0a5a02f4338843f08d211cc23a86730cde19b417c83f115220efc1e5865f0c36199c1938063047e0e0c24c849d05a6136c1648266876f037c1db452d8ce214b432086711532111c3388a530bf20be42098b0f092a186c31b809f08ea19b454883cb0cbe199c031823f04bf13a413e850e80e30cb410a806300e2097a529c52b14a619ba54cc4730cdd294e23986708a5b11a4339410383e2040a295c2f908a703b419a43f383a607fc5298a9887e3104c296852b161e0ddc23086710c8207241f882f9149a2af4287829d0fd6199c32f8193047e0c9c0ff84b507e603b42fc43f18a5614b41bb814507e2104c3f4844305f210c406f840886ef0ddc22187e88207029c4e24097812e040c0364161842a0bbc04d832d091611f453580b7156a1fb4186845302c12c5e17c841308612c561d8834c899b133427b4b138122065c0564b11888e071a1a7c3db069d118620984609533018c04f80da883b0f2c20e8ac693ff0bbc54c40ad815a0ad200ac091015a044a007c00f002a01b230bc0450241145e079869a8a0b185c41742c7858e0b3c11742798342089a10ec27504f20874034436b93fe05bc51240e7817e039a10fc36b043d115e0ce885886170a44282407186260c2c03880dc862303b419c42d181b6036416782d106220c4c133851708ad271607689c4961f111c22e4b0388d2012a51ac4710f6d0e0e05e81cf01b106560ca81fe86f70e0c1bd8a8c8fa302dc5358b028d5f2b0435745c980be29ac05b87e5039211841df87d088370e1421b420b88060bd41054281850228d218ec31d0b91056e20d815a856b0b9c15a40b385de02ca112c28504490c26143830884bf09fc12f4acb85ce2b2a53bc27f14ed2c3621f844e84c70b3422b40d580be03541314b0b8342065c45c4b09871210da549ca9301692c1e2098389086121fe01e887e84ef004c00c820300d209da3f2c0b714d6017c279c0db01b20b3c27946c78136036a0cfc1470c7106660cf86b703321b1a252c151028e20ca156c2ad094909661d982588717053403d4239871608e2187c0b714d60c4c18787e4960b018c3344b0380be1f463e882cf04c92b0605e8ac096030ff45764ac180ba2b0257fc90b1453026c043c1a51451013e027808695130ff4082482d83aa20b236bca890dad2bf604f81d501b50d6610a827f04590d5e1ac83570575035626f84a101a90c06142821500c60c0257dc4e105650c060ef83c30601101e10a84069487026c52180d495f3026c04f86d08427084c12b485190a2051c0a4867690a3187c0a8885095ef212402f861e95eb051c03e482d83b220b21cac0bd072900ce01980688fdb09fc3f64af38dba0b2c3874a4f949e17740a485e895af08f456b4a3f834e0ae2418c1d903aa20c202bc1c70766015c12c46b5947e12d230bc1510c2d11ee23d84bc833b06740d181a70d6925fe165897e95e308545754aed84122bb2577c23f15b92bb6174832305652bae02f823f15d50b0e14b835e851f08541614251851e0134568825095d7036c2128adc87430e841244ae994a6036a165c05f047e0c9c19680bd039e10fc06c8aa709320b2c169422b840e08aa56ec28304c12ade146823f156d2b6e0268360871f0cfc50742bf85e60afa0dbc38f036e229256cc28d00fd2b4603d88558912134a0cfc1a5033e2152566c47f00f92b1623f807a84a30a3c02683ab04a1))) (q (q (ReplayFast.packedGroup 6 0x34c02581a9153607f419c8abd03da01841df87fb042a0a1c13284df091203ac3938568843f012c22880d303522a6c025845101a606a40fe8339157a07b403083bf043e11cc3fe82870b0a137c2508afd15821f6c24a87e2843f01843fd8215050e099426f84a115fa2b043ec84950fc107f622880d3009606a455e81ed1536087c19b833105b20bec2b4851b09da13d43fd8287007a03b426a805f05fa17240fe8acc8a371144069851b009513d622880d3009606a454d84730ffa087c19882fb0ad2069c19b8abd03da0bf40768730843f1144069804b03522a6c55e81ed04fa0a9414e84ed09ea15ac197821f08e61ff40758569034e0bf430644c183e229d210fc45101a6087c22880d3009606a455e81ed15361fec10a82ef007a1304103820910260af4045860908a61352260c03d05de1144069804b03522af40f68215045a130405b8ab701da13522b5c45101a6012c0d48abd03da0a7427a823f054a13b413e8a9b0d362a7419a82d905b60b9458785690532207440987fb0fc2082410a803d059608b426a84c1073e02dc02c8adc85331a6c27a804b02c211cc0d382988ad3012c22880d30d4e11cc35442998532205410487fc89eb012c22880d3100611cc40244ed80961144069861108e6184a213c4ed09c22bb217ec05f050e085404d84f513fd0a6650587f3041a0d5421342738136017430380dc843f03ac35341f985de00f4278409f881e2bf404f830881a7034c02582f908a607e410f873108ea1cb210fc1610fde0be4209843706a60dc402580eb0a1e2a2c0fc829905fa0a5410f84750ade1aa430987fd04e600f40e482c70671087e02582f902e6087c287829505322a2c07581610fde104c21b835306e20fdc2b5860f0d4a1fe401e83e3102210041e687e9088a0e1217ec1f9053203ac17c8a8b0a1e09f420981610ad215ac30786a51012026c02f85c908fe122c2c387f9148e0bf452888008ad303ac17c8a8b0a1e09f40b08413086e11d43548613101a026c02f85c908fe122c2c3838d0ff90a662b684750ad107e617c816108262c22069c04b05f2143c0758a8b08a61aac399809b104211d440d8a9105420a5c14c81f901a5087e4008475100900e601c821e860b0c142274181832e0602303ca6d061516161df83cb101a2b4c3dd445f8026006c054805282f30ffc0488113032e05e2204c03d042a0184143807d155609921bec19b06f71b344ff42fd88260bf41bd843686c7102417a837d086d00560d0801484e7104c230836308bd03a613980e8841f082453b40298052083a243ca730569079e24381fe815b0244056418183ce104404e844102b206021f1c32307c5147635a81fe8a372a5c0d441ed901a11cc405416182c2012c0d581ed03f7146c234846d103907b60b08495038d034e355809b00961ffc0698a9106622a2c13e82970c2a0a6451081fb03d9058607581608a37207c239882089ab1cbc2398730835306a440c8477103906a62398475102d05860c981a902c206ba214c2eb0b09097e01e8b1282c30be4545804b08a6143c12f84290fb60be42878453151610a40b0881908de20820b0c2f908a6143c14b86a910421cc440681d702c10a6614c8614885311d4234881b0fba1aac399861515362a4414b809d03aa0a663ff880715e2203a12fc41309fa071a0c0c0bd030107b601e84d513fd06a612f81a901d606ba0d4c04b04be06a40f6847308ee11b435481c908520bcc40c88210532026c28d4429902a012c3e781c915120a6641081f10e6107b602587cd0d4e0a6440981ed103e11a440e41ed85d607b40f887e10b0a1cba14cc35f103a11d42348817103e0a5c152829d03da07c4405861110061f84165872e84bf0ce40c981ab035a0be412f845303ed097e17c825f0096072414c87cf0f7e11d43e58a910f8a02742298a97157a2a6c39486050f8e2bc43e1429985f2097c0e484290fb6027452682990a372a444028453152e2af454d87310c26203457887fc8533012c3ed809d08260be440c814905322034229850f01e607cc398806f04fa055c22380c500c613a44d48aa085330be4287809d052a0a643fe861313fe122c53581e30c1910a620982f904be012c0e484750852067c04e842d0a362044404835f052a0a643fc86810c1d146e0cf809d009610b4408835f04fa146c14d829f0ff2183c01e89ff028e018426a451b833e10b4408835f04fa0274400823f08a607cc396844715c110a6025847505f2097c583860b05f22a4402581c906622a6c13e82a50d320efc303809d0ea610a428e851b080610045414753828e01840ff84b5097202dc247835d13fe1fd2303c6070faa1f4c0a387ed08f711ec0ff469988260be434c460b85f2012c20981c90c161a66587845303e5182e1e587d7013a0cc454d82a50fee182c340c9ff028e1b3212fc04b0d5211d423486a50d56097c55e86a084bf0be4548869f08261a6411f845303e61a042238063013e097a39bc03d01591836229873082c311bc40c82f91522201404e850f08de206415282a10c261ff40b089fe8853181c306842d0c09109e2138a0f0856284a213c429084e283239ac47312f91c9e01e8af48d9b2a8c0ff4585839e02f42c244f389ae1264279402185fa105c0d58aba803f0084020801f01a119be33782b4858f0a44567805d08fe) (ReplayFast.packedGroup 6 0x166200ec4670b41006e005803b0b15002e06e803b00a6002c00d801d0b2a01b40b0858e80db0bfc29f82f900da2a2c292406d882e017c14481510b9211fc03e803d0042163200ec01b01ba002c00e83d501f6103200ec49502c2174a00dc0dd0016014c23784690ba20bfc17c8a8b05820cac29a85530b7a07b42d9400b81ba00ec029800b00360064009806d0afe01cc00e80fb08de162207dc0dd06920d1420983d1161d01ce03980fd0b1101ce19585830582160407d80730a4503ee17c82a5066501ce10a865f01d614f2036c06d00e615d4234857280e700ec07e857080db004c1a280fb003205a403981d501ba0be402983490696006c031806d02c607cc09089f113ce27a40bd814313ea27e40d683d30826117a036c05300c6075403680fd888e0ab2036c013068a03ec00c816900e6014c1a483d303ee01b44fc89e7076a05040a182ad0ba627b44f4815501f905a629580dd8076164415684470bae175423485a280db0f140f289f880d710ec131403f809a034a01dc16901ba01ac036805303ba00fc0d3805f0706128423680bd039e0ca4100820305ee088407884770ba6152c20f82f106da026c51f803b011608ec3af827d0536171c2dc82a9064608fc18a843b09d100fe0b480dd00d600fc03641dd82d2037403681a708ee067c0ee857c834f05a403581a7047215820d3c06d08ee037201fc477007e14c20b4c0c100d5037606e806d00d605a454d85ce80d701b403580dd0c0605a623a84770ba901ae03680dd00a6006400982a3152e0ce403580eb06020984281800b002603ac020820102d214cc2b18341050e00f404d805f053a08a42784169834e11cc0b443398032004c076845305b60ce20b4c00b002603ac02082010a6a172c0b482fd0aca03b457189bf041216f21a0c2150b7614cc2b1827f02d90c062a784730aa50ae623684730bb10a8e06e85b100da11cc2d9411b839a046a11cc2f708a506ce2d584650b5101b6036852703662a5c2d041b380da149c06e820107aa08e401f83410b3203cc28b84a703662842013c75f004e0a8a132c0bd060108e6036852701ba168c1b9803f0b3101b606e806d0b4208e42d1426185e6101211cc4710b5105c607585408183080410182f7054208e2036c0dd0b46014c075854115361664143806d0b362b8c076811d0ab901b60298a9b0b320a1c10a80eb0a8216a421f8075001600640098327018205b42ae845301da0b6c03680e282db02f40b640c18176098c060416d81361fc20b4c553007a16ca0b3c05f08820a24130416582ca05c40b4816d06d5037607580dd02ce14ac2ae416781ba014c1328166853f09fc24b42658b5202f42a0843f064e098c27c852684c7026c5534167817a0374029816700be166c19585410b42026c14483cf093a136c2428a4704c5059e2cd82f902ce149a131c599042a00f413283d900f909862508519093a136c1e081e104c6099206ec2b901ba03ac2a940dd85f214ac1c382b900a603ac06e845f082611a42aa40dd817a073c06e4167853e0cc206ec167013211d42a5832b0582151c2a18539047e085413f806304c2109406e4497864e0aa410482e713fa132c270824b089a0aca206c46f08ea17621c3c2b901d614da15cc52b05710ce6036839e85830a841c342b980a6103424b84750572159c2b0841301560be40b0845e8573125c029837f093a121424d848f093202f421f847506520be42878a8b04fa0b0411f8a0105710b06160833909aa16e454d85ac89ab0cac52385ae858314a4195853085730dfc24c80bd039e10fc1948201047e0c9c16582d304ce0b043af85210116068415c44978aca0dfc24e84850936123c029840d01560be42878a8b04fa176429a84130672117c01085b2881b11a42b2837f09361274247848508d211bc17c850f151609f42e88469153616cc29a83398136017c2c3432b85f22a42156c0c50559059e20b832a80a7167402985c508d2170a029c59d00a6170423985c280a703ac2ce801b00260be4209805308a602a42e1847502c216fa0b2c17102ca059c0b58a2486570be4029430d86320b8a184c6790f3e017c4c542d1939e275409689dc8593073c47f41f9813607e214cc2150412125a014c9d9139e04944ea4025804a00a4068421f842a082411f8359156209820d4c03d0671058620b81ab0591057e20b8389035610da08ec03d05da026c278842b05f9034e069852b0351034e0d4811d01a62c0c398407780ee0d6208ec0d305f20a6408e8a91009611a4402411d81a60a6410f80eb01a60cac17c81610d4a200404d8a4702e60cc43fc880904fa0a7c17782150c1e00f402f84f1023a0dc421b840d0612057c18683ce85330a64168445187ee2bea14cc29901a6012c2348a970c250b46069804b08d211bc40c42998532034c287804b08d211bc168880d052e206219cc1a101590b46069804b08de11a40f682d085f7068404880b085a3206454d87fc8533034c14c8a9b009611bc07586a485330a64075869c85330a64069850f01d61a84025829708de1a9214ccab709be1284025805f01a6076c16883c50671087e237804a83fb0bbc54741fb85de088a0d4c1a903f6012a0f6c2150cbd06a622880d3009606a40f68a9709d907b60f6845101a6012c0d48a9b043e135407580ed0ad22b8c14c41ed88a2)) (q (ReplayFast.packedGroup 6 0x122411783dd00f904be031840682530ebc58a40dd8252245a063c0dd018d04ae0768336823b0a1c08e412982521e140768a4d026104a62db85b5025625ac094896d05f204cc0f2897108262a5c287826706ee2a14097413382522a044b64131825225b2097c703157a259417e893f0542143a095c47512dd04a6239896e809301241904127807a0684552807e822f045c51682d10256288a072c32301c9049636b86d4806700cc0928127026e17e2093c9cd025a274a092c033143a28ac09589da822f0b440978137142d040632e894f00be1e0a07bc2f505c503c653f819e81c311c437640c585ea031420184308193069404883fd140d03161aa8353057502e60ef827281430bcc1ad408588060afa034c1d9039a1d9a021c2370a29010623680c8806700cc0988135024e2862019c03313a204944eb4033825204cc4e540318382247a00bc0e1010a0d44019826f04d6005c0fb81f3088e2c3c16e803100860c82018c0e1002e07dc042803304de07cc58782dd06a203140184017802e0d4401980e1010a09bc07b8297031100661558320802f010407c801701c20214019826f06a209b42108019014207d40348a8c8143010407c801701c20214019826f06a209b42108019073601a6080852c8033004c00c806880830d44019826d002e010405080bb022e06340c7830c81430cbc0194041806603840428a2f06a200bc02080b901c202141a88a2f006600bc020831904da02840de81f480830a5402040e585ce2a7a06dc0d9127224ec233893281b303244d0847513490326234846f133d02ee0c28187061900ce04280e10392016407280f106be143c19882f700661dcc32986ef125a243c04d80db0936123c0fe809110e900ce070808501e20cc417b82e505aa0d7c0728a2f06a205140e4805900662af4557827108b60c8405d80c9042607ac06c84991496050c37286eb0dce2c0435b414381b21274242809b03f6050c1338625034a0da20a1c03d028507ee483890b010e21aa0a1ca4300fa0694411886b0616050a0f5c6850bea1dbc3b487710e821dac01e837301220a2a019c0e101ca07ac07081f703ea0214078833105ee0d7c07281fb08ca195441e86f11222026c564849b091e27fc0c9803283f724c43798657127a244c04d803d09f621e20f5c77708ca1dd2072c35101ca2abc1a880e508b609c419882d501960c820f3c1a103461c6a0c8c47312b1039604280e103ea07dc072833100670b6c16c81bd14ae00cc0dc819083831cd44bd40e586620bdc04280e103ea03940c4c1c502ad039604280e101e20cc416b82d50a1e0d7c00b835103ea03140c981c900b2055407283ef04e206f419040fd81fa22ac23488a881fb11b423988ac81cb05141d283e104ea102c11e81ff096e12ec2578a4b090a03f407281c104ce25b40c48952838307040f3846912f1079e234867b12be06a439041c1934a044c39140e583820ff4236873515da03920e0c267038206244b881e588d225ba0e0c46d12ad0626146807b00fa013401e86a281fb03f40e081e50312099c3e488a1051a156a0f2c88f08d222420e0c88708d222120c4c323041205c4125828d0c6103f63e68883111a22a4317889f04120a3434b40e588e6258a01ac67b08d219f200bc0e1006a0f94042835107d20fb41af8016808f079c57a404588ca247200bc0fd07120de41c0833f008a07cc0fa8aa90636287c00b821c808b03f40228069043a004412380e4808b005c022804707360e8c072c41d069a03940fb4035810a055c0e280348287222c440828d0c59043e0f2810b914622a423a8874806b021407081f303ea00d416a8142806b03840428351021e00d40fa81f302160dc40e480cb019a03c4190845b088a110c21c803114920cc4034826d002e00640c48385139205940e081e583ca21dc238887283cb11dc23988a4836706dc23b8398806b03840fa81f306a20c6c1388aa8806300c401a84390365077645082091109070e436888f08e622320e0c82914b218bc44188a3058e1d320d9c45904d60cc20a1c319155209bc19840f783e62aa40fa402d8722050c01684a301ed06b60e181c0805300a40d68a1b024e285a0d6c1310256289a09dc13b02ad069e57b805d160905ee10687f30cd905c61fc8aec824308540904073864e01ca00dc2ef003505a617984cc81fb081407e4163862e0c72024c0490741056e1c9800a81870e740614141829e0942090c2e7044903f613b800a81f70cec1a1841506c50396224815a81830c8416f80e480e70a0c3384053818e0b84231403b80c6076406c401d85d20aa41948215084d006e14382228017006c005801d0b5201cc156401d8036002c15684470571006e00e8a97003a030400d800b0076014c075858d0a4a0a1c08e853e803b00ec2c7800b08e2164a00dc00b0076006c00e858a80db03b40f5401b8036199c03640dd85c21f7a039c44700e501b600d806d03de2712036c00b00da06ca039c4650b5501b615c800a803b11cc2c9401b8aca1574239800b82d200ec005855901fa159c2ae84690ac9002e005801b003a03f42d5401d81ba0be4545800b01ba0be4198827d00da16a4029800b0a4e017c2cf80dd003a0cac160859b0b320b9c10f803d02e101b600580dd05f2014c100875f0b52022c0758a8b0a82149c00e82c103f6) (ReplayFast.packedGroup 6 0x1e3c3ce82ef007a068400a82150f260aac10582bd040e0954116801909922a3423e89ff157e02640cf81ab06c9087617e8a8703f1079e01481970336291c02b419191021df447180f9817a087202bc10f00ae29940f3809b13fe122c2478a6b09720dfc06188fd08e623ea061c1c5092a034c0cf814d03aa0652049c09b03aa0df202bc19112b500a60cb8a4706560a745718a9106be033c16c80f900522a4416c82d515c6033c14e835f148e015c0e3831b076611740618092805312540ae802881f32a4416c8ae3019e0a741af81970656291c07c8109892a115c01440f980ae071c18d824507661174157809384b60ee40aa813e8053056c0e28495088e2c3c27e833f01a606bc1e481b90376042404983e1025203e4014417780be0a1c2e48176832f066c52382710a1e0be4195829306022434439877112460bf40fc8193032e0dc4148430186020c2c3cf430188d20c02185c95d114e028c4c543018f3a22944ad80a3131109c60cd827100810b8605e82048057267c015893484e309c40b9829d06be291c18082f512760b8448942f588e6258401e82f4860311a4232892d0ee6249448788750122006a17ac99b002a22aa138c173148e09c416fc2df051509c654882e5053a0d7c52382f504e20b74523828a84e30a741af8a4708da09c417fc0fd0f42028c4c6427184e223944a9842911050bd60e2828b05ba034c07e846d029a06843d0899903b61b3417d417788fe05da174c93b05c31ddc08e892885bf1e944d2811d13210b7649c8927023a1dd2145c91112c611b44af419b8256114c076829d05f20b74053819f035e0be4179829d01fe066c14541918322243216ec12b053a114c17c804085af1f4422a87e4859b052c1e1840885930a6c37942438136084e01e84fa82e705cc16b844b05260d7c19b8243148e28bc0678212858b11c4378404780c2011a14cc93908d624d2135c91b00e62492127c325059108a60e2804a844b012c0e288dc841f0bac54a41f181da2ae400641ef84461c82017c1c5005e1cb20e5c795002a1d32073c0e70e3900464d28963133a19fc4c8801101a506fe07683110019028e0d082fc805f0aac01380490065007e432862f0e9a2234165889680271e8433d895f12f22634135899880230ba4026820e801b02fc0068013003d003605f801f001a000c008802f014506de238877282b305642f041b1849e247c3bb88df12520c9c0ccc0bd04c5059643b8b0b0de1058e43c8197117505760cc885882b318940d2865280ab24b4487883b124a015448d40d78136142c2898a6b0926035c4ff88b0827b0894378411990d621bc17e86b6822f194c13383fd0c4903fe19f81b7141d02561cc838e812707c408b40678efe00f42fe405587860a62028c33f137a283c52c836107f221fa007c00b017e1f04068805100aa04f40b280ff02ba003c0514049837e0122032c2290bd5013e03385cd11f605e44c98093012a019402740e788e61c6a02dc1a10336216a016c09d0396056451e811903620b141668abf15de13bc02d802c818311b40184053817e111c0f780530182058c073420f8646083a168c77f11ca2504165894a85930c9c06e42c78ca6243c146891a825b26bc4da812d136100360068ade81ef0aac07b42c192ea25cc239891885370a6c233846f0de10a8e1518035806a11cc236867e857711dc06c42b98ca20ac632b84670ca90ab604d8278854b19543128635085a1782051c0a3073d0a8e32b865508ca194a14dc6ed08d21c72148c437082e067a145c92b0dda24d4216887283e703cc2534107888e111454684ff020e07ca144c6510cf211a433b428585ae0b641b78ac68083299c02080d908e6268a141c65114c619d2135c05f03e906b613581ad0c2d09fe04d803d152509de1758323007a083a13aca4b01c909c63c1846d0efd018e2ee80630bcd03d613880f500ba018c32642718bea1db4030873884df1a2434682090d0d09863b583a70ee907460e88261059224da12cc259127909b63bc85f7007a1a220e8c7710f3e07443b2426183b6078446c425983c2076c46e417d82fa1daa128c6eb07f21bba124c2490e3a0eb4382424987520eac3844247848e0ea41d5891c848f24d41d68918847721b4104886a847324341048918844b0e9c37340ef81de031a01dc03b00c6089424e41498292186a11bc317049108be1e483c70796002c1a6416d850605b20fcc28703f108a623985ec831b05440c6422589b6080a015c46d1345009e0158026844711dc38e407f807a0a1c03f421f88d21c82101c23f0405054e46781d50f41013e0a9804e843b073c102420d88de1e92102cab50342127a101c27f148904de09b80d283fb05440a3884a83f711d438f41f785560d5c28441f585ce09fc10f41f18772096a0f5c64f0e8905260a4850483d3113451941498292054430e41e58e4211d438d41d781de19020e0c2b107fe2902097c285025d06f623a8720831f2a343f4418d828e1cf20c3c4750d1d061614e825882ef00f4143807c82cf0bf44c24143813a066c0eb84e281d311d44c940a78c8207c4053841f05360cbc1ba84c1063e03a4186413789a20eac4ca407183d201c206fc41301be05da09ac167072904c614882ef007a017c09881f88267017c10a828714f504c61eb8291042a19cc26c84df098a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b448d893b038a24e4025804d075a29bc4998a9b058e243c078835f0d360a5c076892504d61dcc16b84ca81e30e640ba892c815b00440e2807d009600640368a5d08ca2a6c48f8879122601341d683fb051a05d4498835f0d360a5c07682e880db247443b81a5016224d454d8911007a02b4497835f0d360a5c07682dc80230064008806d01b203f402c8a9b00fe11a44c782c305e901fe4bc898d12be0a5c0d4835f133101b6008801908e611dc236804101fa016439a899115360a5c145835f03522672008c191038a097400c801100b203640698a9b029a01b4234803112c20134039885500fd01b64d2895f05de00f417f814300da233a008c1c504ba01d400c805908e611b402087351536258c16f803d08a60bcc008401981d60062059c8db127604d43b940b188e211ac49e409f85da017c04f401983e6006203ec6f108ca1bca03cc5c909c2044a01ac94d12aa1724048848b016100a6442811d1131006601480350bc201e417c84530bea026c52386490a1e0a4c326832b0ca2006431f82650c31006601a802900fa125422382a50032099a03ec079065600a401a82b880f300a401a86530bc2195403c863f00fa02cc2fa80bd065a10fc523864905de0a74571835f019e099c154832507f203c40bf849914962b5c16940f183be1862059c12b053a01f6238865080f300d401486550ca6291c32485e100fa189408b833f02b2099c04884650cae125431a81af013a103c4d580b2806b00a401a832b00f217b4050c4750bd101e601a82f9066a033428782930016114c13e832b0052291c03c810501e211d42fd862d0c8614bc0508a7f04ce067c1058019057e03ec54640f18bfe196c32386310cd203c433b82ef06fe02f40e7821504ce126c10282bd098a0f74115410585f2114c287829306561254223801904ce016c071c4750141016e2ff86690c3e214402d83f30c75029e2f8842d0be502862fd82ad0c5901e601a832b00520196144846f08ea19fa01ac02900ca028401a8029014e038c13380f108e601e2078c5ff0c8e10a431840a7892a01f41b0845704ce029c23983250c5e02940c140a78bfe18c431d81d502090286095829d00520a0c23a84770cf501e632285fd085218ba01ac035005300a403c86f100f200a4050850f05261ba413e8a470dca0cac17c8453066a0b24342821500be033437680a70da61ab409784251585029e374868508261724285805f0dda18e40e284470d5a01bc0ab81b900961adc53d814b13c227ac1d48307062605bc22740a1805201e437782c5148e00a403c86e50dda0a745718a9106be04ac06782d90d0a05cc37480a10de20a1c2e4850b09c21bac37782ed04a20c94159820704ae096c18d83a502660c4c22740a180f200a437986ef08ca1bc203cc07902a200a452380a70a1e0be413e829308a6002c078841308ea154437e87130d26017c2e484b5020e1b8405e81cf0266028428e4107892a20c436281950da103c623784750e49029e03c802908ee06f203cc0790052291c053850f05f20cac209827d0526114c2a5871d0a921be4387868f0b9212d408386dd017a04cc2218445070a10dc0d580f10d81041e06186c0814f291c073829d15c62a440ad8abd06be04ac06782d90212029c063811b0e22153436f80bd0266110c1b383b1025208bc1bc81070509046e54882d9157a11cc38986e1050e017c05e81cf09e604cc258843b06361acc0c2811b01a5031e37e84730df5029e34884730d25028622184450326106a03cc02900b20cac14d871e80b3016439184730e490166236821e805301e402c8029014200f4053850f0526031c0cb809b0262249c43784fb1242006422388d5017a02e441b41978a1e0a4c3b682cd0e71031e06381311252119c49340c78eea119c3bb40a7814201e402c802902e60b74238877302622492050c07900b200a452387690b2e1664488847108ce243c489850f02e62934209827d121203342e484e110d6044c485820b00320afc2238a8d11a229fc07d88b080fb1a6c00c80cd0892028203cc197007a114c07682f905e60b94095829304fa0164014807d014e031c03c8471125a22dc46d817910e901e649c8927125e22e41b982a9013a103c03c407d87aa01f452e84671275065e22982f900b200a45238a61121d01f614c893c80b300a402c807d0a1e0a4c2378475032e066c23a815103ce04c404988c7092a23d405e81cf040a22620f3c791059a1cfa0cdc47508de1e940988990832f054452389630826143c149827d148e1e044a685c9096a22140d081ff0392073c31c88e68277226c42e8417043903ee0d580fa80fb0164014807d08ee11d40b987a102622632071c69b0032033422180a080fb00a4523819680330d7c34d82f30196033400c825505790166014815107aa291c095845301da02fc0f8827d05260b6c17282f901c601640cb803d08ee26ec03e84750276120c4e084c5131a0f6c556419788ee297a0c8c3d5057500a6523819b032e00a40c8890d0ee205cc49182fd023a07e40c9893306e20be43f541918052065c0cd8a4703ce143c17c84130526091404d8191043a22540d089ff0916123c53584b906fe030c47941918a1e09f420988811292172425a80c30322051c41f4245948e143c149800b149a0334065827d08260be43be874b0abe) (ReplayFast.packedGroup 6 0x1ddc49481b1047e017c0e2814101a500e61938467087a1dc44918263014602f402581c511b10006015803300220be419a80cf019a143c13e8453003224d43ba893d013600e4493829512220bbc01e8001038a21dc46e8259088201c615b80bd03690006488803d0b4e169449a80d3067a091c026814f136a01fc2668481090624bc2578a4b098a000201cc23f00be0f0406a8307017a0504112402b8066004417c8335019a143c13e8453007211a423a879f013601c412e829512ba00ac0d081a913fe265c245848d0ebe29ac257820706fe1a5c04288fe80e311a423a879f0612262c16588ff038a034c026814d15a201ca01cc03300220be4229850f0072026c03882950156268c4b188ad02a20bbc01e81a1016a0dec24881cf090a241403f81c5007d02ae04d846f03b622944ad81a113fe0dec245814d14d6034c1bf81c511f901c600882f908a600cc01c8335019a143c13e8019054e01c44d18991115a054411f805f015626743af820700f6034c0e280f9120901ee02683ab00f621540c540ab864610a40a08905010b0714069407188de076c4c488a50fca068425a81ff029a034c0e2802111fa06040cf4039841a1e72019c01105f20cd4066850f04fa114c055801915360a5c01c80330cae1954326843d047e01c413382ab057e1d7c04284f702d20fdc1038003000e023c1d680230095023e19383f1049501c6055804982c20a92019c0390022143c14b8a9b05f20cd406780cd0196114c0558019009211a431986010cba19ac0d0806d04ce0aac15f875f010a13dc0b483bd0006001c0af80230c7a071c019814507e61882024c01105f2114c54d850f052e00e42ff867f0cb619a404d82ef02be18ec20880710c3d00ce00c81c50092034c059803280db0bbc03640398022143c14b8a9b05f2114c01c808f0eee244c49482fd043a105c0b1408f80720044287829715360be419a80cf019a032c13e84530156006405480af011e071405680db807a030404d80b101b300f410a805f02da07d446b40c185de1d040be876d0ede0d6453c8112811f00f400c80d3009a0eb404782ab057e05a44da80b3872e0eea047c04d007a0bbc193808f0136028c058c86f09f62482057c43d064e24243b48075014608a2054c0ab0eea244449382fd043a105c0b240a385ae132c039408f82fa29dc3b6407591a224240cc876880730044287829715360f5417c8335019a114c0558019011e028c05480d3038a02b4057803d007201d40d0801502cd02be47487830596253a054c01105f2114c19a80cd1536143c14b80a304fa01340a680a90ebe081c34b84d3091201fc080807a81471e94456896301462642054c14d009a00e4054809b064e0eb405782ef00fe024c2408483027612bc286848f04fe0c12057c95704f2221a054c99d12c609dc4c8408f8022143c14b8a9b05f20cd406780cd0196114c055801908d2023c0e380a9015b0aac15f875f010a13dc0b48003000e008a054c041015202b40d4874f03da2262056c78108522212047c469052e2a6c13e8019038a034c026814d011e02a4155802702d20124056803d025a0fac4d940ad8f02253402f82d7158902a63cb895503da260a047c4690152023c03f807b00be2532054c74f0f020244093408f8906123c23f82eb08d20b5c17d889880fb0fdc072407590d20b2c01540398f321e0c0d4875080470ef40af838902aa04540548023085e00e2020c8e710ce06a447c403191161e1c21488ea8037004417c8019003603741af869b006201f40758453019a01d43af82070082199448f89450f16224423a81a112ee0bf414b8968808309f423480410c961dac483829705de00f448a821505ae12b203ec0190062006c06e835f00220be448e866312fa223c4a180eb08a611bc384878912ea068414b82fd12cd006e00882f9003200c400d80eb08a601d4046846900f90236325876b120e090c436401b80620be448e866312fa223c4a180eb0a1e114c23787090f1225d404882970036259a03ec78b055a224203ac6e708d21c2a018c0311536010448f847512ed01062338469123100c648e897d08de2a6c4ba4011802200c402082a280db0c8c0488209099e0bea02cc0910241011611f829e80832a5c06d403180220a8c54b8a69008100ae4538297113500460758011005600c4377893b11b61104022890f007a0164177869b01da1dcc04d80bd056e078424c849b0962123c057887480b300ac01886ef00220114487803d00ea0064163891b125a0bac104887501220ad427384eb098e11f411682cf041d011617b8a9b1492114c49980b3124900c6015807d0056004400c80b100822a6c018835f0d360a5c076804508ca06c2022c2dd051500c600c80310162010454d82f1008a1194498891307f205c401e828d04120f8c27384eb0856131c23e822d059e27fa022c01900d900c60228030805700ac02c407f807a2b62015c02b0022006406c8a9b00fe00c44d2890305ea0d7c34d829701da263c16587a280ff036454d801908d225e44af80fd00fe06a412e899905fe03b434d400185de0c8c15a820901ca0234047824d045a062c1188241042e0864000834e8057016400c80ad06be1a6c076847308ee11b40158a9b052e0b7a056c0c108e611dc23680fd133a01040d48a9b0515004600880750032)) (q (ReplayFast.packedGroup 6 0x1bbc4928059121d003e002800d152e003c009810b0a0e03ac00c801d08ea039c4c9879b058201b44ac401d8a0e07bc4af87a112f201b44cc4013801e001400680f3066e09f452a8a970a0e03ac00c80130732007c029847112321bb448680391256248c04d828f0846007200fc91d12221bc443b892f126a0164493401388e6003c002800d152e141c075801903de043c23b8975132a256c0368a64801f00140068a8b05b603cc19b8a55152e141c00c80bf073e0204068808b001e004c00f80551265007e00c8005001a141c54b8a55000202fc079833715160b6c1cf808101a2022c007801301d6075c0778083038e002c087847501ce013c0cf4013933e257c4c689791332214c1e1866e801f0014006800101e603ac0eb81af067e003c1cc815d141d003e239800f034603ac002800d0002075c0d780f30a0e006405f8025152e0cfc23b81b312ea265431b895a801f00140068a97021d0016000801905560d7c34d82f3019603341ad8343068e1064221845d064209a411b800506060a841e8400d81d6000400c800f0026042c0068399125a24cc49c891b0dde0c8c08983a7085a139445b8511092a113c21f88da801b003c006801302160cfc0758001003200cc0148495038a06bc42c801f067a055c0a481e9146100a601481e500ce026c13c80e88067003400980eb001e042c000801905ee08845248331019a09f40198495038a06bc42c805701d20704048847501cd015e33d87a1131a25e40a9802b01a500ce01484750cea02cc16040298f421c8448084291331004e006800f01d6000400c8013005200cc239847701ce015c33b4033807600cc02984710ca200e449586ed034a1cdc57f4053836e1dc2014c013001e0cfc0758001003208840668029092a07140d7833d00a60e640ae804b048e28ea029c33f01d611cc23b80e701922652014c013001a003c075801900520e6401980e10066093c0d284710ee200e4255892a806724743788775145224ba014c0eb08e6088c23b899514ca10a447e4013801e043a006c00f01d6000400c80ed00a6040c0d7801310b2043c04a80bf01da088401280eb001a007c0f280290066031c10480e8806711d44ac4029918223b40bc80dc803f19ec467895f0e4225e412f8998802703b40008103001e03ac0d7801301f6068c23b80fe802700640768001017e088401280eb001a040c0e1803301f9003e075800100322af454d801f001e00a403a88590026194c492890f0ee60bf43774013802601c403f85eb0d221b3c37d87110e560754578407f814a019c13c826712a60bf44c04075957a004c20f8495015a01d432989250ee600ec06c86ee80eb004c03880750bd602bc348407580ce01b4133884d1302051c0bb406780ce072a038c9790cc2250406e8707007a0052014c00f003e2a6c0008abd067e03ac01481af00e20e640ae806f01ea27da038c33f01d601d423980710dfa1a4c38986d1013e17b203ac1a301d6006406e83fd141e033423980c90e1100a6007801f1536000455e80eb00321254014803b00fe01d404b80a30d09025e04b80db0155025e2fa808d807a030203fc07f122100ee48e80dd011a1b9a014cabd153603ac01484730075021e0d481470e7500ee03886fd0dc21a4c389803b0d6501c6028809b010e099c4c1811d12a901463c08797035217fa014c47300e21e22007c01f00022af419f80eb003203b4229805302060b6c0e381af073e025c007401f9536000455e80eb0032007c02880f108ae00a431786c31106225c17e874c81e318943a0815d0231014607580190002007c0d78a9b01da02fc0df8025038603f422b8033115201443614033835e03c401940fd835e03ee0ae809481e3067407880c708e60772063c33f138e28e401e8360806706bc4358a37110a0144063401f95362af407584950206070c0198029003e22a2014c02901e311cc362402981e211cc014403380661892014c0290c6103c63a084730e9d02d602e814b13dd02ce3cd88fb0596261a009c01312bd02be36f82cb0e2102b632c82d1121d01d6193864911a21b9421f80748157099c31f80450c99028e36986e9008a1baa042c43f0ec1004e33d8013007a1c8203fc65505ba1bc201dc0bd007501c63318071128501ce23a870480e325e448e88ef097e1c22032c4750f0d013612483a70d49004601088b28003004417c8a8b0001010e0a783d5009a094c4d38397076d00e6439892b01221bb2019c6b70e8221ac06c886e8057017c3f2847f003701341c5400180360004075802b05361bcc0fd87248057004417c850f04fa114c0758a9b052e00ac01986f30bde1a5437f8715156e0b2c26b86e3095e071403980d2806711a42f086850dca1ba455b80a309be012c25081c5072a1b4a015c7250bda1a4c37886fd0e26076c10a8aeb02c22be2000c01b00660004144806505610006019801105f20cd406780cd0196143c13e8453003200ac000832700720a5402189370eee244c1d3809b007a01c40e2887909f624c40fb82bf0ebe13dc0b483bd000e270c08f89b880e3244c01e82ef126e034c19e804d029e094c4da807f021a04442668481086624c45258ad48087119c21e8771121a026c177803d0086071443988d903a201c2021c0d3067a091c02689b5099a010c495823913bd00e61938039126e) (ReplayFast.packedGroup 6 0xc524800d0026104c066850f057a08d4119801d004603dc00f84750c5a190c53f800e804711d42fd401d8002001420980f7000603ac00c801d004601cc23a801f15e5008e00e800505f2000c22980eb030d0076000800508260be421b819301ee000c287827d003a009423a801f0046009c16581cf017a211c0a38204804f129447988330b92076455940258002001420980f70006006400f84751082222c47581d9028e0b8200fc001000a104c17c850f0032031452680cd057a084400184f9088e071401b802702ae045200ec001000a104c17c84370326000c287827d08a6007423a874b0f1e063439e8061003e071c3b28123039a07fc25a84b9095211e405b848f06ba00b41df819f0fd202ec230401f8032001417c80010006037c52680cf0196114c27c81c502ae00ba00ec00505f20064001845300c9004e006800505f2000c22984f901d6004c13380e30141004e0068a490032001417c80010006037c52680cf08a613e40758013003a01bc5278073004a071400f4025809a055c4ed8adb13dd007e23a8af2803b004c0068a490032001417c80010006037c22984f9013601bc00e80250032001427c82f908a60004526800301be01bc00e809b019e143c13e8413038a13f40ab81c9005209e409b81fd003d00a623a889500561f2a00ec09b01ba007413c81c511162094280815701690096011827908ea25fc47b402388ea218c1658894803b037423a803080270034001800505f2114c07581870006001417c8453031a00340098019000a0be4000800301be2934067845309f212540e28157003a1f9c00fc03f13b500763a280dd085a1d62009c4750eca1e4c3a58179001f00840cf400d9492000c000800505f2114c27c80eb001a18c42f685ff001e191c0e780bd10a20812007c49500b5003652480030002001452680cd0a1e09f417c845309f2104c075801900260af411a8233086e03dc0c98099001a069c428800f109207640ff84bd14e21b1c389400f8b92008c25a884303b207fa006c001000a104c17c84370326000c22980190f3a1e243c8800d02a2003a009ca4900060004002850f04fa104c0758013003a1b1438e871302a2172425a81070dc2073c0ca80210da100760098a49000600040028a4d019a143c13e82f908a613e42098019013601bc0d38851003e00740d080231306024421489e1031223d2011c23f0b9213a425a844703fe073c0348834803b026c44c801d047e1eb200fc88f01ba259c17585c909160bea00ec09b114222644338323047e017c05e806b09d1006e44780dd085223ba009ca490006001417c845301d600643ce87890f221a4c3a7815103420034007c1c50e7e01a4030847b0501003600c800505f2114c3c480030f3a000452680cf019613e4209800b81a6001e0ab8042800700040028a4d019a143c13e82f908a613e420980eb00322af454d800b000e000c17c8abd001e00ec006824f0026012413340138826004c35b86e50dd21bac2e483ff04120b9c57d40138826026c009821d007a02c2009c90b10d601e4484400f8caa02a4378400d807617d43b48775011a1a12003c001157a002c54d8005149a033417c8453082603ac00c800d00070aac06282bd057e13dc0b484010006002400383f500462c42006ca9b00022af4287827d05f2114c27c80eb00320034127800f0026007400f801b004a099c3868ab70596017c26f86db0942125457e86ca804b006c0008abd09f203ac1ff820901ca138427380b7096600942f38063040500965358001157a143c13e841301d6172434b86a1038a1abc36c401b9536000455e850f04fa13e420980eb0bc61bdc165805f0b921b5423f81c500361a7200fc01901d613e417c84530a1e09f40008abd15360074127800b0826037438085e50dea15141ff85c905ce0ddc25a84e1086e0acc0c9815f03a61b240ff8a7f029a04940e2869e803b176c343868904de1a2c34682e707fe039426e84e109ce02dc26380770405004e55e800b04fa104c2ef86830d7a1ae429d86bb00261afa007c019000203ac28784f905f2114c54d800d157a09f4209800f0342005400e809b04f2099c00f821d13fe122c535837f11e2125446181e31089007e4a3823f0596017c3d688e0803b068413e841305f2007400f8267004a074c3ad809d010e0dea012c03d157a1e340d084950ec6021c39d81cd008d007e0d48161014d00763bd842d02be1d5a00ac0dd002a09e404d826c801f00042098a9b05f200640bd8abd0a1e09f422984f9001e007404d801f004a099c10e8892804b0bbc00c82f90002104c27c8453157a2a6c007800b0a1e09f410480250c56147c02283770c462c5c22381c509fa2c3c0dd83f707be18141f38a0309b9009604d8abd0016104c17c821d0af60ddc58b843707ee064c0728a7313fd007e313887d059608fc02f87ad10c1007655e800b0be2155c3a387490e8607ac01e837705d60d6458b84c307ee09d2007c87b0e8a18a410e8888801b2af4005827d08260be4006800f0e321bf434985510e121c4c2f683230027082417383770b92114458b400f882606840078051002601b4133821d1305004e4aa865b05d600d2007c78912ce198c10e8942801b18c43a7888511320874362400581d60064002800d0a0e2a5c52a80130216003c49689331236))) (q (q (ReplayFast.packedGroup 5 0x34287800304fa005423a8019049e03ac37c87170d820b9c10483ff056613842738a6b09661a5c35281c50dba2b0435840158022002c00c800301d601ca008c00b000a0be4001845309f20054005800f000a003400184750136143c000827d0022068413c895113fe122c2478a6b09720dfc06188f68023220401e882703b2017457a8a6d0d8d002e007800509f200642878003001a000413e80eb00161c6437e871d0e1217b410481510d66076402e807b01a6071437080bd1582147424c8193149601f43f7400b801e003400284f90032002c318865b0cc601b4133400b801e00340018001000a293406780cb09f2104c17c80190022006c0a8801d01f201040e2800a803b0544442809310b6125402081cf017a09cc415401b92b622940d489948023026c4ba888f1286006c0a881a1092a20c41bd400f800a003417c80190006114c27c80eb001e061c008801581c6099a008c01901d6001427c82f908a600340078003002211d43be879303521d2a008c0150e89003e3c4869300a21d3a006c0030002001452680cd0a1e09f417c845309f203ac00c8a49001a003c00e80110c9619343288327047e0e9c00f82bd057e081c1fb824b011e132c07a830e803f099c01082a48023007400c800101d6001427c82f908a6143c13e8a4d00062924006800f019a104c01182bd057e08cc1fb80f70132004437386ed0dd20c9c09e8026802300040028a4d019a0064075850f04fa000c524800d09f20be4229800f003a008c15f8413057a08d421b823301ee022404c83f701be00441938025074e009c437806f01ea007c41b89e313e6071c05a816b02722792012c019000203ac00284f905f2114c287827d149a000c524800d001e00441938413003a008c06682bd046603dc04c82351246017c11f801f09d2236421d8198802300040028413003203ac287827d149a000c524800d09f20be4229800f003a008c06682bd046603dc11a886d003e234c53f80108047104c1278023004a1adc37686e90dd604f402f85c907fe142c013844f059e0c4c21d8a7a804b104c01283a7071a026c20982f9162e10dc1fb8193004e21bc1138920804f017c2e4823f0a1613a421d844e804b24ac43980791245008e436891501ba01e4373401d80320004075800509f20be4229850f04fa29340018a49001a003c06684130eda1d043b886850ed6098411f832700261dbc15582bd057e081c11a823307ee023c171843f003e1d82009c113085a0ffc27287550a221254042844e801f104c32a891d0de21dd449a89270136017c11f84e9088e237405e80d5078620f2006c001000a13e417c8453149a) (ReplayFast.packedGroup 3 0x1c00b890b11ae02f405c8838802f044c1ff84fb09ca00f42888b0d11a1001e0008a4d019e032c27c841305f200640e2800700950056127841305f205ec287827d0aee21ac4388579047626b421a885f087e125c11e8321088611141c28b17086e0fdc0c981ab01ae113a009c90d1256084c4394011849e1d043b8826100261dba007c9110eea21dc497803d01360244243820e8013001427c80190a1e000c00682a705f2000406f8a4d019e033420982ab018a0af415f84f7086a08041de84010012071c1e687e908c2063c18d8445043609ec0d68017027d002e002800309f203ac005801101420044005800f000a)) (q (ReplayFast.packedGroup 2 0x1b9437886eb027a001c12783ff0da6039421f8ae480030064075800509f2002400682f908a6002c01d8001082605ec00180df149a033400786250c921954328826704120e9c0488a08801f0064075800509f2002400682f908a6002c01d850f00060a9c00080df149a032c007824f0022026c00983a7002a) (ReplayFast.packedGroup 0 0x758019000a0be427c845300060034004800b0076000435b85e10dda)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16439 : (runProg 6 (evenMask 217) (s16439,get4 s16439 0) p16439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h94 h96 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16439 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5484,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7200,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2975,Z4783⟩,⟨⟨Z383,(R Z5621 u90 90),Z383,Z383⟩,Z2052,Z3393,Z4922⟩,⟨⟨(R u84 Z922 84),(R Z5750 u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u45 Z2297 45),Z3858,Z5029⟩,⟨⟨Z1383,Z5840,Z1383,Z1383⟩,(R u84 Z2667 84),Z4480,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5508 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1838,Z7442,Z1838,Z1838⟩,(R u107 Z3045 107),(R Z4825 u87 87)⟩,⟨⟨(R u107 Z548 107),(R (R Z5641 u90 90) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u112 Z2092 112),Z3467,Z4959⟩,⟨⟨(R Z1094 u87 87),(R Z5768 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z4000 u90 90),(R Z5054 u126 126)⟩,⟨⟨Z1425,Z5870,Z1425,Z1425⟩,(R u113 Z2726 113),(R Z4576 u96 96),(R Z5310 u126 126)⟩⟩,⟨⟨⟨Z189,(R Z5562 u87 87),Z189,Z189⟩,(R u45 Z1899 45),(R u45 Z3121 45),Z4853⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5684,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R u43 Z2210 43),Z3652,(R Z4987 u90 90)⟩,⟨⟨Z1155,Z5793,Z1155,Z1155⟩,(R u113 Z2509 113),(R Z4084 u96 96),(R (R Z5237 u90 90) u96 96)⟩,⟨⟨Z1506,(R Z6775 u16 16),Z1506,Z1506⟩,Z2795,Z4664,(R (R Z5433 u90 90) u96 96)⟩⟩,⟨⟨⟨Z310,(R Z5599 u90 90),Z310,Z310⟩,Z2018,(R (R Z3262 u111 111) u128 128),Z4880⟩,⟨⟨Z758,Z5719,Z758,Z758⟩,(R u107 Z2240 107),Z3707,(R Z5010 u126 126)⟩,⟨⟨(R Z1305 u90 90),Z5815,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u49 Z2588 49),Z4240,(R Z5258 u96 96)⟩,⟨⟨Z1588,Z7041,Z1588,Z1588⟩,Z2870,(R Z4741 u96 96),Z5461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5490,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1742,Z7274,Z1742,Z1742⟩,(R (R Z2997 u90 90) u126 126),(R Z4803 u96 96)⟩,⟨⟨(R u65 Z446 65),(R Z5625 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2059,Z3399,Z4929⟩,⟨⟨(R Z988 u87 87),(R Z5754 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u45 Z2306 45),Z3868,(R Z5034 u126 126)⟩,⟨⟨Z1398,(R Z5848 u126 126),Z1398,Z1398⟩,(R u84 Z2672 84),Z4512,(R Z5290 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5518 u87 87) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1853,Z7571,Z1853,Z1853⟩,(R u64 Z3065 64),(R Z4830 u90 90)⟩,⟨⟨Z559,(R (R Z5650 u90 90) u126 126),Z559,Z559⟩,(R u45 (R u43 Z2103 43) 45),Z3572,(R Z4964 u126 126)⟩,⟨⟨Z1099,(R Z5773 u96 96),Z1099,Z1099⟩,(R u45 (R u43 Z2393 43) 45),Z4020,(R Z5209 u90 90)⟩,⟨⟨(R u84 Z1447 84),Z6122,(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2749,(R (R Z4584 u96 96) u126 126),(R Z5419 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5570 u87 87) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1939,(R u109 Z3150 109),(R Z4859 u96 96)⟩,⟨⟨(R u78 Z699 78),Z5702,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u43 Z2216 43),Z3660,Z4994⟩,⟨⟨Z1210,Z5798,Z1210,Z1210⟩,(R u113 Z2516 113),Z4106,(R Z5241 u90 90)⟩,⟨⟨Z1572,Z6865,Z1572,Z1572⟩,Z2818,Z4684,(R Z5437 u90 90)⟩⟩,⟨⟨⟨(R Z347 u87 87),(R Z5607 u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,Z2025,(R u64 Z3268 64),(R Z4887 u126 126)⟩,⟨⟨(R Z776 u111 111),Z5724,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u43 Z2245 43),Z3713,(R Z5014 u96 96)⟩,⟨⟨Z1311,Z5822,Z1311,Z1311⟩,(R u113 Z2614 113),Z4354,(R Z5268 u96 96)⟩,⟨⟨Z1592,Z7099,Z1592,Z1592⟩,Z2879,Z4747,(R Z5466 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1780,(R Z7378 u16 16),Z1780,Z1780⟩,(R u43 Z3018 43),Z4810⟩,⟨⟨Z475,(R Z5631 u90 90),Z475,Z475⟩,Z2068,Z3436,Z4934⟩,⟨⟨(R u84 Z1034 84),(R (R Z5759 u96 96) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u45 Z2310 45),Z3876,Z5039⟩,⟨⟨Z1410,(R Z5852 u126 126),Z1410,Z1410⟩,(R u49 Z2694 49),Z4544,(R Z5296 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5530 u87 87) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1863,Z7648,Z1863,Z1863⟩,(R Z3099 u128 128),(R (R Z4836 u90 90) u126 126)⟩,⟨⟨(R Z588 u16 16),(R Z5663 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2155,Z3591,(R Z4975 u87 87)⟩,⟨⟨Z1107,(R Z5778 u96 96),Z1107,Z1107⟩,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z4036,(R Z5220 u126 126)⟩,⟨⟨(R Z1487 u30 30),Z6718,(R Z1487 u30 30),(R Z1487 u30 30)⟩,Z2772,Z4612,(R Z5423 u87 87)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R (R Z5582 u87 87) u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1967,Z3211,(R Z4864 u96 96)⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z5708 u96 96),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,(R u43 Z2224 43),Z3677,(R Z5000 u126 126)⟩,⟨⟨Z1221,Z5803,Z1221,Z1221⟩,(R u113 Z2549 113),(R Z4114 u126 126),(R Z5246 u90 90)⟩,⟨⟨Z1576,Z6942,Z1576,Z1576⟩,(R Z2836 u87 87),(R Z4716 u126 126),(R Z5444 u96 96)⟩⟩,⟨⟨⟨(R Z351 u87 87),(R (R Z5611 u90 90) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,Z2038,(R u64 Z3275 64),(R Z4892 u126 126)⟩,⟨⟨(R u112 (R u78 Z816 78) 112),Z5732,(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,(R u43 Z2252 43),Z3721,(R (R Z5019 u96 96) u126 126)⟩,⟨⟨Z1321,Z5827,Z1321,Z1321⟩,Z2628,(R Z4380 u87 87),(R Z5273 u96 96)⟩,⟨⟨Z1617,Z7120,Z1617,Z1617⟩,(R Z2888 u128 128),(R Z4771 u90 90),(R (R Z5471 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5504 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u43 Z1793 43),Z7419,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u107 Z3037 107),(R (R Z4816 u87 87) u96 96)⟩,⟨⟨Z512,(R (R Z5636 u90 90) u126 126),Z512,Z512⟩,(R u112 Z2084 112),Z3462,Z4954⟩,⟨⟨(R u84 Z1041 84),(R Z5764 u96 96),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u109 Z2323 109),Z3886,(R Z5045 u126 126)⟩,⟨⟨Z1417,(R Z5860 u126 126),Z1417,Z1417⟩,(R u113 Z2718 113),(R Z4556 u96 96),Z5302⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5545 u87 87) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1884,Z7752,Z1884,Z1884⟩,(R Z3104 u128 128),Z4845⟩,⟨⟨Z609,(R (R Z5670 u96 96) u126 126),Z609,Z609⟩,Z2179,Z3616,(R Z4982 u90 90)⟩,⟨⟨(R u94 Z1132 94),(R (R Z5786 u96 96) u126 126),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z4068 u87 87),(R (R Z5225 u87 87) u96 96)⟩,⟨⟨(R u94 Z1493 94),Z6760,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R Z2784 u126 126),Z4636,(R Z5428 u87 87)⟩⟩,⟨⟨⟨Z300,(R Z5595 u90 90),Z300,Z300⟩,(R Z1993 u110 110),Z3250,Z4873⟩,⟨⟨(R Z748 u16 16),(R Z5713 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2229 107),Z3683,Z5005⟩,⟨⟨Z1255,Z5811,Z1255,Z1255⟩,(R u113 Z2554 113),Z4212,Z5250⟩,⟨⟨Z1580,Z6972,Z1580,Z1580⟩,(R u64 Z2849 64),(R Z4732 u126 126),Z5451⟩⟩,⟨⟨⟨(R Z375 u16 16),(R (R Z5616 u90 90) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z2046 u111 111),Z3327,Z4900⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5741 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u112 (R u107 Z2274 107) 112),Z3741,Z5025⟩,⟨⟨(R Z1330 u30 30),(R Z5835 u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u84 Z2661 84),(R (R Z4432 u90 90) u96 96),Z5277⟩,⟨⟨(R u64 Z1632 64),Z7149,(R u64 Z1632 64),(R u64 Z1632 64)⟩,Z2958,Z4778,Z5477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5485,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7238,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2986,(R Z4799 u87 87)⟩,⟨⟨Z386,(R Z5622 u90 90),Z386,Z386⟩,Z2053,Z3394,(R Z4924 u90 90)⟩,⟨⟨(R Z934 u90 90),Z5751,(R Z934 u90 90),(R Z934 u90 90)⟩,(R u45 Z2299 45),Z3859,Z5030⟩,⟨⟨Z1389,(R Z5841 u126 126),Z1389,Z1389⟩,Z2668,Z4484,Z5284⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5511 u87 87) u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1840,Z7449,Z1840,Z1840⟩,(R u64 Z3057 64),(R Z4827 u90 90)⟩,⟨⟨(R u107 Z551 107),(R Z5647 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u112 Z2093 112),Z3500,Z4960⟩,⟨⟨Z1095,(R Z5770 u96 96),Z1095,Z1095⟩,(R u45 Z2334 45),Z4004,Z5055⟩,⟨⟨Z1426,(R Z5871 u126 126),Z1426,Z1426⟩,Z2731,(R Z4580 u96 96),Z5311⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5564 u87 87) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u109 Z1918 109),(R u109 Z3143 109),Z4855⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5687,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u43 Z2211 43),Z3653,(R Z4988 u90 90)⟩,⟨⟨Z1161,(R Z5794 u126 126),Z1161,Z1161⟩,(R u113 Z2512 113),Z4088,(R Z5238 u90 90)⟩,⟨⟨Z1507,Z6789,Z1507,Z1507⟩,Z2797,(R Z4668 u126 126),(R Z5434 u90 90)⟩⟩,⟨⟨⟨Z320,(R Z5604 u90 90),Z320,Z320⟩,Z2020,(R Z3263 u111 111),(R Z4881 u126 126)⟩,⟨⟨(R Z772 u111 111),Z5721,(R Z772 u111 111),(R Z772 u111 111)⟩,(R (R u107 Z2241 107) u111 111),Z3708,Z5011⟩,⟨⟨Z1306,(R Z5816 u126 126),Z1306,Z1306⟩,(R u113 Z2602 113),Z4244,Z5262⟩,⟨⟨Z1589,Z7049,Z1589,Z1589⟩,Z2872,Z4742,(R Z5462 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1774,(R Z7355 u16 16),Z1774,Z1774⟩,(R (R Z2998 u90 90) u126 126),Z4806⟩,⟨⟨Z459,(R Z5628 u90 90),Z459,Z459⟩,Z2061,Z3432,Z4930⟩,⟨⟨(R u84 Z1028 84),(R Z5755 u96 96),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u45 Z2307 45),Z3873,Z5035⟩,⟨⟨Z1399,Z5849,Z1399,Z1399⟩,(R u84 Z2673 84),(R Z4516 u96 96),Z5291⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5519 u87 87) u90 90) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1858,Z7574,Z1858,Z1858⟩,(R u64 Z3070 64),(R Z4831 u90 90)⟩,⟨⟨Z565,(R Z5651 u90 90),Z565,Z565⟩,(R u109 (R u107 Z2129 107) 109),Z3574,Z4965⟩,⟨⟨Z1101,(R Z5775 u96 96),Z1101,Z1101⟩,(R u45 (R u43 Z2394 43) 45),Z4026,(R Z5212 u96 96)⟩,⟨⟨(R u84 Z1448 84),Z6563,(R u84 Z1448 84),(R u84 Z1448 84)⟩,Z2750,(R Z4588 u96 96),(R Z5420 u87 87)⟩⟩,⟨⟨⟨Z247,(R Z5573 u87 87),Z247,Z247⟩,Z1964,(R u109 Z3151 109),(R Z4860 u96 96)⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z5703 u126 126),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,(R u43 Z2218 43),Z3671,Z4996⟩,⟨⟨Z1211,Z5799,Z1211,Z1211⟩,(R u113 Z2518 113),Z4108,(R Z5243 u90 90)⟩,⟨⟨Z1573,Z6933,Z1573,Z1573⟩,Z2821,(R Z4688 u126 126),(R Z5439 u90 90)⟩⟩,⟨⟨⟨Z348,(R (R Z5608 u90 90) u96 96),Z348,Z348⟩,Z2026,(R u64 Z3269 64),Z4888⟩,⟨⟨(R u78 Z805 78),Z5728,(R u78 Z805 78),(R u78 Z805 78)⟩,(R u43 Z2246 43),Z3715,(R Z5015 u96 96)⟩,⟨⟨Z1315,Z5824,Z1315,Z1315⟩,(R u113 Z2616 113),Z4356,(R Z5269 u96 96)⟩,⟨⟨Z1610,Z7107,Z1610,Z1610⟩,Z2882,Z4748,(R Z5467 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1781,(R Z7390 u16 16),Z1781,Z1781⟩,(R u107 Z3031 107),(R Z4811 u126 126)⟩,⟨⟨(R u78 Z492 78),(R Z5632 u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,(R u112 Z2077 112),Z3437,(R Z4935 u126 126)⟩,⟨⟨(R u84 Z1035 84),(R Z5760 u96 96),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u45 Z2311 45),Z3878,(R Z5040 u126 126)⟩,⟨⟨Z1413,Z5857,Z1413,Z1413⟩,(R u113 Z2708 113),(R Z4548 u126 126),Z5299⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5538 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1864,Z7650,Z1864,Z1864⟩,(R Z3100 u128 128),(R Z4837 u90 90)⟩,⟨⟨Z589,(R Z5664 u96 96),Z589,Z589⟩,Z2176,Z3613,(R (R Z4977 u87 87) u126 126)⟩,⟨⟨Z1108,(R Z5783 u96 96),Z1108,Z1108⟩,(R u112 (R (R Z2483 u110 110) u111 111) 112),Z4040,Z5221⟩,⟨⟨(R Z1488 u30 30),Z6719,(R Z1488 u30 30),(R Z1488 u30 30)⟩,Z2776,(R Z4616 u126 126),(R Z5424 u87 87)⟩⟩,⟨⟨⟨Z285,(R (R Z5584 u87 87) u126 126),Z285,Z285⟩,Z1969,(R u64 Z3216 64),(R Z4865 u96 96)⟩,⟨⟨Z724,(R Z5709 u96 96),Z724,Z724⟩,(R u43 Z2225 43),Z3679,(R Z5002 u96 96)⟩,⟨⟨(R u84 Z1239 84),Z5804,(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u113 Z2550 113),(R Z4116 u126 126),Z5247⟩,⟨⟨Z1577,Z6959,Z1577,Z1577⟩,(R Z2839 u87 87),Z4720,Z5445⟩⟩,⟨⟨⟨(R Z352 u87 87),(R (R Z5613 u90 90) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,Z2041,(R u64 Z3277 64),Z4893⟩,⟨⟨(R u112 (R u78 Z818 78) 112),Z5734,(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,(R u112 (R u107 Z2269 107) 112),Z3724,(R Z5020 u96 96)⟩,⟨⟨Z1322,Z5832,Z1322,Z1322⟩,Z2645,(R (R Z4416 u87 87) u126 126),(R Z5274 u96 96)⟩,⟨⟨(R (R Z1619 u87 87) u96 96),Z7124,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2928 113),Z4772,(R Z5472 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u107 Z1827 107),Z7424,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u107 Z3041 107),(R Z4820 u87 87)⟩,⟨⟨(R u43 Z519 43),(R Z5637 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u112 Z2086 112),Z3463,(R Z4956 u96 96)⟩,⟨⟨Z1044,(R Z5765 u96 96),Z1044,Z1044⟩,(R u109 Z2325 109),Z3990,Z5051⟩,⟨⟨Z1419,Z5861,Z1419,Z1419⟩,(R u113 Z2719 113),(R Z4560 u96 96),Z5307⟩⟩,⟨⟨⟨Z141,(R (R Z5548 u87 87) u96 96),Z141,Z141⟩,⟨Z1885,Z7764,Z1885,Z1885⟩,Z3105,(R Z4847 u126 126)⟩,⟨⟨Z618,(R Z5671 u96 96),Z618,Z618⟩,(R Z2202 u110 110),Z3617,(R Z4983 u90 90)⟩,⟨⟨(R u94 Z1136 94),(R Z5787 u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u113 Z2506 113),(R Z4070 u90 90),(R Z5229 u87 87)⟩,⟨⟨(R u94 Z1494 94),(R Z6767 u16 16),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R Z2785 u126 126),Z4640,(R (R Z5429 u87 87) u126 126)⟩⟩,⟨⟨⟨Z304,(R (R Z5596 u90 90) u126 126),Z304,Z304⟩,(R Z1995 u110 110),Z3252,(R Z4874 u126 126)⟩,⟨⟨(R Z749 u16 16),(R Z5714 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z2230 107),Z3684,Z5006⟩,⟨⟨Z1293,(R Z5812 u126 126),Z1293,Z1293⟩,(R u113 Z2556 113),(R Z4214 u96 96),Z5252⟩,⟨⟨Z1582,Z6978,Z1582,Z1582⟩,(R u64 Z2851 64),Z4734,(R Z5452 u126 126)⟩⟩,⟨⟨⟨(R Z377 u16 16),(R Z5617 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z2048 u111 111),Z3337,(R Z4901 u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5747,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u112 (R u107 Z2275 107) 112),Z3763,Z5026⟩,⟨⟨Z1362,Z5836,Z1362,Z1362⟩,Z2662,(R Z4442 u90 90),Z5279⟩,⟨⟨(R u64 Z1634 64),Z7152,(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2959,Z4780,Z5478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5486 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7246,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2994 u90 90) u126 126),(R Z4800 u90 90)⟩,⟨⟨Z387,(R (R Z5623 u90 90) u126 126),Z387,Z387⟩,Z2055,Z3395,(R Z4927 u96 96)⟩,⟨⟨(R Z959 u20 20),(R Z5752 u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u45 Z2300 45),Z3861,Z5032⟩,⟨⟨Z1392,Z5842,Z1392,Z1392⟩,(R u84 Z2669 84),Z4498,Z5286⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5513 u87 87) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1841,Z7451,Z1841,Z1841⟩,(R u64 Z3059 64),(R (R Z4828 u90 90) u96 96)⟩,⟨⟨(R u107 Z556 107),(R (R Z5648 u90 90) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u112 Z2095 112),Z3519,Z4962⟩,⟨⟨Z1096,(R Z5771 u96 96),Z1096,Z1096⟩,(R u45 Z2335 45),Z4008,(R Z5056 u126 126)⟩,⟨⟨Z1429,(R Z5872 u126 126),Z1429,Z1429⟩,Z2734,(R (R Z4581 u96 96) u126 126),(R Z5312 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5566 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u109 Z1925 109),(R u109 Z3145 109),Z4856⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5689,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u43 Z2213 43),Z3654,(R (R Z4989 u90 90) u126 126)⟩,⟨⟨Z1201,Z5795,Z1201,Z1201⟩,(R u113 Z2513 113),Z4090,(R Z5239 u90 90)⟩,⟨⟨(R u94 (R u78 Z1553 78) 94),Z6835,(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,Z2807,Z4672,(R Z5435 u90 90)⟩⟩,⟨⟨⟨Z328,(R Z5605 u90 90),Z328,Z328⟩,Z2021,(R u64 Z3265 64),Z4882⟩,⟨⟨(R Z773 u111 111),Z5722,(R Z773 u111 111),(R Z773 u111 111)⟩,Z2242,Z3710,(R Z5012 u96 96)⟩,⟨⟨Z1309,Z5817,Z1309,Z1309⟩,(R u113 Z2604 113),(R Z4248 u126 126),Z5264⟩,⟨⟨Z1590,Z7078,Z1590,Z1590⟩,Z2873,Z4743,(R Z5464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5492 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1778,(R Z7357 u16 16),Z1778,Z1778⟩,Z2999,Z4807⟩,⟨⟨Z463,(R Z5629 u90 90),Z463,Z463⟩,Z2062,Z3433,Z4931⟩,⟨⟨(R u84 Z1032 84),(R Z5757 u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u45 Z2308 45),Z3874,Z5036⟩,⟨⟨Z1403,(R Z5850 u126 126),Z1403,Z1403⟩,(R u84 Z2674 84),Z4520,Z5292⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5521 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1859,Z7593,Z1859,Z1859⟩,Z3076,(R Z4834 u90 90)⟩,⟨⟨(R Z586 u16 16),(R (R Z5652 u90 90) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u109 (R u107 Z2139 107) 109),Z3578,(R (R Z4969 u87 87) u96 96)⟩,⟨⟨Z1102,(R Z5776 u96 96),Z1102,Z1102⟩,(R u45 (R u43 Z2395 43) 45),Z4028,Z5218⟩,⟨⟨(R u84 Z1459 84),Z6638,(R u84 Z1459 84),(R u84 Z1459 84)⟩,Z2754,Z4592,(R (R Z5421 u87 87) u96 96)⟩⟩,⟨⟨⟨Z263,(R Z5574 u87 87),Z263,Z263⟩,Z1965,(R u64 Z3169 64),(R Z4861 u96 96)⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z5704,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,(R u43 Z2222 43),Z3672,Z4998⟩,⟨⟨Z1215,(R Z5800 u126 126),Z1215,Z1215⟩,(R u113 Z2521 113),Z4110,(R Z5244 u90 90)⟩,⟨⟨Z1574,Z6934,Z1574,Z1574⟩,Z2827,Z4710,(R Z5440 u90 90)⟩⟩,⟨⟨⟨(R Z349 u87 87),(R (R Z5609 u90 90) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,Z2029,(R u64 Z3271 64),Z4890⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z5729,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,(R u43 Z2250 43),Z3716,(R Z5017 u96 96)⟩,⟨⟨Z1316,Z5825,Z1316,Z1316⟩,(R u113 Z2617 113),(R Z4362 u126 126),(R Z5270 u96 96)⟩,⟨⟨Z1611,Z7110,Z1611,Z1611⟩,Z2885,(R Z4749 u126 126),(R Z5469 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5497 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u43 Z1789 43),Z7411,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u107 Z3033 107),Z4812⟩,⟨⟨(R u78 Z503 78),(R Z5634 u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,(R u112 Z2080 112),Z3439,Z4936⟩,⟨⟨(R u84 Z1038 84),(R Z5761 u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u45 Z2312 45),Z3881,Z5041⟩,⟨⟨Z1414,(R Z5858 u126 126),Z1414,Z1414⟩,(R u113 Z2712 113),Z4552,Z5300⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5540 u87 87) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1875,Z7669,Z1875,Z1875⟩,(R Z3101 u128 128),(R Z4839 u96 96)⟩,⟨⟨(R Z590 u16 16),(R Z5668 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2177,Z3614,(R Z4979 u90 90)⟩,⟨⟨Z1111,(R (R Z5784 u96 96) u126 126),Z1111,Z1111⟩,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z4044 u126 126),(R Z5223 u87 87)⟩,⟨⟨(R Z1489 u30 30),Z6727,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R Z2781 u126 126),Z4626,(R Z5425 u87 87)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5588 u90 90) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1970,(R u64 Z3220 64),(R (R Z4866 u96 96) u126 126)⟩,⟨⟨(R Z746 u16 16),(R Z5710 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2226 107),Z3680,Z5003⟩,⟨⟨(R u84 Z1240 84),(R Z5805 u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u113 Z2551 113),Z4120,(R Z5248 u96 96)⟩,⟨⟨Z1578,Z6961,Z1578,Z1578⟩,Z2840,(R Z4724 u126 126),Z5446⟩⟩,⟨⟨⟨Z353,(R (R Z5614 u90 90) u96 96),Z353,Z353⟩,(R Z2043 u111 111),(R u64 Z3279 64),Z4898⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5736 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z2271 107),Z3733,Z5021⟩,⟨⟨Z1323,(R Z5833 u126 126),Z1323,Z1323⟩,(R Z2650 u20 20),(R Z4420 u87 87),(R (R Z5275 u96 96) u126 126)⟩,⟨⟨(R (R Z1622 u87 87) u96 96),Z7129,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,Z2942,(R Z4774 u96 96),Z5473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5506 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u107 Z1828 107),Z7430,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u107 Z3042 107),(R Z4823 u87 87)⟩,⟨⟨(R u43 Z522 43),(R Z5639 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u112 Z2089 112),Z3464,Z4957⟩,⟨⟨Z1065,(R (R Z5766 u96 96) u126 126),Z1065,Z1065⟩,(R u109 Z2326 109),Z3992,(R Z5052 u126 126)⟩,⟨⟨Z1420,(R Z5862 u126 126),Z1420,Z1420⟩,(R u113 Z2720 113),(R Z4564 u96 96),(R Z5308 u126 126)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5549 u87 87) u96 96) u126 126),Z159,Z159⟩,Z1890,(R u45 Z3108 45),Z4848⟩,⟨⟨(R u45 Z634 45),Z5676,(R u45 Z634 45),(R u45 Z634 45)⟩,(R Z2203 u110 110),Z3618,(R Z4984 u90 90)⟩,⟨⟨(R u94 Z1138 94),(R (R Z5788 u96 96) u126 126),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u113 Z2507 113),Z4076,(R Z5231 u87 87)⟩,⟨⟨(R u94 Z1496 94),(R Z6769 u16 16),(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R Z2786 u126 126),(R Z4644 u126 126),(R Z5430 u87 87)⟩⟩,⟨⟨⟨Z308,(R Z5597 u90 90),Z308,Z308⟩,Z1996,(R (R Z3258 u111 111) u128 128),Z4875⟩,⟨⟨Z750,(R (R Z5715 u96 96) u126 126),Z750,Z750⟩,(R u107 Z2233 107),Z3686,Z5008⟩,⟨⟨(R Z1301 u90 90),Z5813,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u113 Z2557 113),(R Z4216 u96 96),Z5254⟩,⟨⟨Z1584,Z6997,Z1584,Z1584⟩,(R u64 Z2858 64),(R Z4737 u87 87),Z5453⟩⟩,⟨⟨⟨(R Z378 u16 16),(R Z5618 u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,Z2049,Z3339,Z4902⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5748 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2276 107),Z3800,(R Z5027 u126 126)⟩,⟨⟨Z1381,(R Z5837 u126 126),Z1381,Z1381⟩,(R u84 Z2663 84),(R Z4456 u90 90),Z5281⟩,⟨⟨(R u64 Z1643 64),Z7191,(R u64 Z1643 64),(R u64 Z1643 64)⟩,Z2962,Z4781,(R Z5479 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5487,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1731,Z7255,Z1731,Z1731⟩,(R (R Z2995 u90 90) u126 126),Z4801⟩,⟨⟨Z400,(R Z5624 u90 90),Z400,Z400⟩,Z2056,Z3397,Z4928⟩,⟨⟨(R u84 Z971 84),(R Z5753 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,(R u45 Z2301 45),Z3864,Z5033⟩,⟨⟨Z1393,Z5847,Z1393,Z1393⟩,Z2671,Z4500,Z5288⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5517 u87 87) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1847,Z7568,Z1847,Z1847⟩,(R u64 Z3063 64),(R Z4829 u90 90)⟩,⟨⟨(R u107 Z557 107),(R Z5649 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2098,Z3569,Z4963⟩,⟨⟨Z1098,(R (R Z5772 u96 96) u126 126),Z1098,Z1098⟩,(R u45 Z2337 45),(R Z4012 u96 96),(R Z5208 u87 87)⟩,⟨⟨Z1432,Z6054,Z1432,Z1432⟩,Z2748,(R (R Z4583 u96 96) u126 126),(R (R Z5418 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5568 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u109 Z1930 109),(R u109 Z3147 109),(R Z4857 u126 126)⟩,⟨⟨(R u109 Z660 109),(R Z5691 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u43 Z2214 43),Z3656,(R Z4992 u96 96)⟩,⟨⟨Z1209,Z5796,Z1209,Z1209⟩,(R u113 Z2515 113),Z4092,(R Z5240 u90 90)⟩,⟨⟨(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),Z6841,(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126)⟩,Z2815,Z4680,(R Z5436 u90 90)⟩⟩,⟨⟨⟨Z331,(R (R Z5606 u90 90) u126 126),Z331,Z331⟩,Z2022,(R u64 Z3266 64),Z4883⟩,⟨⟨(R Z774 u111 111),(R Z5723 u126 126),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u43 Z2244 43),Z3712,(R Z5013 u96 96)⟩,⟨⟨Z1310,(R Z5821 u126 126),Z1310,Z1310⟩,(R u113 Z2613 113),Z4252,(R Z5266 u126 126)⟩,⟨⟨Z1591,Z7087,Z1591,Z1591⟩,Z2876,Z4744,(R Z5465 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1779,(R Z7360 u16 16),Z1779,Z1779⟩,(R u43 Z3009 43),Z4809⟩,⟨⟨Z474,(R (R Z5630 u90 90) u126 126),Z474,Z474⟩,Z2065,Z3434,Z4933⟩,⟨⟨(R u84 Z1033 84),(R Z5758 u96 96),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u45 Z2309 45),Z3875,Z5038⟩,⟨⟨Z1404,Z5851,Z1404,Z1404⟩,Z2675,Z4540,Z5294⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5528 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1862,Z7614,Z1862,Z1862⟩,Z3082,(R Z4835 u90 90)⟩,⟨⟨(R Z587 u16 16),Z5659,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u109 (R u107 Z2140 107) 109),Z3589,(R Z4972 u87 87)⟩,⟨⟨Z1105,(R (R Z5777 u96 96) u126 126),Z1105,Z1105⟩,(R u112 Z2479 112),Z4034,Z5219⟩,⟨⟨(R (R Z1462 u90 90) u96 96),Z6716,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,Z2763,Z4608,(R Z5422 u87 87)⟩⟩,⟨⟨⟨Z276,(R Z5581 u87 87),Z276,Z276⟩,Z1966,(R Z3183 u30 30),(R Z4862 u96 96)⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z5705 u126 126),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,(R u43 Z2223 43),Z3675,Z4999⟩,⟨⟨Z1217,Z5801,Z1217,Z1217⟩,(R u49 Z2524 49),Z4112,(R (R Z5245 u90 90) u126 126)⟩,⟨⟨Z1575,Z6936,Z1575,Z1575⟩,Z2830,Z4712,(R (R Z5441 u90 90) u126 126)⟩⟩,⟨⟨⟨(R Z350 u87 87),(R (R Z5610 u90 90) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,Z2032,(R u64 Z3273 64),Z4891⟩,⟨⟨(R u112 Z812 112),(R Z5730 u126 126),(R u112 Z812 112),(R u112 Z812 112)⟩,(R u43 Z2251 43),Z3719,(R Z5018 u96 96)⟩,⟨⟨Z1317,(R Z5826 u126 126),Z1317,Z1317⟩,Z2626,(R Z4364 u126 126),(R Z5271 u96 96)⟩,⟨⟨Z1614,Z7114,Z1614,Z1614⟩,(R Z2887 u128 128),Z4750,(R Z5470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5503,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u43 Z1792 43),Z7413,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u107 Z3035 107),(R Z4814 u87 87)⟩,⟨⟨(R Z509 u90 90),(R Z5635 u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,(R u112 Z2083 112),Z3460,(R Z4952 u87 87)⟩,⟨⟨(R u84 Z1039 84),(R Z5762 u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u109 Z2322 109),Z3884,Z5043⟩,⟨⟨Z1416,Z5859,Z1416,Z1416⟩,(R u113 Z2713 113),(R Z4554 u96 96),(R Z5301 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5544 u87 87) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1876,Z7695,Z1876,Z1876⟩,(R Z3103 u128 128),Z4843⟩,⟨⟨(R Z591 u16 16),(R Z5669 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2178,Z3615,(R (R Z4981 u90 90) u96 96)⟩,⟨⟨Z1114,(R Z5785 u96 96),Z1114,Z1114⟩,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z4056,(R Z5224 u87 87)⟩,⟨⟨(R Z1490 u30 30),Z6742,(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2783,Z4628,(R Z5427 u87 87)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5594 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1991 u110 110),Z3237,(R Z4867 u96 96)⟩,⟨⟨(R Z747 u16 16),(R Z5711 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2228 107),Z3682,Z5004⟩,⟨⟨(R (R Z1251 u87 87) u96 96),Z5806,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u113 Z2553 113),(R Z4202 u90 90),Z5249⟩,⟨⟨Z1579,Z6967,Z1579,Z1579⟩,(R u64 Z2845 64),Z4728,Z5447⟩⟩,⟨⟨⟨Z354,(R (R (R Z5615 u90 90) u96 96) u126 126),Z354,Z354⟩,(R Z2044 u111 111),(R u64 Z3282 64),(R Z4899 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5739,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u112 (R u107 Z2273 107) 112),Z3735,Z5022⟩,⟨⟨Z1327,Z5834,Z1327,Z1327⟩,Z2659,(R (R Z4430 u90 90) u96 96),(R Z5276 u96 96)⟩,⟨⟨(R (R Z1623 u87 87) u96 96),Z7135,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,Z2946,Z4776,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5507,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1833,Z7434,Z1833,Z1833⟩,(R u107 Z3044 107),(R (R Z4824 u87 87) u126 126)⟩,⟨⟨(R u43 Z531 43),(R Z5640 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u112 Z2090 112),Z3465,Z4958⟩,⟨⟨(R Z1091 u87 87),(R Z5767 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2327 109),(R Z3998 u90 90),Z5053⟩,⟨⟨Z1423,(R Z5869 u126 126),Z1423,Z1423⟩,(R u113 Z2725 113),(R Z4568 u96 96),Z5309⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5555 u87 87),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u45 Z1892 45),(R u45 Z3115 45),(R Z4849 u96 96)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5683,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R Z2204 u110 110),Z3620,(R Z4985 u90 90)⟩,⟨⟨Z1144,Z5790,Z1144,Z1144⟩,(R u113 Z2508 113),Z4080,(R (R Z5233 u87 87) u126 126)⟩,⟨⟨(R u94 Z1501 94),(R Z6772 u16 16),(R u94 Z1501 94),(R u94 Z1501 94)⟩,Z2787,Z4660,(R Z5431 u90 90)⟩⟩,⟨⟨⟨Z309,(R (R Z5598 u90 90) u96 96),Z309,Z309⟩,Z2017,(R (R Z3260 u111 111) u128 128),Z4877⟩,⟨⟨Z752,(R Z5716 u96 96),Z752,Z752⟩,(R u107 Z2234 107),Z3688,Z5009⟩,⟨⟨(R Z1304 u90 90),(R Z5814 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2558 113),Z4238,Z5255⟩,⟨⟨Z1586,Z7018,Z1586,Z1586⟩,Z2869,(R Z4738 u90 90),(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R Z379 u16 16),(R Z5619 u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,Z2050,Z3392,(R Z4903 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5749,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2278 107),Z3830,Z5028⟩,⟨⟨Z1382,Z5839,Z1382,Z1382⟩,Z2665,Z4472,Z5282⟩,⟨⟨(R (R Z1646 u16 16) u30 30),Z7192,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2965,(R Z4782 u126 126),Z5480⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16439 ok16439)
