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
private def s31787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 88521357615247) (lf 1117009268907638868) (lf 88521357615247) (lf 88521357615247)) (node (lf 136351657132200) (lf 1144008871808335916) (lf 136351657132200) (lf 136351657132200)) (node (lf 876645) (lf 882793497827508244) (lf 876645) (lf 876645))) (node (node (lf 40134926016521) (lf 3424585) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 9372062961325334003728) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 9372062984415078187066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 1098975076840013872) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 1144006672784883740) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 6051198663690790535176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15973810352) (lf 8781695105466144456742) (lf 15973810352) (lf 15973810352))) (node (node (lf 117110136316053) (lf 900827138461597726) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816619602099) (lf 7527109338470707314718) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777815) (lf 765699906978791436) (lf 1777815) (lf 1777815)) (lf 1144052310303654074))) (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 1116971880478375952) (lf 352291) (lf 352291)) (node (lf 103916399583387) (lf 7527109350565335220276) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 882808890990297108) (lf 1892547) (lf 1892547))) (node (node (lf 7379454313395251101828) (lf 3375445) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342749833) (lf 9150341748868272947224) (lf 11342749833) (lf 11342749833)) (node (lf 13893181639) (lf 9371864833728054919240) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 1062953976402378814) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 107212047908880) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040583345) (lf 1116992771199516700) (lf 16040583345) (lf 16040583345)) (node (lf 44535523106831) (lf 1098966279136378888) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528305913909) (lf 1071960077219250224) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 918833290969448500) (lf 12282159251) (lf 12282159251)) (node (lf 29140480991253) (lf 9371900839435329765406) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 7010555458514021908492) (lf 14564368585) (lf 14564368585)) (lf 1040505))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 774698305040252944) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 837769590544482358) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 882795697656070180) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 918817891968090136) (lf 15772000427) (lf 15772000427)) (node (lf 99135164195684672269221896) (lf 87970326142988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307900154029) (lf 7010510435711887654948) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88520417976457) (lf 1116999920173121560) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176731336846) (lf 927851479636181020) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 696403) (lf 792708306576998408) (lf 696403) (lf 696403)) (node (lf 1117027413064843444) (lf 1044939579771912254) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10268893321) (lf 918841538850160698) (lf 10268893321) (lf 10268893321)) (node (lf 12148056213) (lf 954855485616947240) (lf 12148056213) (lf 12148056213)) (node (lf 104576584825608356753915930) (lf 720657313769357326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 9371783738148436525072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325179) (lf 9150512902146787754038) (lf 17114325179) (lf 17114325179)) (node (lf 7449927719) (lf 792727003643379754) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3211631) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532859376786243596) (lf 810734797835190300) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893214411) (lf 129756533588076) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 9002866882067200196644) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 112161125400604) (lf 1220629) (lf 1220629)) (node (lf 1450153) (lf 9150359766565317345310) (lf 1450153) (lf 1450153)) (node (lf 9003002018649834406036) (lf 1071931485487497224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 9002893917958615629886) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550660251) (lf 139648916504640) (lf 12550660251) (lf 12550660251)) (node (lf 12819292327) (lf 9371756731943835041836) (lf 12819292327) (lf 12819292327)) (node (lf 761933) (lf 8781397854696597929998) (lf 761933) (lf 761933)) (lf 3326223)))) (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 105014166282383) (lf 684626310076760080) (lf 105014166282383) (lf 105014166282383)) (node (lf 136351522816152) (lf 9371864818334892130348) (lf 136351522816152) (lf 136351522816152)) (node (lf 876647) (lf 1098966279941685268) (lf 876647) (lf 876647))) (node (node (lf 84122371432583) (lf 3391821) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824421) (lf 900803493189877784) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907840344261) (lf 1117002666804314176) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 1071954578587369522) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671497359) (lf 3441021) (lf 10671497359) (lf 10671497359)) (node (lf 8707655931444491223180) (lf 94562295316508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 9002677715489687502856) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 882808892466692138) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087250813074) (lf 1116999920575774750) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 133603213615283) (lf 9371783745845017919518) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023623) (lf 882793497290637324) (lf 2023623) (lf 2023623)) (lf 8523833455))) (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 6862900443329807499280) (lf 1400995) (lf 1400995)) (node (lf 9224227824150620029098) (lf 927840484519837748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 1071960075340202004) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 15637815465) (lf 9150359763266782461976) (lf 15637815465) (lf 15637815465)) (node (lf 13893165191) (lf 9150512914241415659596) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 1071964474192019524) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 1144021517400522768) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040419495) (lf 918836583665713180) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 7010501413119470108680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 9002866888664269963312) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6715326495144419672198) (lf 1144021519816441908) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387172460461703188) (lf 9371720700947792756776) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2040025) (lf 846774595876175884) (lf 2040025) (lf 2040025)) (lf 211114689232960))) (node (node (node (lf 4630814725) (lf 3162419) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 6715425569931664982032) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356211743) (lf 9371783759039157452854) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443580645) (lf 1098968479770247204) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633913990596238000266) (lf 1143997876692058136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 116009483894820) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 846773497975144484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6493974569610265067656) (lf 92369915805724) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416605713) (lf 1117004865827602460) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 855787292420718600) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 107764756643908) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563877013) (lf 109962102112320) (lf 14563877013) (lf 14563877013)) (node (lf 134702859460773) (lf 7822320299542938452008) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 765699907113009166) (lf 1810587) (lf 1810587)) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 15503532199) (lf 954842291477413904) (lf 15503532199) (lf 15503532199)) (node (lf 140200551833759) (lf 9372062982216054931510) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257831) (lf 882798996190953514) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 900806791724777500) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 720652915320127496) (lf 13893197963) (lf 13893197963)) (node (lf 1958095) (lf 8560081975002093977638) (lf 1958095) (lf 1958095))) (node (node (lf 15944596496389) (lf 116559171977244) (lf 15944596496389) (lf 15944596496389)) (node (lf 11879686289) (lf 810734798640676894) (lf 11879686289) (lf 11879686289)) (node (lf 778329) (lf 6493893502061884063756) (lf 778329) (lf 778329)) (lf 16712114393)) (node (node (lf 1279038238836817932) (lf 1117002671837872200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810637) (lf 846774596010393614) (lf 1810637) (lf 1810637)) (lf 3457297)))) (node (node (node (node (lf 548875) (lf 3473695) (lf 548875) (lf 548875)) (node (lf 855771900802154638) (lf 9371630615761105649680) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11585104751532957843482) (lf 9372062976718496792620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 747678907372978196) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3359055) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824393) (lf 1116976278524887064) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 1117004865827602496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638012073) (lf 12617777232) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 11879669927) (lf 98960341893148) (lf 11879669927) (lf 11879669927)) (node (lf 130305886822541) (lf 792721504474628104) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 1071960076816597034) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 1144021519011135528) (lf 2080579607) (lf 2080579607)) (node (lf 133602945163411) (lf 954849988058808350) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 1071944681640542220) (lf 1777753) (lf 1777753)) (lf 115457101795695841518534718))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 6346436645261274316816) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224227823600260169882) (lf 7527172400960118521908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 1044916484390387732) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3424599) (lf 5033517067) (lf 5033517067)) (node (lf 58827831877675) (lf 6863008534118911098904) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 9150539936938691559502) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 134151156957264) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750796) (lf 878304192119652376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819161231) (lf 1144016568389681180) (lf 12819161231) (lf 12819161231)) (node (lf 130855776895118) (lf 846767998537875464) (lf 130855776895118) (lf 130855776895118)) (node (lf 136905641205941) (lf 855787295239290930) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1261056275853262868) (lf 900827140072210486) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12148170901) (lf 9371756729744811786280) (lf 12148170901) (lf 12148170901)) (node (lf 16711884953) (lf 1044938477039058956) (lf 16711884953) (lf 16711884953)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3309875) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 7600869285471334072336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823216705591) (lf 954863182198341686) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676933) (lf 103365234393126) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 3228009) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416811) (lf 9150503878454858579992) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 129756533358700) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438291535) (lf 855787294299766820) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 792721505079361672) (lf 102265520603164) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369121227708629008) (lf 1117009263874179100) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762089264516544363790356) (lf 1062952875280138248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 127555966140496) (lf 17114783987) (lf 17114783987))) (node (node (lf 14563877001) (lf 113260637044800) (lf 14563877001) (lf 14563877001)) (node (lf 1499191) (lf 9150539916047970631720) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 882793497424855054) (lf 2056395) (lf 2056395)) (lf 3178765))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 7822320286348798918672) (lf 1384489) (lf 1384489)) (node (lf 175926223028272) (lf 954865381221597242) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 1098971778305130538) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 1116979577059786780) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 630578719991365640) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960233) (lf 103365233737766) (lf 16040960233) (lf 16040960233))) (node (node (lf 46732801155093) (lf 139648916504604) (lf 46732801155093) (lf 46732801155093)) (node (lf 63225610018867) (lf 9150395795362336374814) (lf 63225610018867) (lf 63225610018867)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931)) (lf 1040507)) (node (node (lf 10478164980977407000588) (lf 1117004865827602467) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12282306713) (lf 837764092986343468) (lf 12282306713) (lf 12282306713)) (node (lf 778271) (lf 1098981672701820942) (lf 778271) (lf 778271)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 10805780625) (lf 837748699420655632) (lf 10805780625) (lf 10805780625)) (node (lf 138001528627387) (lf 7600878312461798129716) (lf 138001528627387) (lf 138001528627387)) (node (lf 1876163) (lf 792714903646765076) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 3539279) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 9150296712871999160344) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 1144027563506122816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 134153036365940) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 878288798419763216) (lf 1187857) (lf 1187857)) (node (lf 12819243175) (lf 1144013269854748700) (lf 12819243175) (lf 12819243175)) (node (lf 1062962225558880396) (lf 87970057682952) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679253) (lf 882808892869345328) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671562903) (lf 918828892922937388) (lf 10671562903) (lf 10671562903)) (node (lf 8929043885775664726162) (lf 9150503881753393463326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901705) (lf 846767998806310924) (lf 8120901705) (lf 8120901705)) (lf 140204511772862))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7822176171160722800656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685099188) (lf 9371864822732938641460) (lf 12685099188) (lf 12685099188)) (node (lf 7047258149) (lf 792723705108496420) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 837753097870065688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 630578720192692232) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 1099009161700474990) (lf 7315497005) (lf 7315497005))) (node (node (lf 88520417992845) (lf 900827138058944536) (lf 88520417992845) (lf 88520417992845)) (node (lf 855780697633505422) (lf 116553870213148) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523155985) (lf 846770197561163784) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027414004498612) (lf 1071960077353467954) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 88520954929301) (lf 1116999922186387510) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702322573461) (lf 9371783751342576058408) (lf 134702322573461) (lf 134702322573461)) (node (lf 680011) (lf 9002866868873060663308) (lf 680011) (lf 680011)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 9150404794865009737744) (lf 1368103) (lf 1368103)) (node (lf 12819325111) (lf 9371846809433940754486) (lf 12819325111) (lf 12819325111)) (node (lf 15369543845) (lf 1044926383753330726) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 9150539907251877609496) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 103365904850992) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17114718443) (lf 1062952877159186468) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 4496818204) (lf 12013707411) (lf 12013707411)) (node (lf 11879686313) (lf 756691603112132638) (lf 11879686313) (lf 11879686313)) (node (lf 121510330671253) (lf 882780299124572168) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1062977068025610344) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 116553870237760) (lf 3959660571) (lf 3959660571)) (node (lf 12819292339) (lf 6862999537914772619308) (lf 12819292339) (lf 12819292339)) (node (lf 1810525) (lf 6125057700878335901710) (lf 1810525) (lf 1810525)) (lf 3326221))) (node (node (node (lf 13356032135) (lf 3293509) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 9371864802941729341456) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 9150503897146556252218) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 882802294725836848) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43431850270731) (lf 3449251) (lf 43431850270731) (lf 43431850270731)) (node (lf 103915728511117) (lf 918826688060915740) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 6493893499862860808200) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973843176) (lf 1098981674312433702) (lf 15973843176) (lf 15973843176))) (node (node (lf 83418980840616371454885892) (lf 837759151492251678) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031319406406334308386) (lf 9150404802561591132190) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038938879508502) (lf 7231790286609372577804) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816747)) (node (node (lf 10551960982613777399830) (lf 954876383787122766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711590057) (lf 918828887084367916) (lf 16711590057) (lf 16711590057)) (node (lf 14765719712) (lf 792721505279934484) (lf 14765719712) (lf 14765719712)) (lf 3473689))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 90117) (lf 90117)) (node (lf 105014166282395) (lf 1144030864524427348) (lf 105014166282395) (lf 105014166282395)) (node (lf 136351657132184) (lf 9150485875051465343020) (lf 136351657132184) (lf 136351657132184)) (node (lf 942181) (lf 87970862989332) (lf 942181) (lf 942181))) (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 756688302966538264) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 918844280247222336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257833) (lf 103366039699506) (lf 15638257833) (lf 15638257833))) (node (node (lf 87420906365067) (lf 3375485) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884109) (lf 810742494416699420) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 6567707497755597504520) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15839592624) (lf 9003083055948826001446) (lf 15839592624) (lf 15839592624))) (node (node (lf 117110136283269) (lf 918841536971112478) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617462112403) (lf 7600896314765679738910) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728711) (lf 792721504743063564) (lf 1728711) (lf 1728711)) (lf 958573))) (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 1143993478645252112) (lf 417827) (lf 417827)) (node (lf 138001394393259) (lf 9150422829054728552500) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 103364025778196) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793297612932) (lf 3391829) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15637749925) (lf 9371702677753190219800) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 9150539933640156676168) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 1098982773421408318) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 900827137522073616) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040468623) (lf 1144014369366392860) (lf 16040468623) (lf 16040468623)) (node (lf 61028331806735) (lf 6125057697579801018376) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852564565) (lf 1098981674983522352) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 927848737702264884) (lf 10671546503) (lf 10671546503)) (node (lf 64324987412517) (lf 9372062969021915398174) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885013) (lf 792710505600253964) (lf 16711885013) (lf 16711885013)) (lf 1040449))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 7527046280379342618640) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 7379535399074901999670) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564517) (lf 90170691551268) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 927825091357048856) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877768) (lf 116009215361044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676941) (lf 8560036937906308562980) (lf 15906676941) (lf 15906676941))) (node (node (lf 97316510998665) (lf 1144021517937393688) (lf 97316510998665) (lf 97316510998665)) (node (lf 1071961176328683662) (lf 1117002666804314140) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1745107) (lf 8560081958509419560968) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 1062953978281427006) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 927848738104918074) (lf 88520954912905) (lf 88520954912905)) (node (lf 16443154597) (lf 1116985074618204200) (lf 16443154597) (lf 16443154597)) (node (lf 1810643) (lf 6124985643284297842702) (lf 1810643) (lf 1810643)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3162431) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 900799095143661584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200551866527) (lf 9371873831031705026614) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040927463) (lf 801734202898137130) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3244399) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 819741997224149020) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 104459175329854) (lf 15772262603) (lf 15772262603)) (node (lf 1958119) (lf 6567806593440074252326) (lf 1958119) (lf 1958119))) (node (node (lf 15944596496403) (lf 112163272884252) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450129) (lf 9371720695450234617886) (lf 1450129) (lf 1450129)) (node (lf 9002984002601856041108) (lf 1098953083654373384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130805) (lf 1098982770468323390) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627475) (lf 139651063988288) (lf 12550627475) (lf 12550627475)) (node (lf 16577454263) (lf 6863008545114027376684) (lf 16577454263) (lf 16577454263)) (node (lf 6241755165) (lf 846770197963816974) (lf 6241755165) (lf 6241755165)) (lf 3375377)))) (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 720663361889681550) (lf 684626312492679184) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1531963) (lf 9371873825534146887724) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 846766899831537684) (lf 942183) (lf 942183))) (node (node (lf 92918464454791) (lf 3440973) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766245) (lf 918817891967795224) (lf 11342766245) (lf 11342766245)) (node (lf 112713432342661) (lf 1144024264971190336) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241449) (lf 1098976176351641650) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 1116987273641295900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 738678308946083848) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 103365502173226) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087049461892) (lf 1144021518340046878) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133602810945683) (lf 900806791725056030) (lf 133602810945683) (lf 133602810945683)) (node (lf 1630359) (lf 87970326118412) (lf 1630359) (lf 1630359)) (lf 8523800687))) (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 711647910256951312) (lf 1466531) (lf 1466531)) (node (lf 9224227824150620029082) (lf 954862082686713908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 1098981673104474132) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 15637749897) (lf 9371720692151699734552) (lf 15637749897) (lf 15637749897)) (node (lf 8486430125394151096454) (lf 9150539935839179931724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 1098986071956291652) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 89620398440472) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819193999) (lf 927843783054671900) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 738665111048454152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320629) (lf 9002893910262034235440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1253401) (lf 837769597188259894) (lf 1253401) (lf 1253401)) (node (lf 1387172460461588500) (lf 810740296198815784) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777817) (lf 855787292689154060) (lf 1777817) (lf 1777817)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3195187) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 6862999522521609830416) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956087) (lf 900819985864589366) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241477) (lf 765703206855852070) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217674763) (lf 3342691) (lf 42334217674763) (lf 42334217674763)) (node (lf 1417261) (lf 7822320290746845429784) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 116009886548010) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 7010555471708161441828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 792713258540826760) (lf 98966985670684) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416572945) (lf 1144026463994478620) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 882808890184990728) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 1044942878306795588) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780617) (lf 109964249595968) (lf 10805780617) (lf 10805780617)) (node (lf 134702859460757) (lf 9150485872852442087464) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 792721504877281294) (lf 1728715) (lf 1728715)) (lf 3227913))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 12282290311) (lf 1116971880478670864) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 900822184887844922) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 1044928582776586282) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 3178869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 918821190502694940) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 6493884492663606050824) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 846774597621006374) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004497941) (lf 116561319460892) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879653521) (lf 7379508364282998194206) (lf 11879653521) (lf 11879653521)) (node (lf 729159) (lf 846754804666581004) (lf 729159) (lf 729159)) (lf 16712016089)) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12282405033) (lf 7600878308063751618604) (lf 12282405033) (lf 12282405033)) (node (lf 14832804045) (lf 855787292823371790) (lf 14832804045) (lf 14832804045)) (lf 3522833)))) (node (node (node (node (lf 548883) (lf 3490079) (lf 548883) (lf 548883)) (node (lf 855771350710796430) (lf 711647907975233552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559987) (lf 6863008549512073887796) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892581) (lf 8560036929110215540756) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3408207) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289447) (lf 1143997876691763224) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 1144026463994478656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835670185) (lf 127555966599272) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13892706439) (lf 3277185) (lf 13892706439) (lf 13892706439)) (node (lf 12819243179) (lf 918833285130780700) (lf 12819243179) (lf 12819243179)) (node (lf 130306960629901) (lf 103364831543304) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846315699) (lf 1098981674580869162) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 94568939257900) (lf 3691192343) (lf 3691192343)) (node (lf 133603213598867) (lf 1116979577060065310) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973385289) (lf 1098966279404814348) (lf 5973385289) (lf 5973385289)) (lf 140204578889919))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528088969221) (lf 6641584550441164013584) (lf 55528088969221) (lf 55528088969221)) (node (lf 103916399665325) (lf 7822320306140008218676) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315726437) (lf 1098959680724140052) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3473751) (lf 9597722763) (lf 9597722763)) (node (lf 10994520700901422022666) (lf 819738699360550936) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259986953) (lf 9371900865823608832078) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1062977066146562152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750792) (lf 83567178965016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040583335) (lf 109955995140124) (lf 16040583335) (lf 16040583335)) (node (lf 130855776862350) (lf 7010510420318724866056) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905641074869) (lf 103366039044146) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573011789929414664) (lf 918841538581725238) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443154611) (lf 819747495453573160) (lf 16443154611) (lf 16443154611)) (node (lf 778333) (lf 1062952875548573708) (lf 778333) (lf 778333)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 9150395787665754980368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 1116992771199598646) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 855775199403425830) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 9371864807339775852568) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 134154579869812) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1648386740300103782) (lf 882808892064038948) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1204243) (lf 107214866432028) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414416) (lf 1144030862041055260) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762974726248130400632852) (lf 1071960074534895624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 129754989428816) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969714099905612644488) (lf 113262784528448) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307680295) (lf 9371900844932887904296) (lf 34638307680295) (lf 34638307680295)) (node (lf 1663131) (lf 87970460336142) (lf 1663131) (lf 1663131)) (lf 3195149))) (node (node (node (lf 11208351879) (lf 3195205) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 9150485859658302554128) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 1116994970222854202) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 801737501433020464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511141) (lf 1144001175226662940) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 9002641686692668473352) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960177) (lf 1044938478783889446) (lf 16040960177) (lf 16040960177))) (node (node (lf 46731190509573) (lf 139651063988252) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439150206995) (lf 9371756724247253647390) (lf 32439150206995) (lf 32439150206995)) (node (lf 679959) (lf 6124985642184786214924) (lf 679959) (lf 679959)) (lf 1007675)) (node (node (lf 1279072873654419468) (lf 1117004865827602499) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 16711606441) (lf 9150422824656682041388) (lf 16711606441) (lf 16711606441)) (node (lf 14832836769) (lf 738678309751390228) (lf 14832836769) (lf 14832836769)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 79169132396560) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399648939) (lf 9150404814656219037748) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 8560081965106489327636) (lf 1876131) (lf 1876131))) (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653541) (lf 9371657641756916432920) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 1117009263874179136) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 882809991307231294) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 810737552788455440) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879637135) (lf 837769590141796380) (lf 11879637135) (lf 11879637135)) (node (lf 1062970472097464460) (lf 1044923083607834632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121131109) (lf 103365904826416) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893319) (lf 918828887084392492) (lf 10268893319) (lf 10268893319)) (node (lf 8929061900174174208146) (lf 9371864810638310735902) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973286937) (lf 846770197829599244) (lf 5973286937) (lf 5973286937)) (lf 140204511707326))) (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 9150341744470226436112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685099180) (lf 9150512901047276126260) (lf 12685099180) (lf 12685099180)) (node (lf 7852630117) (lf 801730904363253796) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 9150422813661565763608) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259970569) (lf 950340894362599432) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 6272640672762163413028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316511015053) (lf 918841536568459288) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071961176731369638) (lf 136347495432220) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523123217) (lf 765686708812726280) (lf 44535523123217) (lf 44535523123217)) (node (lf 1117027414004367540) (lf 1098981675117740082) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10268893333) (lf 1144021519950659638) (lf 10268893333) (lf 10268893333)) (node (lf 12685058213) (lf 900812289283194920) (lf 12685058213) (lf 12685058213)) (node (lf 679963) (lf 882782498147827724) (lf 679963) (lf 679963)) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 10846928731713944436742) (lf 9371765723749927010320) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 105015911309471) (lf 9150503894947532996662) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 1062940782262845478) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098442) (lf 3309933) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 9371900836136794882072) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 116011094638640) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943823) (lf 1071960076413943844) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 13086752796) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 7379454321087469649950) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 8560172030501967134728) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968363702) (lf 1099005865044639848) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3959676955) (lf 116561319460928) (lf 3959676955) (lf 3959676955)) (node (lf 12282388647) (lf 810742495222071340) (lf 12282388647) (lf 12282388647)) (node (lf 6241820749) (lf 846766899428884494) (lf 6241820749) (lf 6241820749)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 9150512881256066826256) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 96767761317936) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 43431850270727) (lf 3473785) (lf 43431850270727) (lf 43431850270727)) (node (lf 130304812916909) (lf 927833887449874460) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 846754804398145544) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857723297968) (lf 8560145025396877279270) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 99516071190675) (lf 878304192522305566) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 9371765731446508404766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777875) (lf 666609716033650700) (lf 1777875) (lf 1777875)) (lf 17114816699)) (node (node (lf 10551960982613777399822) (lf 1117005970372755534) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16711590041) (lf 927836086473326636) (lf 16711590041) (lf 16711590041)) (node (lf 1802400) (lf 801728704534691860) (lf 1802400) (lf 1802400)) (lf 3490073))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 155653) (lf 155653)) (node (lf 88521357582479) (lf 1144030866671910996) (lf 88521357582479) (lf 88521357582479)) (node (lf 1116992775226982552) (lf 9371846803936382615596) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 827459) (lf 1062937482922655764) (lf 827459) (lf 827459))) (node (node (lf 79791760605864921497911300) (lf 3539273) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 837753097467166744) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 927851479636181056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835915977) (lf 1044932980823097394) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 6936768500368374268044) (lf 819749693805658140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 846758102933078024) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990771) (lf 846773498377797674) (lf 1990771) (lf 1990771))) (node (node (lf 810731505810817156) (lf 927848736225869854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 133602945179827) (lf 7822257243650597011486) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023635) (lf 103364831576076) (lf 2023635) (lf 2023635)) (lf 1711434936395595868))) (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 6346391609265000529936) (lf 1351843) (lf 1351843)) (node (lf 105015911276715) (lf 900818886352961588) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990891) (lf 1044938477575929876) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399558) (lf 3424597) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 9371900862525073948744) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 107762877595716) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 918841536031588368) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819194023) (lf 102258876825628) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 6493992579054663139336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852433461) (lf 855780691592855600) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282224791) (lf 954870335466537012) (lf 12282224791) (lf 12282224791)) (node (lf 64324987412501) (lf 774711499179786280) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 8781442889593360089100) (lf 14564368537) (lf 14564368537)) (lf 8523817025))) (node (node (node (lf 2483200005) (lf 3260721) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 9150359758868735950864) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356244511) (lf 7822257256844736544822) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 1062939682751217700) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3195235) (lf 42332338626571) (lf 42332338626571)) (node (lf 12550758539) (lf 954846689523925016) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485861384) (lf 116011094409236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676909) (lf 8781397866791225835556) (lf 15906676909) (lf 15906676909))) (node (node (lf 97317584773261) (lf 89620801110044) (lf 97317584773261) (lf 97317584773261)) (node (lf 1450033) (lf 1144024264971190300) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 846774595607740424) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 1071961177536184382) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 1116999922454822970) (lf 10805780629) (lf 10805780629)) (node (lf 16443154581) (lf 1144006672785080360) (lf 16443154581) (lf 16443154581)) (node (lf 1810635) (lf 846758103335731214) (lf 1810635) (lf 1810635)) (lf 3457287))) (node (node (node (lf 2617368583) (lf 3326271) (lf 2617368583) (lf 2617368583)) (node (lf 12282306727) (lf 918813493921579024) (lf 12282306727) (lf 12282306727)) (node (lf 12819292319) (lf 9150539923744552026166) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 103365502828586) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577771) (lf 837756396002066460) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 5239505895649074839560) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 846773498109362214) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074131) (lf 113260637044764) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318390276241) (lf 6715425577628246376478) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002017000365523092) (lf 5460875833932270125068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130793) (lf 1098986069003206724) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627467) (lf 918844288233209928) (lf 12550627467) (lf 12550627467)) (node (lf 12282290327) (lf 819749694476828716) (lf 12282290327) (lf 12282290327)) (node (lf 761885) (lf 846773496498749454) (lf 761885) (lf 761885)) (lf 3408145)))) (node (node (node (node (lf 548871) (lf 3408159) (lf 548871) (lf 548871)) (node (lf 855771900802187414) (lf 7822104113566684741648) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576115755) (lf 9150539918246993887276) (lf 34638576115755) (lf 34638576115755)) (node (lf 942187) (lf 7231862348601457147924) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 927825091356753944) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 927853678659469376) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016073) (lf 104466222415934) (lf 16712016073) (lf 16712016073))) (node (node (lf 13892722831) (lf 3359103) (lf 13892722831) (lf 13892722831)) (node (lf 8707709974640019669132) (lf 1144008871808172060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 747685508200841224) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662515) (lf 1044938479052324906) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250813060) (lf 107213658521640) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816619585683) (lf 918821190502973470) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023575) (lf 1044923083876270092) (lf 2023575) (lf 2023575)) (lf 8523800639))) (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 9150296708473952649232) (lf 1351717) (lf 1351717)) (node (lf 9224227824150619963546) (lf 1116991671687970868) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 855765298430066708) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3359063) (lf 2885787659) (lf 2885787659)) (node (lf 8560081976655523119240) (lf 810731500105793560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 129753110380624) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 107212584484888) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040583339) (lf 954865381221548060) (lf 16040583339) (lf 16040583339)) (node (lf 130855776895174) (lf 8560027915313891016712) (lf 130855776895174) (lf 130855776895174)) (node (lf 134706483601589) (lf 1071953475720052784) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1261021641035644936) (lf 878304194132918326) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685058227) (lf 7527082322370501181480) (lf 12685058227) (lf 12685058227)) (node (lf 16711885001) (lf 882808890453426188) (lf 16711885001) (lf 16711885001)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3227955) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 810727102059282448) (lf 125906229436549) (lf 125906229436549)) (node (lf 69823350956063) (lf 918834384642506806) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 792724804620124198) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131685) (lf 9150485864056349065240) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 116010289201200) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079378060) (lf 100066497314844) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11215908654132547092496) (lf 1117005965339246620) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 103363220471816) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 1062957276816310340) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307817394313) (lf 112161125400640) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702322458773) (lf 9371846801737359360040) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 801728704132038670) (lf 2056403) (lf 2056403)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 15503646887) (lf 1143993478645547024) (lf 15503646887) (lf 15503646887)) (node (lf 1144019321196298398) (lf 918836583665762362) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16040911015) (lf 1062942981286101034) (lf 16040911015) (lf 16040911015))) (node (node (lf 918813498284261508) (lf 3277173) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 927828389891653660) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 846753704886501384) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 855787294433984550) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 136350381572124) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 7527082316872943042590) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 639588118269378572) (lf 729111) (lf 729111)) (lf 1121531563521933528)) (node (node (lf 1279072873654468628) (lf 954875282128011340) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12282405017) (lf 9150404810258172526636) (lf 12282405017) (lf 12282405017)) (node (lf 778319) (lf 103363623125006) (lf 778319) (lf 778319)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 756683904920027152) (lf 10805829785) (lf 10805829785)) (node (lf 105016045559979) (lf 819754092523339828) (lf 105016045559979) (lf 105016045559979)) (node (lf 1925349) (lf 846770198366470164) (lf 1925349) (lf 1925349))) (node (node (lf 92919001391241) (lf 3440975) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766217) (lf 6862900447727854010392) (lf 11342766217) (lf 11342766217)) (node (lf 8412634141899923931268) (lf 954876376337989696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 129754989854828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13892837519) (lf 878285499884830736) (lf 13892837519) (lf 13892837519)) (node (lf 11879669903) (lf 927840484519739420) (lf 11879669903) (lf 11879669903)) (node (lf 1062970472097464516) (lf 855771899257929736) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224480056519836713138) (lf 846774598292095024) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 107213926957100) (lf 3691241495) (lf 3691241495)) (node (lf 6863008549520194945170) (lf 1144001175226941470) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901717) (lf 846766899294666764) (lf 8120901717) (lf 8120901717)) (lf 140204310388927))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 756683906530738192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916332548268) (lf 9371846808334429126708) (lf 103916332548268) (lf 103916332548268)) (node (lf 7852597349) (lf 747687708834709540) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3359067) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380184383522) (lf 9150404799263056248856) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 48933703852101) (lf 9372062995410194464846) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1071986464424575084) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 83567380529176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040386703) (lf 112155286831132) (lf 16040386703) (lf 16040386703)) (node (lf 1071970524325265550) (lf 747672310303211528) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 134705544077493) (lf 1044938479589195826) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1261056275853262856) (lf 927848737836482614) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 103915996995749) (lf 9371765736944066543656) (lf 103915996995749) (lf 103915996995749)) (node (lf 761931) (lf 1071960074803331084) (lf 761931) (lf 761931)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 9371756716550672252944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672799) (lf 1144014369366474806) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 882796797167697958) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 9150512885654113337368) (lf 59926403964965) (lf 59926403964965)) (node (lf 972888033719779464) (lf 116011094540324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1648378493627318350) (lf 103365099520036) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3422724115) (lf 4295254044) (lf 3422724115) (lf 3422724115)) (node (lf 1369129474381381648) (lf 1144050653250650140) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 102762974708232082422267924) (lf 1098981672299167752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 130854501072976) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 116553870213155) (lf 2080612379) (lf 2080612379)) (node (lf 11437512784544503578646) (lf 9372062974519473537064) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056347) (lf 1062937482520002574) (lf 2056347) (lf 2056347)) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 9371846788543219826704) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 1144016568389730362) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 103365905481776) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 92363272028188) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 5460875831733246869512) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927409) (lf 1062952877293404198) (lf 16040927409) (lf 16040927409))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 63225878470707) (lf 6863008537417445982238) (lf 63225878470707) (lf 63225878470707)) (node (lf 581655) (lf 6493920523659648335884) (lf 581655) (lf 581655)) (lf 8523833403)) (node (node (lf 1302559) (lf 1117004870861127756) (lf 1302559) (lf 1302559)) (node (lf 16711606425) (lf 9371783753541599313964) (lf 16711606425) (lf 16711606425)) (node (lf 1802456) (lf 747685509006147604) (lf 1802456) (lf 1802456)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 900799095143366672) (lf 303139) (lf 303139)) (node (lf 103916399648923) (lf 9371765743541136310324) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 846774596413046804) (lf 1925351) (lf 1925351))) (node (node (lf 6198790635083801870468) (lf 3244369) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 756688304577249304) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 1144030862041055296) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 104464342712382) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 878301992559493136) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040468647) (lf 100059853537308) (lf 16040468647) (lf 16040468647)) (node (lf 1062970472097415308) (lf 1062937482117349384) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121131093) (lf 1044938479454978096) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282175639) (lf 98966985769012) (lf 12282175639) (lf 12282175639)) (node (lf 8929061901273685835922) (lf 9150512888952648220702) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901657) (lf 6567833600744187363340) (lf 8120901657) (lf 8120901657)) (lf 140204243271870))) (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 9371702673355143708688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916332548268) (lf 9371900851529957670964) (lf 103916332548268) (lf 103916332548268)) (node (lf 7315693637) (lf 103365100175396) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3539291) (lf 11476885643) (lf 11476885643)) (node (lf 12550774955) (lf 9371783742546483036184) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874249) (lf 103363220496392) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 6494001601647080685604) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520417992841) (lf 927848735823216664) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071953479747289230) (lf 139646432968732) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535388905489) (lf 846773496096096264) (lf 44535388905489) (lf 44535388905489)) (node (lf 9150688575524852891828) (lf 882809993186279486) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88520954929289) (lf 102265520652346) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058197) (lf 918826688061112360) (lf 12685058197) (lf 12685058197)) (node (lf 614427) (lf 1044912086343876620) (lf 614427) (lf 614427)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192706764834) (lf 837748699823554576) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140200551866551) (lf 9371864823832450269238) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449944167) (lf 1071947981517602854) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136196747268) (lf 3342701) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 9372062965723380514840) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 1071953475720077360) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 1098981674178215972) (lf 1958123) (lf 1958123))) (node (node (lf 12013756563) (lf 109962102112284) (lf 12013756563) (lf 12013756563)) (node (lf 1450157) (lf 9371702681051725103134) (lf 1450157) (lf 1450157)) (node (lf 9003002018649834406084) (lf 1044909887320621064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 1071986466303623276) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 136350381572160) (lf 10671579283) (lf 10671579283)) (node (lf 12282388631) (lf 7527082324569524437036) (lf 12282388631) (lf 12282388631)) (node (lf 761941) (lf 846767998940528654) (lf 761941) (lf 761941)) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3375433) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 9150539902853831098384) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 9150539925943575281722) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 1044931881311469616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789811215) (lf 3539321) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 954855485616750620) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 639585919246123016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857723297968) (lf 8560172046994641551398) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 117110136283283) (lf 89620801388574) (lf 117110136283283) (lf 117110136283283)) (node (lf 92487031319405306755432466) (lf 837756396404949022) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777863) (lf 738678309214519308) (lf 1777863) (lf 1777863)) (lf 16846315707)) (node (node (lf 10551960982613777367054) (lf 1144027568137027662) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16711491737) (lf 954857684640202796) (lf 16711491737) (lf 16711491737)) (node (lf 1769632) (lf 103364831641620) (lf 1769632) (lf 1769632)) (lf 3522841))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 548869) (lf 548869)) (node (lf 105014166282391) (lf 1144050657881211000) (lf 105014166282391) (lf 105014166282391)) (node (lf 136351657033880) (lf 9150503889449974857772) (lf 136351657033880) (lf 136351657033880)) (node (lf 827427) (lf 1071944682177413140) (lf 827427) (lf 827427))) (node (node (lf 79791760605869319544422404) (lf 3375437) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940892388331929608) (lf 83567178907672) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 117111747322053) (lf 954873077803057216) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712016101) (lf 1062947379332612146) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488486564) (lf 837764092583575580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 666607517010395144) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 855787294702420010) (lf 7852679219) (lf 7852679219))) (node (node (lf 954846693886673028) (lf 954870333990141982) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816485367955) (lf 9150422816960100646942) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728663) (lf 855771899526365196) (lf 1728663) (lf 1728663)) (lf 2089087))) (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 6641539514444890226704) (lf 1368227) (lf 1368227)) (node (lf 7010609527555859234970) (lf 918833285130879028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 1062952876085444628) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399556) (lf 3473749) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879653513) (lf 774702703086764056) (lf 11879653513) (lf 11879653513)) (node (lf 15503843527) (lf 9372062992111659581512) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 1062957274937262148) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 1116999919636250640) (lf 26939175837705) (lf 26939175837705)) (node (lf 11476983951) (lf 900822184887795740) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 846766899026231304) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 112434528969722038816768052) (lf 8560145030894435418160) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 1116999922052169780) (lf 12282159239) (lf 12282159239)) (node (lf 64324987297813) (lf 9150359772062875484200) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777865) (lf 9002803818478277361676) (lf 1777865) (lf 1777865)) (lf 991297))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 9371720687753653223440) (lf 125905424130181) (lf 125905424130181)) (node (lf 69823350956091) (lf 9150422830154240180278) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 1071946882005975076) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 3228003) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772115115) (lf 1116976278525181976) (lf 15772115115) (lf 15772115115)) (node (lf 128106595147973) (lf 950367283447365652) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906480301) (lf 846770199440212004) (lf 15906480301) (lf 15906480301))) (node (node (lf 97317584773257) (lf 107212987154460) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416605737) (lf 954875276826345500) (lf 35737416605737) (lf 35737416605737)) (node (lf 1990867) (lf 801715505831755784) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 1098982775300456510) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876937) (lf 1144021520219095098) (lf 10268876937) (lf 10268876937)) (node (lf 103915996881045) (lf 7600959370658021179432) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 738678309348737038) (lf 2056413) (lf 2056413)) (lf 3178761))) (node (node (node (lf 79187223900077411688054791) (lf 3350935) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11342766215) (lf 927820693310537744) (lf 11342766215) (lf 11342766215)) (node (lf 17114325175) (lf 9371900852629469298742) (lf 17114325175) (lf 17114325175)) (node (lf 15638257863) (lf 855777398426681386) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 86865713807388) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772278987) (lf 5460866824533992112136) (lf 15772278987) (lf 15772278987)) (node (lf 2089199) (lf 7010555472807673069606) (lf 2089199) (lf 2089199))) (node (node (lf 46731190509587) (lf 113262784528412) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686313) (lf 6862999530218191224862) (lf 11879686313) (lf 11879686313)) (node (lf 729171) (lf 720654015100207116) (lf 729171) (lf 729171)) (lf 16712114409)) (node (node (lf 837756402512576650) (lf 954873085252239432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16577388711) (lf 7379517379178834346028) (lf 16577388711) (lf 16577388711)) (node (lf 1810645) (lf 792711605111881742) (lf 1810645) (lf 1810645)) (lf 3440913)))) (node (node (node (node (lf 155659) (lf 3440927) (lf 155659) (lf 155659)) (node (lf 855771900802187406) (lf 9150269686876188377104) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11585104751532957909018) (lf 9371900847131911159852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876611) (lf 846767999343181844) (lf 876611) (lf 876611))) (node (node (lf 84122371432581) (lf 3490125) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879653543) (lf 954846689523630104) (lf 11879653543) (lf 11879653543)) (node (lf 125907840311429) (lf 954875276826345536) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016041) (lf 107764757299268) (lf 16712016041) (lf 16712016041))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488437388) (lf 837768490630152220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 765699906710355976) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846348531) (lf 1062952877561839658) (lf 16846348531) (lf 16846348531))) (node (node (lf 1237015) (lf 918841537642201128) (lf 1237015) (lf 1237015)) (node (lf 133603213631667) (lf 927828389891932190) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108004269683425430) (lf 1062937482385784844) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8523735103))) (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 9371657637358869921808) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224218816401005428890) (lf 1144013269854847028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8929278100447367282850) (lf 882786896194338836) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3408215) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 9371756720948718764056) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 9372062994310682837068) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 130852622024784) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389073414974177288) (lf 878288798956634136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16040419471) (lf 1116994970222805020) (lf 16040419471) (lf 16040419471)) (node (lf 113813011087502) (lf 6494001586253917896712) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905641205973) (lf 1098975073886928944) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573011789929414664) (lf 107214598045750) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170917) (lf 7822230227550390878248) (lf 12148170917) (lf 12148170917)) (node (lf 14564270233) (lf 103363488907276) (lf 14564270233) (lf 14564270233)) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3277107) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 7527082309176361648144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576148511) (lf 927841584031465526) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443613413) (lf 801732003874881574) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 9371846792941266337816) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 116010423418930) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324303) (lf 846774597486788644) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 792721505079378056) (lf 107214597963804) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1369129474381414440) (lf 1144027563506122780) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974726248130400632900) (lf 1044938476770623496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 1098986073835339844) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942553) (lf 112163272884288) (lf 14563942553) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 9371864816135868874792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 103364831592462) (lf 1728667) (lf 1728667)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 7527172381168909221904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592305) (lf 927843783054721082) (lf 4362592305) (lf 4362592305)) (node (lf 16577781927) (lf 1071950180540858410) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 3309941) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884139) (lf 954849988058529820) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388921869) (lf 7231754255613330292744) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 882808892198256678) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074117) (lf 136352529055772) (lf 46730922074117) (lf 46730922074117)) (node (lf 32439284441139) (lf 7600869293167915466782) (lf 32439284441139) (lf 32439284441139)) (node (lf 680007) (lf 720657313635139596) (lf 680007) (lf 680007)) (lf 2056315)) (node (node (lf 1279072873654468620) (lf 954875284275494988) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16711606453) (lf 9371765739143089799212) (lf 16711606453) (lf 16711606453)) (node (lf 1040479) (lf 1062952875682791438) (lf 1040479) (lf 1040479)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 10805829777) (lf 810727101253779472) (lf 10805829777) (lf 10805829777)) (node (lf 105016045559963) (lf 7527091336166825705524) (lf 105016045559963) (lf 105016045559963)) (node (lf 1990885) (lf 846773496901402644) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3457359) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749927) (lf 711652308303462424) (lf 15637749927) (lf 15637749927)) (node (lf 8412670170696942895236) (lf 1117005965339246656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 130854501482606) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 107212047613968) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040468651) (lf 1116991671687872540) (lf 16040468651) (lf 16040468651)) (node (lf 990904631520952460) (lf 882793497022201864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 855787295105073200) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 918828887084204067) (lf 10268893331) (lf 10268893331)) (node (lf 8929061901273753084066) (lf 9371846796239801221150) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973385241) (lf 7231862344203410636812) (lf 5973385241) (lf 5973385241)) (lf 140204511772910))) (node (node (node (lf 872488965) (lf 3260715) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 7379454313390888255504) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916332548268) (lf 9150503893848021368884) (lf 103916332548268) (lf 103916332548268)) (node (lf 7047258181) (lf 765702107344224292) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 10994736873683535806474) (lf 9371765728147973521432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 9372062998708729348180) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930564993069) (lf 1099008062188847212) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 79724190736521) (lf 107212584779800) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583311) (lf 113254932676636) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 8560036922513145774088) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117027414004498644) (lf 1062952878098710578) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1261056275853246472) (lf 954870335600754742) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 134702322573477) (lf 837761893963087912) (lf 134702322573477) (lf 134702322573477)) (node (lf 761883) (lf 1098981672567603212) (lf 761883) (lf 761883)) (lf 3260675))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 819734301314039824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11732696719620923932726) (lf 9150485880549023481910) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 16443547813) (lf 91270203179046) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 3178861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 9371873814539030609944) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 103365233762342) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1648386740300103758) (lf 1044938478649671716) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10403094675) (lf 10939269148) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132547092496) (lf 6641584558137745408030) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726246480931749908) (lf 855758701360300040) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 134153036005456) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946378259) (lf 116559171977280) (lf 1946378259) (lf 1946378259)) (node (lf 11437512784544503480342) (lf 6715425585324827770924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126020867216195738) (lf 1098966279539032078) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 9150503874056812068880) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 9150485882748046737466) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 855780696961564720) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 900812289282998300) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 720654014831771656) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709681) (lf 1071960076548161574) (lf 15906709681) (lf 15906709681))) (node (node (lf 83418980840614172431630340) (lf 878301993499017246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 819741997895434270) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 974871) (lf 846758103201513484) (lf 974871) (lf 974871)) (lf 17114816755)) (node (node (lf 10551960965571011592206) (lf 1144026468625399884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12148088985) (lf 900814488306450476) (lf 12148088985) (lf 12148088985)) (node (lf 14765719712) (lf 765699907515662356) (lf 14765719712) (lf 14765719712)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 918813493921284112) (lf 319523) (lf 319523)) (node (lf 138001394393267) (lf 837768491032854580) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 855787293226024980) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 3342673) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 7822176175558769311768) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302181895) (lf 1144050653250650176) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 1044939577892864062) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898509) (lf 878304191582781456) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819243151) (lf 900819985864507420) (lf 12819243151) (lf 12819243151)) (node (lf 1695823) (lf 1071944681372106760) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 1062952877964492848) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546515) (lf 107214463828020) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 9150539910550412492830) (lf 1482805) (lf 1482805)) (node (lf 1777877) (lf 846773496364531724) (lf 1777877) (lf 1777877)) (lf 1148555360443678910))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 6641602564839673528336) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685050028) (lf 9372062981116543303732) (lf 12685050028) (lf 12685050028)) (node (lf 7315693605) (lf 855774099891798052) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 11611234443) (lf 900803493190172696) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877828) (lf 116007604191240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726061) (lf 846768000416923684) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015049) (lf 954870333587488792) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071961176731369614) (lf 918844280247222300) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1513254010118275088) (lf 7010555456314998652936) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1103514964915290292) (lf 104466221760574) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10805780631) (lf 107214866481210) (lf 10805780631) (lf 10805780631)) (node (lf 16443220149) (lf 927833887450071080) (lf 16443220149) (lf 16443220149)) (node (lf 1007643) (lf 1098955282677628940) (lf 1007643) (lf 1007643)) (lf 3326211))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 10847144904496058220550) (lf 9150422809263519252496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819325087) (lf 7822347328837284118582) (lf 12819325087) (lf 12819325087)) (node (lf 7047274535) (lf 1098969579281874982) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3162479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 756691601501437980) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 12617146448) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 8560145024297365651492) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 109964249595932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879653521) (lf 774706001621647390) (lf 11879653521) (lf 11879653521)) (node (lf 8117540287063797563540) (lf 1062924286098538504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131113) (lf 1099008064067895404) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671579275) (lf 136352529055808) (lf 10671579275) (lf 10671579275)) (node (lf 16577388723) (lf 9150395803058917769260) (lf 16577388723) (lf 16577388723)) (node (lf 6241820701) (lf 8560036925811680657422) (lf 6241820701) (lf 6241820701)) (lf 3293455))) (node (node (node (lf 40133852274697) (lf 3408201) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 9371900831738748370960) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042086981) (lf 9371900854828492554298) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016103) (lf 1062946279820984368) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884133) (lf 1116985074618007580) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 720657313366704136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15973843120) (lf 8781532975879558823974) (lf 15973843120) (lf 15973843120))) (node (node (lf 117108257235077) (lf 107212987432990) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031319406406267060242) (lf 7379535385880762466334) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2023641) (lf 747685508469276684) (lf 2023641) (lf 2023641)) (lf 16846250171)) (node (node (lf 86441664369572064459407374) (lf 1117009266760155220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100067639099544) (lf 1116987273641459756) (lf 100067639099544) (lf 100067639099544)) (node (lf 843877) (lf 855771900063236116) (lf 843877) (lf 843877)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p31787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91e3b387028487091c12182eb05463f1c3814243848e1adc1518d5d051634d432f82431a8e09c469d8fed1fd60dc441987b1104a097c00686b11abe18cc7f446b19fde091e35b82a31aba0a2c69a865f0486351c138839f1f8e350411290010032006c01a805500ba091c02c8cf11ab2341c2398637074a35346b186b11a763f9c7e98fbd06e220d427584fb0f6a357c46386110d2e1b2a358c1551ab218dc239865f0d621a9c16486cb082a13ac6ab83d304ba208c41287ad0f6221c4466884b090a19ec1bf854b0eba1c1439e46b19ab233c46af851909f61ac2800c6b7054635741458d350cbe090c6a38271073e3f1c6a0822504ae185431886530cb2195c6af8d591ac611cc3838d4d1fd234ec4cd80b7059203ac20a81191aae0d441e9884304ba3ffe3da88269337089412b86591ab2194c6af8fc71a8233c428c84fb1336290a7f4cff90d3620ec465c6110f82232a35bc39f1f8e350411282cb0d6e3fa469d46b78d6e0a8c7e387008d6f0e7c165828b1a6a090c6a38271044a0cbc1968cfd1aae01941e9825b104620943d687b110e223343d7884b118a1adc12b803500aa017402c8cf11ab2341c055847302aa005235bc2a31aba0a2c69a865f0486351c13886310ca6196432b8d5f1ab2358c23987070cf618441bf87210d6e00142424ff78d7613ac27d86ab1ab13fc60e28d1884870e7c11282431a0e01647fb82570c2e3fc47b54ffd85a23fee7e18d3a9fe305641cf8ff09ff31a6c15a4ff78486341c138839f044a3fcc69d828b05463fb469a8d5d07a23fac32f8f6b10621c343d68d63119a18d433d875d1a32071420146a58d461a942eb4feb85963f1c7f58d409fdb34ec16582711f8e3fb46a04ff5904623fc41f4ff187e20612121c2431a763fc47f9c2e71a993fc61cf82251fe2185430b8d4d08360e6c01482c89fe30e7c11282570032006c7e1839b0c4a0b227ecc05519e200647e38d41044a0b746a68d5f1f73106c7ec4243873e3f1c6a0822504863ee47f4c2cf05a233c46af80550ca6095a7dcc39f1fd20f4412182a31aba3f1c1458d3504e235041128ff10c2e194c32c82471f720e646af8d5909d600a434d84fb056a33c441880ef0f5a046441f83509fe30e7c7f88d630c6a197c1128257003600d402a805d073233c46ac862508e63ef427584fb0d96357a7f8c2250cae1c3412b801b0731090e138839f0596090c14582a31a6a357432f8fef1abe1a6c31982b510621eb4466867b0eba1c7c6b1870d0e713fbe17f8d4c9fd309c47e38d411fd20b2c7f6c28b054634d46ae865f04ba20943d888331fd73f4c15a8cf10d360c046af4fe9873e3f9e1388fc71a82089414582a31a6a357432f825d104a1ec44198fd319e2015412b86531abe1a6c16882b49fa702b416782b29f8f3f4c7e34fe5904a3f8e480883291d71c9c42488ff11d53f860aa83769fbf02b415d869d0d3635843dcc6f31abd104e3dc884e876b08941da84129fbb11d402e865909293f6e23a805d0cb2125a7ecc6a705911fc63de87f09faf23fc4184fd584ba0de428ec8251202212a28cc51d0b8a14627e9c2f31a993f4646d8fcf917e1f5a7e6c8f110e93f26386839a9f8f0a6c1128fc51ab23f1c7e48fcb9f7609427e4c0591a0e01546788035003611cc11286170c6219343298657049a35746af8d6309f6153424288710f5a208c41888c31f9234ec110869b015a0b5c15c840b087b10f46a64fc9862e0c541888d6119fa34d434c865d00ca087c30882630e0e0f441cc8d469f8f0a6c1128fbb049d3f16112805d0cb2094a7e0c8f11035266631f804504791ac65ee8999074234ac7e0825704a23504151828b132e357205fc6b1017e0b227e0cfc11a0e0a6c128824f0c2a195c00c8d6305920e946a38fc3883635327e0c0590536093a4cdc3450cea266412b8653065e1bf24cbcd350cea0d1413d8fbb17ba197c4cb89991336006c01a805500ba01646788a431ab2341c31b8fbd1a763efe19787009f7b02b43e887ad104620c412e82b307a20dbc20583951a8d1f463e8887101ba05d42424fbb877635327dcc6310ca6357c34d82b51f6f1aec41888ff11ad104e2098395072e006c30b8256948733c41a28cfd029604745214fb58bce167c2fb4fb38442019412f4fb18fc63ebe487880a9f5b15e440788f911613eae1d983d908053ea6529872514f93e9e031865f04bd3e963cb85d10a593e8e2ba81b2910723a44414d2d84f609cc6964fa18b5217e275dc21f043a088475d42e3816e0b8c0754f9f899a131c2c7470f8b1e175c387862f0ef21d6a7cec42f1f371dfc3be862e9f333dcc1098f9783be00ca26dc65f04c1135e26d857d09ad1aae23a855b0caa1262354c6ab0d52175a7cac90711453e4e2ef85511f2307ac7c7c8a511f2200a7c6c4df09fd3e2e720829b1cf13e266be829b1b053e1e2d38f7f1f0b17142fa4f8389c214ba7c0c4a10a653dfe250852e9efb1dec3cd4f7b8bd217d27bcc4e10a292446405890f0fe5204e40988c112213dde0ec840e8843108405e82c8885312e4240853f10e6240444d4427885217542134f758cba1a7436a4f73833e07741094f718be207542d94f6f83c208327b6c36f075116ce22480b88ad315042b485b30aa502e60ca81f8816b02d405c85d69ed705641cc4f69843a08e27b3c05301d9) (ReplayFast.packedGroup 6 0x3c12f851d06f921d64cd8d3b202602b443a4a3f84ae0cdc02a8a3e8fa70884411883104be002415b47b592021f4a006cbd90f6a351c00680290032266c69a8d3b0442090c138822505460ebc6ae82570cbe185c12e83d107312f663da8d47001a02a400c899b1a7608843f68225104a1ec441982b70d36357c32983af04ad1ed600680a90032266c69d82210fda08943da88250f6220cc15b869b1a9a357c3298fd88f6b02a47de800d0032266c69a8d3b04421fb4121827101ba089412e825f1f660f441e9800b19fa355c08783371ac21a7415b8833106a1ec43da88e1109a1b4c3c3846d08160df480a870704ae195c6b1400d9a6a090c5ec899b1f8e02a40068d47202620d43da884d10661ec4470882510621eb4466883f1a6a34ec11087ed048609c406e8d4104ba097c7d983d107a6002c67e8d57021e0a8c19b8d5d1ac21a74369834f0f0e11b4205837d0c061e9433d5013933634ec11087ed056e3fce34d8d4d05fe357a7f4c8351ffe3eca006c00d1a993ef669a8bd90485003612180a90052266c69d82210fda0bfc6af869b056e20cc3d88825001a0f447de400d85fe357c121823f133634d469d87ed04e208941ca839908161c143868d630c762f64110825f001a3fa27ddc69d1ac12f6632f82a31ab91eae3d58014949704741a64a3f99e21fb406e8fc71a8233f40a5811d147d266e7f98bd90d5a3eec525840b04860a8c6ae87ed044a0b2400c80b713352f667dd8bd89fef1ebc00a4bd984860a8c7e38a4b081608945ec86fd0ca61a9c12b801905912f6617590129497090c1518fc70e023fdc6a383af0fda03741978a4b1f862f62525ccfd01ba3f1c6a082e9057a33c40a5811d1495404e7e3824305461bf27fec2091a313fde7fe901504860a2c69a8ff707a6355c7f99012a02b090c1458d35043e03741e183c11ac6341c383815506f9404e3f680dd17b210546a64ff79ffa090c1518d5d051634d432f821f0fda09c406e822506f23f841bb86030c1a1c1c683800b1ac601641e682610cae095c41182eb05d21eb46af8cf111ae3fda7fec24304e20a2c69a82a31aba197c42587b1104a3f5610f825d04be0f4c0328d57065633f23f6c24304e203747e38d41044a0b2c3f686150c9a194c32b8d5d1abe358c16e82d119e234ec6a680b70592102c7fe84151a8e355c1118707051634d432f83d31fa91fb63f68d4ca023197433d47ed859608943f680351fb11fb61658fc71a8208943f68d5f05ba40423f6c2cb044a1fb4808ccf100aa3f62807c4750933144424c500d88e619042a684848fdb0b2c8058d070fda358c1e4843ea017089402c83c704ad1fb61658fc71a820b3c69d82250d4e1fb47ecc3bb04ad3f2e28685070bad1fb67e38d41059e34ec16580dd044a006402e8fd9059235646a3840b08e619042a682230e0e05541be88490f5a1fb4438817901a61212121c22504860b2c7e582431f8e35043298d5f05ba33c46a6900987763f92121c2431a99401e47f88488ffb06d43e1c7c30ff9401642688f11069400e3298702a0033fc42044fef866233f27f6c0750b1d2f7623a8498932f01e42c748ed90ee239447642438776090c6b180dd0d6e356432089970ca6357c7f28cf10a3213ec5ee82e7148634ea7f2c22500aa0bf41274a438d3608847f249978486358c35b8d590c8211cc112825104aa0b9c17e82ff006a016469d8cf11abe341c11080ad0d3613ec2a682b7090a20c447f88708487089432b82431a9a0f2417382508f7b1f4c358c90110810dc632b822506e1090e32b822504860dc61e182508487195c7e382251fde090c185805507860952121cd3b1fde357c34d822107920bf435b8cf11ab202b427d863d132d037612186b105960dc46b18fef01b90dc61cf8243044a1ef412a80591a0e015467880350d620b2c35b8d5908e6290c3208d4d05ce0bfc69d8d5f06e202b427d82b71fae1f423dec6b110ea1ac416582430ca61ef469d8d5f06e218c41cf86b71ab2290c7f2c0ad09f6265e35d88d70f5a20c415b46b184860e7c7e38d41044a0944127865300aa357c4cb86b0848735341cf8fe51486090c7f5c40b08693f961388a430486102c1cf822505963fcc69d8fe51a8e0a2c1518d351aba197c6a682fd05fe33c46af80ad0d3618cc7de82b707a220c41cb87ad0e1a23346b1871f0cf53f967f98d3b0596290c121836f1a9a0bf417f8cf11abe02b434d8fbc9fa712b424b4fbd9a7609c414582a31a6a357432f825d1fca0ada3e0c7c111b93ede47f88229487087c69a828b044234ec1cf822514861ef432982eb04a1290e1118d47044234ec11282cb1fb2093a3decff30d61090e1cf8fc71a82089412187bd05960944127865300aa357c4cbc2dd19e11ef61cf8243044a1ef43298fef04a11ef612180dd1ac61ac47f98d3b06e2357c31d839f0d6e35643de887599e20bf46a647bd815a13ec7db82b88d6f089402e865904a91ac66af839f1f8e35041128fc504a2093c6ac864d00aa3574678851909f6290c4cb83350df90dc66af839f1f8e350411286990d36358469d8ff31f8a093c6ac805519e2146419784fb148503766af839f044a195c1288255006a015402e805919e2356468380dd0d360dc206ecd5f0c7a13ec23986bb11b2236c3da87bd10ea1f5c242817501ba02b41b8cff31a75)) (q (ReplayFast.packedGroup 6 0x3fc41ff4ff380223fcc17c8d4c9fe700346958ff3008a341c6a683b1087d3fce7f99013873e10fc6a64ff3801a34ac0ae8fd91ac6190c51f821d047a3fec40b88ff10623f0c6af800d1a5628fc205821d1ff13fae7eb88169fb308ac1d9870d07313f0e0088d4d075a3ee243cc8bf10f1107e7db88168487185c31286ca82bb28fc0068d2b197e00a400d815d04860b2c6a6841b083e34ec16982d519e2357c07985138a16144c2eb42439a9a003469581591a0e011451f83870816004410e8cbf0fda106c69d82b3074e358c7dc8d5f1ff220d4478881b047209c420087670ed2357412182771a693ee617d843e85670034695821d047a205c47f8831056a0acc34e80af1ac20c8c67e4a3f9fb210e46a6466d80a606122acc6f50dee35846af86610d3210f63c786d2883b0b2c21e41c98cca18ba03cc4a500650046115800d1a56087465f8d41002209c413982811a6a35741ed866904de0084011807900ee07241ca839d073e0ec41d986170c4a1c446838d631fce163c0228643047a1dac40f8695117e12b47cf88791ab21016239854d090507266a0800d1a5600441398d3504e20f6c11582811aba19a4137807700f2008c65f8fb90c2e1c441c4858f0ed610142d7869480233504115800d1a56087420e83db147e102c7e18d3b059a0724336826f1a9a0a5c1d687ed083e35747f5862b0e0a0e4c3868d630ab2205c47f883111863ef400880af1ac20cd467e4559801a34ac10e8cbf046e08e41d380350092010468380331ab233c405a855903153fae0068d2b059a08ac10e8f6b1fe6341c6b08045066a08e467e8817015e23fc41882b28cdb0034695861f0cda19a46b08d5d0c723fca0e4c40b197e005c011807900ee01cc7f58cfd0e221c341c4858f0392358a7e1cfc3147d3fce115800d1a560874166869d056a20d4478881b046e08e41cf80451ed6341a7f5c3db0456008c7dccfd907312f660578fbc839300346958643043a0b3405782b3106a23c440d8237074e341c0e48184947f10741ed822b1f722f640118a3e9f7310741ed822b0c3e3f641cb4bd99a8210741ed822b001a34ac10e826f052e357431c8bd91a760b346a683ad072e0e54382870d02ba056c0ac8d631a0e01141d38235102e206447f89011062230c42080111ac20ccc19a8d57042633f40578fbd069e2d96222844316c9004634e865d00212f6620e8bd907b60ca46a6822b075a0e5c31282c905de1bf25ecc3db045600a451fcfd90729107669a8d4104560034695821d197e28fc47f88171a9a0eb45ec87ed047200d40008003009201140208d591a0e33c423a8159030a062c0e481bb038a15647dc86170e261c4405a858f0066129403a84950a12175c20e81e7072a0f641084fb982b208ac0068d2b043a3dac1cd83d10816106c12d8d3b104a3f8c15947ed875a003469586431ac61c343f64bd98456003469582cb05b20b3416d8cf11a76357c05b8fb88fdb003469586310c721fb46ae44998c9e00346958035009201140208d591a0e33c423a855b093128fe69a8d41147e2f647ecc3ad1a9928fe4188823001a34ac10e83d1147e096c3048661001201946b08cfd1fd60adc7ec4feb801a34ac1668fd9865e34ea5eccd351a8208ac0068d2b17b20e547ec800d1a56102c10e8ffb1f8f20c441182b505661824004825e97b320c469a8d41045600a40ac8d0717b23f1c1cb86250e1a358c7f38feb059235341778ff29ffb13ac35d4feb801a34ac10e83a71062208c69d87d3056a0adc3308009015a02bc6b0825b19e233f47f58d4d06063fce3c18d5e9fd70cdc6ab844317b53f9e0068d2b05960b341648d3a9f8f00346958fc71fb30b347fd4fc788160034695821d056a3fea5ecc00d1a5620c44118d351a820874304825d04be00240328cfd17b2102c7fd8fbd843a0b341594bd982b2341c0148d4104560e5c38987110e1a358c5ec8d5f001a34ac1d3800d1a56087434b8fbd1a761a741668d6105660cdc6ab844308a21e646174fbd85920bbc6a64bd98d361a6469d832f1ac128fe0068d2b043a0f441ed8d3504e609724cdc6f71ab921d61ed84008fdb1d9c39c47b18d7e18ba3d6c55b0e810ed60f28d5885fb01e4137424387b6089c38687630732008c0ad826f0ce2163a0f2c00d1a560e841d18d071ac6016c355400d84860a2c0064011856e004430840dd83ca078c019400d9a9a090c13887ed133634ec69a8fc70546357432f87b10fa61eb441f8d4101ba00341a740dd848609c43f6899b1a7634d41518d5d0cbe1ec43e987ad11ae233417f82fd1abe33c43198a430cfa1aec6ac84ad09d63f72006c00d01ba0f641da40dd801a0ebc4cd8fc70fda037469d82210486355c19d88751fd63f9a43ac44b0dce2f823d8c00d075e3f1c3f680dd1a821ec451f8d5708de2f6a3d8c99b1fe634ea006cd3504860a8c6ae865f133634ec11082711a8e21d441987b1104a09747d983d319fa355c006869d066e3582006cd471a6a090c138899b1a7608847e382a31aba197c43a88330f62209412e83d31aae3ecc67e825f00be238441887ad107e00343f68d41066e35841a886d50232147c7fe811690eb34d412182a31aba197c4cd8d3b0fda09c406e887517b2102c6a683bb086d28fe4cd8d3b044a1a6c34e8d5f1ac2194c51f4bd984420ad4159860d0012) (ReplayFast.packedGroup 6 0xde442788e5105220dc17c8cfd0646358434e866100110be6057806505f20aea149c0111a8e03d46b18707001a34ac1d180071aae087418a8311062e33f469a8d6107a6019433083790a3a098a07ac00d1a560a4c07a863f0c720b964cd8d5e8463180c2ff821d104e213412e823106f10a4e30482931ac20bec3dc42938022351c0038d5702ae34d41e986090c1e1a5c0068d2b043a1a7434c8d3b1abe08a418a82e5093233f40328263104a24043d7829308160b246a680a9002a055468383cb086d0a4e0068d2b043a055c69a86090022351c0038d5707a61a7469d831519fa019413188251202212c34c8d5f05ca1834809837882af0c4418e8fbb1a7503d60038d570022351c0068d2b043a03d40ab83d107a634d4188831d06360a3c69d8d6119fa103432e80af1aba0aec41a86f711e2357c40d82d5082d055e0ab8d61063a34d432f86f51ab9055e30580071aae00446a3800d1a560874330865d1a6a3574188831b052634ec67e840d015e0aec41a88f1109a0dfc1bc8155073e341c3b3900081eb055c6af82fb01ea358217dc0071aae00446a3800d1a56087418b831d064634ec69a8cfd076a0f4c03288351ffe098a07ac1571abe001c6ab80111a8e0034695821d05f6240441983b51a760c541888cfd1a6a01941e980f504c50ed610e840d05aa3fe217dc007076a355a0abc0071aae00446a3800d1a56087437b8d5d02ae34ec20682fb1a6a0c7418d8d6119fa02bc15d883312020ed6470843c85f7001c6ab80111a8e1bdc6ae84991a9a0bec0ab8d3b081a0034695821d07a609dc12e8823104a23fc4808817106608ec7ef82bb074233c405480af1a0e33f40298233827603aa0abc0071aae00446a3800d1a56087418a8311062e33f469a8d6100ca0f4c13b84db01eb209c3c788f111c61b4a004c26300120aea003c00d1a56055c07a8d3b000e0b3416a8d411abe0c6469a8277133503d60ab800d1a560c4c1928d4104e634d2003c157001a34ac10e800711e220d407a8d4104e634d419983311fe1001e0ab82710022351c0068d2b043a206c41388c704660ed418c831f064234d467e8d6104ee019434e86611aba098c1e880071ac61d9c20b84011abe0e7c24c823c800f08741d18707000e08f220bc00d1a5608743b38416876b08cc40d815704e200346958d4104e60a0469a8d5d06660ed437f441788020e7c1e289991a0d0ed60088d47001a34ac10e83b51ac60e8c11e80450082341c6788d4d077a0c0c21f43b587c20034695821d0ece126411e839f080108ce42687b302ae09c40088d47001a34ac10e86030c8618e41188d631aba08cc683815506f60f446a68767077e1002119c00d1a56190c6b1863f1abe19146ac815704661814300821d00b6156c35584eb0a2233c405682b7107222fc3eb80d9076a350418c831f1a6a33f40328015078a054c0c543b582ae00346958273023a3fbc69a41578022351c0068d2b043a055c69a8319064a0ccc1988d411a76358467e82cd0d3a3f0c41a883b11e2219c40d88dd046a0e7c1d083a31a0e358c19686310c8a18e419bcd591aba156c3b38740865b00446a3800d1a5608d41d18d630742341c10e8239006a012424c8d591abe3ff435541578022351c0068d2b043a0cb469d83b51abe18fc34d82d5066e0e7c1d083a31a0e358c0ab836f037623c441a82b70006002411c841f04b506ee10e881b104e08e4000825a82af003469582d50c7e087465f8ff91f8e20d447f88f1102e209c11c803500020124020825f04b63564678865b0cbe0f4423a86550ab61aac2878d5d092e0634284818b0ece133426381bb005e055c38743b59a9a0cb469d800d1a5608741da840b082e0b346a0831f064233f46b080af0d3a19847f482ba882f35341da8419082e102c1968d3b0022351c0068d2b043a0cdc7e383a1074623fc6838d63102e3f2c24c8238876b0ed419b87d3873e10e219bc32d1a76003469582351f72205c67e88ff066e1f4c6b043b5859610ea003c0070c210cb60088d47001a34ac1148313065a35046b086611faa208c47f88d7102e0ed416c82db19e235346af841520290ed66b080111a8e0034695821d046a0e7c6a68415086e357c31f86990d7608e42758049076910de1778436846b0034695821d046a08dc01a8049008a010431f86431ab2341c6788d5f1ac6144435550158d4e02dc17882c88d631ac440c4ffb8c9e1b2a7e5c00d1a5632fc7e540bd817a175a07ac3211f760034695821d063e0adc0578cfc81e303c400c80f49f97191431f8d591abe016c7e586aa9fe7195439c47d38d3a1f4a7f8cd6119fa3f0e34e87ec9f73019410e8fb904be17fc30482371fd61fb27dcc21d1046209447f8901102e20cc11b86010fd93e96038858e947f15f42bf8fa48fdb02bc15b47d38cc21f4a2acc5e70ac100460088d4c8837182435d42f98c12098a0aec47309f61212008c15d07b60f6451f8381081600443f6841b1a763f0c7dc8d5f0ab233c417c843e8ab30034695821d1aae34d47fc88331202238441a88f11036010411c82770ab235727e1c15d147e0e04159c2cb087d057651f800d1a563f0c6af815d05aa3fea0aecfc31abe0034695815d1fb2358c3218a3f0816004410e8ff319e201046a683ad083634ec34d80ad05720acc41a83a711e2341c40d823904e2))) (q (q (ReplayFast.packedGroup 6 0x32fc1668d3b1a9a08a4353842105b233c480a84230a26191c365400780a603ca002c0f5001235040088d47001a34ac10e8231023200140058d35037635741408639046a205c47f88311092230c003837d0026003c0aa8fbd1a0e34ec19483271ac233f432e811d0c2233c434c80b700a6357c6a682ef01d5001e00280091a82003469581bb1aba0a0411a881b11e2236440c89011082205c47f88df109220c40058d3501ea001c6ab80111a8e0874306860b056a34ec1948d610da60d3c2258fe11a0e00140058d350462046407a80091a820034695821d056a34ec1938cfd023a33c402980b701d603b417884eb1abe18fc35d41bb83763532176c2c10c5d097646087fa8377001407a80111a8e0034695821d0376358c321870704ba0ef4683804502aa105a12ec1bb1ac600140058d350cd2089c07a80091a82001c6ab8011197e09743b2846f183e2f6c4cf87830d0e357c7cd86bf0e2a18ba12ec0111a8e06ec6b18707001a34ac3218005001634d414b80f508020a5c33480111a8e0034695821d197e0f441f283e706f20cdc4278d5911ca01241a641bb800a002c69a82970cd203d40048d410022351c0068d2b043a32fc1df876708020f441f283e7066e35643228049047a0dcc40b800f02aa23fc683883104ba3ef437f83291a7500160088d47001a34ac1cf83a31ac606ec69a800507a20bb414b876708010bb60068d2b1a9a08c408c80f5001235040038d57043a3574140863903ca210c41f88f111fe206c4188239006a000c0208fbd19e234ec1768293816e03aa002c1bb1a6a00446a3800d1a560e8c6b183a11a0e0e7c0048d41000e355c10e8005093209746ae82810c7208e440c89011082079212ec64f093203d40048d41000e355c0068d2b0cd20a5c3b38695065a1d0437884ad1ab2152c2378d6108e619143c7848308ae21ec4338864800b06ec69a80111a8e003469583a31ac6001414b876705263462002c00d1a56357c31f80111a8e0e8c6b183a11a0e03d40048d41043a3574140825d11e2206c42688d1047200d4002804906fe356430584750caa156c7e9867c84bb00246a08d5d001a34ac14080071aae210c0f2c46f069d06ee0088d47001a34ac1d18d6301ea00246a080071aae08741e98273083a357431c865f037609744788823104a236447f8901102e212c11c8005009212641bf8d591abe18347fe81e4883b001c6ab80091a8211bc0088d47001a34ac1d18d630ece09cc1e983a11a0e0e7c1968d590c8a06ec4788843069d08c60048d41000e355c237823086ef0af421f400b801235040068d2b04e600446a380071aae0f4c07a821d046a205c47f88231092096c00583768833162c26a4417847a0df4803881686e719a40088d47001a34ac10e8cbf07a20f941f38377066e213c6ac88e50c8a0d3640e823c852700446a3800d1a560e7c1d08409038a341a118c0f5001235040038d570022351c0068d2b043a0a4c67e82311a6a0cd41938d611a761a7415a8833120221041a9423187a609cc1a6884311e208c40dd4293801235040038d570022351c0068d2b043a0a4c69a83d304e601941a68ff504b50cb632a87ac852703d40048d41000e355c0088d47001a34ac196839f0742341c149883f108a23fc472883110c6244c5ec8d3b065235843c7845707a234640e284030eba1ea2196c0f5001235040038d570022351c0068d2b065a35841948d3b015e3ef4419890110820a4a196c21d0f1e0d4c421883f11e223fc40d884d11be0bec11e800506fa183430586d285f717fc30086d2852700241a98d4081eb001c6ab80111a8e103469d80f5064e0024149814b1a8200346958cf105b233f408e82fb04e20a046ae8669065a357c31f80411a9a102c10e837306a6210c478881b0fa608f21b9c0071aae00242378d40866f192c7cf8694865b355c0088d47081a34ec1148d4d08161a9c17784210592008413783e5042628942228a4085f700246a080071aae00446a3840d1a7603d41938cfd052633c408e800d1a56010416c814b1a9a087417d82390c7e18e46af8d5d05de0a5c51842fb801235040038d570022351c2068d3b01ea0c9c67e829319e204740068d2b05f30b64172c819120221041a84293800e355c0088d47081a34ec6a6840b05da10ea07ac0071aae00446a3840d1a7608a46a6840b001235040068d2b043a34d41e9827301ea33f41978d610cc2097441188ff11ae205c1498cf1202a055c6af86970c7e0b6c1964293801a34ac13980111a8e087416c8041046a08e41cf83a1074618c432286391a0e0cdc6b140f5801235040068d2b1a6a09cc0088d47000e355c1e98d4d081a34ec205821d01ee01941a0825b0d5a208c41288ff1202205c3d780f5046a0dcc0ab8cf1008202ac11c86050029055e11480b705da0b2207ac229001a34ac16c8fe7016e33c2004c0071aae00446a3800d1a56087407a8d630746190c38380090816103469d8d4d062a0c4418b8cfd1a6a358403283d30cc2098c411882511fe240440b884b06f600140aa823d1a0e0ef420e40098022351c07a8d630e0e00346958643074608741498d3b001234d418e831b02ae358467e80af057620d4478881b109a231c1be8005002608f430882d50cba0b92004c2931a7600446a380f51ac61c1c0068d2b0746001c6ab821d07a6) (ReplayFast.packedGroup 6 0x1d2c4cf503d90be203281cc74b0fad2656265858e9017064c1e940b98322075468381b117b61fcc1f7890f17ca202c05c48c78aee26542a8c5ad17fa1a347bd88e12026170c81c8aa717f216b42f28551031e06440c98b5f17ca085c3a783ef148203c42c7843f019e12845fd88a38a7236ba2a8c16d0b2e16b42a083d3118e1c5c3fa876d120e162445184d308f6154281cc8e10b8e16b47bd8bf9202617941fa821504322f945af8a4103aa033c05c8d419016243c5d240b98be23f4c05c8c0108823502809c5ad0bf926562bb85a9132920a62f28828932b2ff45fb860f132a2a9c0b685e5202611f47bd8bf8a027020c2c985410aa23e0645189070fea06b26dec72506f1223e48588c1111d26565fb857717fa164c2a085fd042a08645af8a4103aa3dec5fc847d019e3e4c0ba8994884712747c684c1084622224cfc77b202526561fd8bda909310dc25f45778c1e2ffc4248aa7132a15dc2cf8bfc8aef15dc2d38bf68aef020c33b8576932b2124553903917fe26540088bf103b2267c47085e713362ff24cfc60f17fe21245538bf7010619dc2bb87ad17f915de2ce816d1326244c4518577120e1fd40d949959092101a489c59d0e3a264c4898760932716742f2899e909316ac81c8bff1326265430785f50b8e179c2f48bf9109210ec2fe8219148203c40678daf1b7a14e47c08bfa90932ffc30790390bea179c5fe871d0b2a17a45fc85c50bfa085410c8b5f148203c40ea80cf06f22f6c6de884917f614e46df83b3077e11845124dbd97f22ff44ca8bf70cee11f429e8dbd1b76192c24843798bca0de281dc58b09b140e65ff87a1180140de41181aca06b08542ad4231842a08c2819c5f1032207e2818c5df02da20a242dc22510b5220647c8880a05f15040b688291f1e15427f8cff108e120264378808a05b020c815c5df02da06b440d8828a0531ba480d502784f20f5a6b0c46b1ac1409640187f70359408e34686f8a043085c2fd4fef81023fba7c0c6e509421e5c3cd8f810a5a139c18f88e30d121c0280fc677010211f4262400f88d2003a80ec89110f9406e08a8f80a03315042a85017819e07ba413c59b104d404e2308798a0031c841e94ffd8bbe3fe60b683d29fe30cb44354fef9f3e04cc44088f90fcd2ea62f18ba886f305d41bc4fe982ea07b23ddc015117e1eea7f3c6470c5d3f860c881b09fbf030c0a54fd580fa06d27e9c5f108aa02e2424c4a110911f9619687e49abf178c6af48a9918222a23f5c86f0fd53f2e3fb87e69123243c44841b7809603aa0d6c1b70ada06b27e3c2150bf13ef63b6883f069d21b63fb886c9f7715042ca81750e42177c2a944878a86121a7dcc0cf0a7204c27cfc6770b32020424e853b09853586373879a9abf033c0f94d578e9a19fc3b64d478b1e1db434684aa9a831d2c3cc4d3b9a7e3b9c13a8eca9a6b165c4634d2b82da07b22b0c5430ac1341e2f2816b10c6206c0d8499f8a8205b44cf4cfd830605f40194cbf834a2f660f082129753033c0f54ba789c2175a5d2c7ff03dd28c62ef816d03220f4a512c5c70b9210aa4cfc71d0aa5266e2f2859d0e3a1c3a32dc5c90cb5244e7ca88f490bf241c42f490d8a8211f42a74859921e21622fcc5ab0bf11bae37588e2920b1274456c90f115a15e2471c7510eaa18ba470c5a70be9225e474889691bb05b438e83d291a301fc0da48c782da06c2307c60f174e1e9c5d248c386de3dda452c4631edd15860c085608c033e6c30048658a8e175a300c459085610b41c7860090c705ac0f6485b8c9a09422acc5430ab120564378814909f23e442d47f791f21fda426c72507a5212e3a687490c5d2126372852c908b1de43bb862e907f151c3bb87148abb150c2b04487890e1572419c5430ab920c60ac8394905307640f648278362208e0f6881b865a1fd211ac1d5032208d40fc4801922206c23fdc1910931029e0d184a50b1d02960528017014d1f5e373846b0f390d3e343834e8fa71d2c3dcc6e70f2d1eb62f385f48c1f183c5d485a90e961eb43cb87af8b8e17d23d6c60f0dce2ea23d4c72b0e6218ba387c16d06f315041bc46df8702109a355c36f1e6119c636c866f8dbe18ba32dc1a50419183e3d18ba48c1b230440381ec8c13077c081820a87a7165c2a083d28c0b243c4864603823607aa300c2c70c5d156e22d81a51edd147613683e88a131a34380401188ba004226dc1db0ee617c40ca836f089e103c42f8907101a07e2266c4a109b1131e4838904893317c422281db03f1115e067807f19d110de4518423920e21fa20ec8f91149105e1df843e87a7154c0d8837f9146241c3fa43798aa60dce45288f9100607b21a7c74b0cfe18bc3bc834d8db21e5a196c90710010bf6405890f10d108e60ea8f71046b07b4405890f0ffd08c60cc8f6e8377012411c40f5810a208c47f87c6802719c4337858e80231dec007c7570f31002e7ec870d006218ba004c2270ce20bf2002c0111a8e0034695821d197e00246a080f5000a0b2c16682db05b234ec6af8cf11a9a08a43539015016e10842118513000e341c02283a102aa002c007823b102e23fc424837d0e0e3fec6b1400f997e00246a0800d1a56001416d8d5f059a34ec6a682cb04521a9c21082d919e2405421185130c621b2a005c0091a820034695800505b6357c1408d5d0596)) (q (ReplayFast.packedGroup 6 0x2462a880911f6a2ff2048cb09154e0244520855102da429c5fb807f21522ffc4c990651156064c0c8880917ca2d7c414855aa153154483a50a78aa242962d385fca1470cb40f550a188d2083284fc47b09fd4276229903297e3015c24a455b8ab62fc284dc7f711d141868308552a13317740b887250aa5425e23d81610abd22de45b84c0a12b140c849c88d100942460b681aca11f01a404f508d88c6407a845c09f0046061280fc77b0f31300644b881097f303dc097480b8a2a015c24b47ad80a603aa05ac0b501dd15460488a41154e2c2410d901f17f203c4067906317fa05b4405855117fe1e843d68c0090172ff45fc809114822a9c5fb807f0a7a11f46788d7b1b76013424947ad8bca169c47087ad0b8e2ff4007816d0e3a202c5f250858c5e41e627386db0a59407e584809114822a9c2f4908917fe1e842fa88e11802167c5fb8bfd00fe05b44c990651156064c4048be51052407a7efc04d013d2fee014818491ef187c39b44c5898a10de21b854e8343068483c48e9901e225447448b78aea06d2304c193036915de24e852686bf22dc46740b980a2124a048d08d17f20d7c2bb80b9154e3ed45fe836b11ee2fdc29b8bfb20ea2ffc584899311423ebc842814f029a01ec048906501e6063c0c8860891ef0dac04c869102a2053c26b8057016603ca05cc57706d6085c5af8b0903aa2a9c0c8908b0bce2ff405c8fdf17fd02e65848aa7042e2d7c84585e717fa05b42cb85c70171069e0d388f6a11b17a42fd85e9042e2d7c584908ba1122ffc2bb836b03aa2a9c0c885f50b3e2ff47efc99320ca3e44450807b1f5e3f7c0fb50898b5217d2843c57d0be93e462f2816d1f22264a842c0f702162d7c841c19103aa07da840c47d203241fe27e907d911a229a424c5db08fa212480c507b833e00ca83cc38302bd41de32a84948e8311f471746b189c214b21afc6b106be3ed483a8e0317fe2ff438e8eb1078a1cee3a086170e7541d62d485fc8d630d7c7da8bfd154e05b458443579ed21ac41ab507389be149a838c5bd0a4d41be31c8f68a0db067c0af506b8882084a349c5e302da1a4a834c7bb0c21419e34884d6a0cb16740b6899320c30dfc0d7435f96122a9c1af8bff20c22ff4831c5e70b3e17d27efc0f71fbd41862f2816d0e3a0f4c0c8821716bd417e02e865904ad417634182aca0b7137c292504f906615740c1849486bf24041af4fa380b612521afd04f16122a9c5fe816d0bbe165c2bb8ff717f20d7c04c8bf708fa406445388ab11061f0c7d184c0a09f2ff403d8ff706be2fe2349c47d203222ac3e18d3486bf2c24553816d0bbe165c2bb8693203222844558faf1012085c5af81d5032207dc0f580f701860d7c0a5501f80222fc2349c47b08fa1a4c5fb4ff78b523dea7f7c1931a693e9e3fb8d348d271a4c26b4f938d6a1bea696c64b0921290e34689998942134a487c04d00a2157a483c06f0b1d15de58488c70aee24062d187ac91ff193c32888f98eda162426948f7834200ca478c4fd0a4a224444347d188e61f42474c5ed209d10a6239842891cf14ec7f742358be208d2387c5df0e1d23962a08f9291bf164c80f48638bca218a005c22b001510f632e843c91ab0b5c52141bb8c8a06ea3f6c21f0fd9057631e815c919309e469648c584fa3e9a460c21d133121be10a8ae683f717c40fd425b843e096a1bdc22306f50df6111837c84bf087c12f4263843e098a15bc221056d0ae611082b8856b088415a42bb84420aea240c4730901120e2398482890b11cc24245558a82155211bc21d046d08f610e823c8a4f17b429345538a82154a2a7c5410a9d155e2a0855683ff17c40ff41f78be207da0fec5f103f91e462f787908a5717b429545258bda1492294c5ed0a5108ee10e823a90af21bc42b48b3918222ca403c8c1100d1ece47887b28f9723c43e548b7920222da45fc9011fed21ce48088729033240440c406791d2019a446c8e911191fa647487e8905f23a441747c591f21f1245ec8f911ed214e47c8852915f241c4574889920e222241ec907107922c648788b090bb243c42e486790ce239a45dc86711a9227e433889e90f7219c43d47df917e1f7a3e6c8bf0f991fbe47287ee8f5723fc3d548b991fe237a3edc8ff0fb518464648610916f231430845c1917a170245ac8b90b8122ce45d85c0916322d42e048af916e17022bcc8b30af11f1645885788f7f22bc2bc40678f8a019a00ac7bf00291ede3db80148f671ecc00a4261843e09822d0c19503f317c40fc44878b4217ac2435059833208322d9c5f10b6520c61158830a01b011c8064fc384423f0a7e4c22b1f91095e112825684ab089412a449188ea124224bc475092d1c562a38714884308a4210415f8a92057a128c22504a1094e1128252849f0894127426f844e09ba2b2c5430ac9157e2a1855e8ac7150c2b1449388ea124a24ac475092912ae23b84aa859308a4164439b84560e6a1cec22b07390e661158398872b08ac1ca439784560e5a7b5c22b1ed532fe22d8cbe907f1d4441f50158452405205fc229017d415e2d38f7aa03f14f480f5055834a1194109505388fa1302828c6b50df1413e0fb85bd0a4d4136270851aa097012c04e504988d2196a800c1712001411e3328694a08b179c47050438942163a304c60916bd410613e8ebea07f) (q (ReplayFast.packedGroup 6 0x478637186dd0c5d477e5e1871d178147761158229085d17fe03285fe918b087c46250e38286438a8edc01d01e545de02a9176a3b319348ebc05504a54756383837ca3a7076c81951d18c9a0a948dec04f04a50a6614c91bca39f02143e6881ea39b102c23651cb8cd209ba8e4c06d00d20cf286ac2bf21a9471e0ec899aa38b2e4423e8b8aa34f469c5ca51c388a631028e0cfc3106a3f0446048d58c7a23528dfc70702aa0dea8dec669237701b413751b9808208f28dbc3af085546d634c86baa367148c7ba51b180c202128cfc8130f21107e20f919ea35f0ca41f45115889a112c2238b7481ab445406a51ad88a62f128d5c45508a22df28d4c7a31601466e031919aa34f113c63a51a58d3a0ada8d1c65d0cf9468608c80eca33f01948cd519d889e110c5ca4bb9889a2ee28cdc66104bd46661d7842e8f971f2c421519784be465633e9193917620b27fac5ad0b62028a4f7c03b1ed11ef61a887bd01b117fe1a88ff504bd106e2ff841a8b431dcc22785e503aa1684406832d10be131c0f7841105ae1e124f6c9ef13da00ca8c8c70d07314556025813722a91b8637084a70a59463e2f584e10d86123428a518d899e192c0288496825f14e4097518b8aa63e3c5d451898b16132c0e950bf8b2642fa8c3c6470c9e1db28c2cd9f1d920b7c78f518380a2192c26784949d7b0ba402a80f29a5f0e741e74d25805603aa691cd25050209ec1428d229a4b349414182771a5d349675e8d249d0b38ec72782771d0946060e38188a2ff3b541698daea2db45fc8b68d9b05aa36528b6c2d722d945fe6d98ed905a63c3a8bec0170046061a8bdcf431e0e0b5c6d55179838602728bbc65304a53b2e13b827b1d9545d60228049008235e28b9c0cf026945c632b8250a2df3b546d782d91e3545b616f8ec6a2d70154127516997be0dbc5f951678fea0cb40f451659156215c1d5516385aa381275ec27d1d79215614e824e8c1b0ea43068854a2c300a40c545b78ca609420f9c053031507c62f180d303e107a60f485b703e5457e332875aa2bb134c15584d4a2b736dc3af8db0a2b31a44266515780ae455605980eca2a702dc076515180b215928a7c05900ba157a8a6c6830dc61c022dcc811112e203c2f880fd093a1f142dc8526a147428c40651478b3e179c02d870d1ed6451a8a5c70d0c9e1ce28a4c3970e261c443cc51478e7219542af405b8aba20cc0ac805b030945162e385c90859450e373879d0f3615fc3aa85c70abe157432a884489d313a401951418a6614c42c585d3042544fe02980570abd3e5e32382ac834744d4108820f03463e5a89ec8e30f391bae3cc86eb0f3544ee30b8396a273174428a513783c2083a3eec8730fb9419e04c9066a26b07740cf820ca0db077483643d382d60f4a899c67d010a44c63e688d2a25f012c076511782e2445a896c2bd084d44ae0f1839887a7177c1e9510983264422894c171152141ee0d1907a98371c9460d480182da165c0ea8800a24f11f406790bca24b17b448251238dce1bea890c8810ebe12fa88fc5e90bf5244e3a28912a23b169c26c4579910615e27fcc5df03263fe288dc1d5206544662ce807f0c1121360b8884ca1d343a40ff50bf8bb611f485f51178bba0f4a400c19510021682454c55311520ea288acfc10fa9444e4548f6c91e723cc88a91131e09445616682d91b35444e1698d9e91e73b244798ec6a2230b3416d8f0e91fb0b5478f48f3859e36522b4c0590967195c12b44af8a8212bc45088ab1f2a22b43e188f5036612cc3b045558322200481944af8a8215a42aa88f303661fcc3e188ad11fa12ba479c4b1097622b44798760a21f176c2a946678cce19942c7510d8bb6140c83e85528363064c0d8510b88fa4062884c19116f121362ee884ca20f11f485e5105857a10b2454c8a910a9440e0ec85e503dd44066b38cf7024e372a86fd0df09a543fe373879ca1f3064487c88c6a1fb208c0d750fb900e21820c6c07d035906260c6801b031143e67d3880ea1ef16b434684d2909b064c42650f5871e0e0439f4603832207542cb816d0bbe41842a988a111563ebc404860303ed43ce45887fea103164c84049119fde24447e950f180aa03aa877c0bb006543b608a8534a1d71ba438050e9980214aa873c6910e0543963748530a1c701b482550e18ce21e5a86fc05117b9437623c85d6a1b71b9c7be44af895e1d82099c0810265436623e8f48a1af198c42250d584d600ca869c05504ad434630888790901154607e85510a51433e163842c825f03f4097509d81fa07da463c1db2139024604885ab0bfa418c46350cd8ca21252865c7450ec1432623e817511c9431e2d58f7aa1731e5c3cc86cd088242e42954fd383aa3f4a862c0f7041507e60ea81f8a18712ac2c750c181fa15da85fc54f20fa141285ec5db1f1a41f42a750bb8ee622c285cc899102a07ea5ffc72502ea38aa5fec7ff1f5e2244520ca4103ed2f6e7d781fa96bf187c39c4b098caa1242463c0911612231c5fe821516be07541fe83f717fe2f6c2ca8dbca16f02cc075479f8ef61e7a85ac4a10a5942ce26f88b0a1631d2438a50af80ae124a856c49d20b542ae24b86510a3542a6109810f821e044401950a78e961e5a5fbc38f0e292f9632c8bdc954f0dac3814a418aea149a2adc44f03b616822a8c5bd03ed) (ReplayFast.packedGroup 6 0x11843cf4bc985ba365251cca3900fe2f22838c05904ad379e327873e891b12cc246825686b70af41ad830a9adb35b40938de6979728ec03f8bca8e4715242a383988e331a3426b46118e321c8c308457591223ebc07e81fd03f615d483852e98c961bf2973c14109ad4b8e34492e2a473015491c52e58b020fa2971c6810c5d4b8635c8502a1bb151486e52df8d8e146a43bc7ef10ed4b761a4834b0c1d4b6e3668700a31f150c27086e1231d4b6607b90e4a5af13843708f790d861af443252d589c24392969c873119d154607e852b8aa215d4295527d89c242d28c7d18f24f9122627086e1094241e443286c309123de2432c62f1f362192968c4df148303f452052cf8d02135a966c4a70b1d204e40981fea59720fc338451d88b21472964c16d0aa54b1e638844f18a14b1600e802f030913c6278896aa58719445ee52c185aa399211bc63f046d4afe32c8496977311145dc52bd80b2093a0f1c17b03c54aee224844d16454ae60ca844903f94a7e1ad929ea56f08ac11383e8a44b1134912529787024a5a95ac27923354ace7d78498a56308ac1148426a55f04343748532a55b1b1c1b4830e8983127429b84c0a5570cfc954c07304dd0b161628342a54f19443278832a54b014c0c352a3847e0d9418752a1847e0af42198306a4ab16242bf869124a9427e26f909e9f4b01d47d2503da07a104294fc2bd06094a76067847d11c94a1e0ea88e4870f12a47c141e383c60e1a855d0ab0a2d3f462f180d303dd3ec67d881fa916703647e886ba8acb10cc943448d891a1592430c8b310c14a6e07b81faa53303340f7529788b24a56219912ca4a711f492990ac8dcb28fc37285c50b8e14b42c48796a15b14dc856529389be424c27f52078bd2481c35852638dce498a5edcbdb10d14a460c891169fe7157c7f9855c97fb03f426f8bfd03dd4a3e0ea81910b3a341a946c5950e424a0a945c0cf212a405a944c47b09ad4a1e15e9144a50707541bc4c13888a112460951c388aa470a929d25325054a1623e9282a4f7137c93d52838b2a176c2a7409b81364562600c0fd09be300291cc2e9247111763ab845d0f3d4a06328849084cb09941564c0183fa300493d527f8a723e3293ecf9b0bad15ce07e84df0bc217c40ed84450ee607ec0fb880d0ae622ba93dc5390a4d430629e84df218149e61ee858ea1b7118486d45598b3e156293bc5a70942135293ac23f080d49ce125830680f311dc03c52718a7a04d2098c7e3026149be0b091e6a4db167c89f9076a1bf12842d390df244549ae328864709a549a6366852ca4cf1d5c23390fea4cb0d8437486fc9f633ec40984a3f8dca28fc2fa521984ca0d8490c41f78be207da931c7570f2d07de26f80fd0a7248840fb856f24c322bc406525f8ee21dcc63a525d8dce0cf292dc4df12d5496643c8482a4af0abc182525581321362929c897114d494604181b4a49f015491b4b5f8c262d7a761c01304dd2a7e310862b0eb6484a313c62b0c4e11e47614a0d953e02045064be580ba2f92926c3c12497016412a415982b20e6a83bc59f0ab241dc8f345b58d4e0b22282c22504520c12280c5010b6a1412924c23f06090ec60ac83b10731491e3298254a48b03f4293524380d20272920c65705ea475a91fc65500ae2f7291ec7570f3925de2f88976a477171485a5239816e03ba91bc65704a948d613a83aaa467193c39b52318dd20434298522f857a0cea916c65921a548ae124830ea1ab0d0486a833e97f301ec5fc52298d7203442815227921e074a912c449088a312288ad11524062e22911c5a70999488626f80fd03ee3004293521f8e2e0f3a90ec39b07d1302e5b18c0b01fa291a90dc6830d16211290cc6e708ce0d0290bc71f0e3a30aa90acf431e1e103479b521388ee15142c7516581c203940194387870e065a887d165221d484630a861d0d29065e0cb815e9ae735cc67382791ae9483e78c8f230a9a385a901c44524054836034804b014125ae2a085db115d253e4b4896b006525364a7894d0065482e2cc85e108fa1c7421bc437097d42ee37490b492ef076c85d497592ea25dc019408d833602340e9513788be44da7b7c45f1edd083e108820f0b0217242fb4447888e110c5915209834a119410852078afa17da902c5f70afa160429785d30415442e2ed910aa407110c2238b7aa22f1c9488b50178bc6405a424c593109123fe32388fea197167486551ab889646aa8bcc04d22f146262be918891fb0b3447e46098b3a1822871c29121c53af605b8ebc90ab013c42a50a1834a428284cc597213106ee10e81ba82bb010c0ae51e78b3e479a2b4c3cd0ad123762f288dc89d314cc29884a909d123c626f88f0a403151423b85b10e96163a8ffc59f0bce20ca8fec4750c5618642d2855f1066060439c4ec38f02175a6a1c5930b32280269bc29d04a5348e6918d4311923b0c13f8d36a2ff45fc78551fb845a45b26bcc0cf1af147c63ab91f09dd311d423b80970b5e1352766c53721b1350e6918d431d9a09d477450f788ea11dc87b51f9853e47628fbc1d90e1d47d62d1855ea3e716c42a284770e9e47c60ce858ea3df05d42ef8238a3db273c23e89daa3d727dc4f5847d140947a636686750df5479e2f3855ea3cb10cc15e824b06091c3e2cb870ea3c72f145ac84551765403e02b8651201d))))) (q (q (q (ReplayFast.packedGroup 6 0x1d84522415785be0b546bf81791c9504fe3b28665016a395437b8e5b0cea046409f81431afe1bd41b482b923a20b7c71a4093863e0c8404940c785520a5c72640b5899e4612054c41f0475024e17c82ab0eca0b8c1f180b5080e071c0e58401073e0eec1df83ad02ae12b4267809308420cf437b821d067a1bdc0ae80a91c8a1e0c72440a9808e11cc19e835d1d76191406380a91d6e3a1c7368e5b1d6a3754383815500ca198434e80af20d102a620a8645008e0b5434d87bd102e207c7eb8879056e120405484eb01dd05766f9804902b9108618984210dfd05766e08df5067a37dc37b815d1c09055e17c80b507c61d941558401075a0efc1dd839f080e072c0e382e30cca484434a918510f6185c31886470eb61184063804b02ae0cf41ae80ea8f7b0b5446044158f0639c210ece411d4e37447008e551cd201140aec2d50439031e0ae80c71b2505766b8815d0626031c75b8e711bae392472f82df04390576697815d023a37543c18dd685f30aac3b282e307c602d420381c7039610041cf83bb077e0eb43328119012e0d8c9088695230a0cf43188647082a055c0aecd711a5e031c70e8e491b260be416c827302ba396a17cc7bd05f208ea70ecd891c8237447548e5505b2198413985fe818f35c43c18e451d0e3a9c7028e5b1baa363c0aa8065018d34be74087831cfd34963d38a2090f7008400c80a088431054114858d0c8e0bbc35382c9084200b410588e308d902d61f187650cca0aac05a86470d2a101c0e590a48fdb0bac8e847b79c7a39d41398e508f271e4c7058edd074a3b3a3c9c7931c3a0e8c7154793874e0e8479d4709823e360a2c2c0210032027205ac3e30eca0aac20380b507c60b8c3b286650556071c2c292110d2a185c32686490eb6118420083cf073a008c014801b01420d8c18782c90679161626781cb038e02d41f182e30eca0aac200839f0dfe0c4c1ae91d11ae238f48fd8e651b9e394474a821d8c7e08f440b8fd70d361fb205ac6ff07c61d94155821d080e10040e3835d0286012c33291d1090a1d6c2308793016a16140508695004619246974585890a3494971802d01d502d62c286b30b8a138c05a44858e121c441e742e387ce0a6210ec14302f3012c17140cb83a2134405240c7874e153410e864108e6492c11e80c7002a1edc43d87ef201a034c0bc40c7818e032c2428178a49715342398817103a207c3d587ef10f205e4064900c82ef05540bb52378e0e0dea41cc643074e011411d47df815e3f0c08087df1071455e8ab915509a9489e2ea8212a3eb11ac3778115228146163258694a30308642fc48d18b3623422a8c6e90dfd07760ee820a826303f42a881309f033e04885517582e23e0484c487791223ebc0ea92d0890b21dc2424f6b87b20e521dcc3b91ed53eee23181e1203e3df42c6832f04253c0e923830b049d269e90089a69e03013c77fc64d04a905fe2d2817f244d3bde386839683ff076c0ca844f03fd3b161e6924a9bc318dc462848110e620926eccfbb02ea370e455880903d12f268c28bc891b7020429e800c9167085c85245618b4a1582357c6af05911f662ee92f08e731cfc8fa8738857318f445982ab02ba013c3268efd04aa0eec1e08ef71df10576155863d09f6010c15c86990d76236446d8fc11f9a3f3c0ae80d901be152c0558dd9047a0e7c0ba91811b850ae631e84fb008637843ea87d91f9a0e7c0ae84810e4a12b415c8f028fb31f543ec8fc10f8208f435d86991d893bde31e84fb00863bdc46c88db1f9a3f3c80680d90156370a77bc6bb0d323bda77ec3c3246d38361dd824e9bc33bfc6f0804309f6377e05580d891673c046ef8efd0d3202ac02184fb1165365e032825e8f7b38e43de8e449ae345d47068d71008e365a706c03f008638328c2d2f9230a0b646d952f985be0b6c6cf4bc99db22f248c247bd9b8e39046be80ab05ba13ec3de52f79c9237cc2a68e408027004c86152058e8e0f5a5afc16b0469150e2a185470e7d042e0859205042e17142e4852f0b16082a3e8c5bb03fd0b9e0cc821504210ae63b3864916be1a5215ac69d0569031600d80170732187c1374087873e017473c847300aa360c0278d1100b237e401a8223074a05547408e750cae031473080ad010e094416582ff1cfe1a6c3e88fd70f560ae40308063081a372c72683311ced021e02a8d83073e01646fc8e75074a3a0432b80c51cc202b402e8e79009e344401a827105460a2c97b8e7d1c9a1f1c43884bb0c6e018c04381710905031602c8df902aa088c02e8e7900aa360c0278d11006a0b9c128827105460a2c73e8e4d097618dc32f806304be11cc412882b10e622fc3e68481018a021297bc05d1cf211cc0278d1100b237e401a822302aa1eac14580631c991f4631e84fb0fa100de01b863309f64bd625d8480a5e705d46bb52f182da08d2912c7570dde119c3ce455191223ebc2a84133869604ca295c0fd1f5e22442ba84410f3a1b342955115a44a4452902c217240923fe2d688fe97ef1d4c5fb510b8b26442a906c137241902362d7808c9a8f355c6a344af8b3612ba8c5c5df23151f4602187d08b7314ec2dc44c58b261312349c5970d2543262c990c8a0c3165c83044238a6e108a214c03d08510ede1db92ef8e1a1cfa976c449089a319a975c5ad0d1a1db492a83fe8f3f) (ReplayFast.packedGroup 6 0x3ebc0fc4bfd8432104a565c5990e3a441a2b0c7330ac129fe7f881ee94fb0754067853917f929c643b87fe8e531ca4397867085fb11c417e87fa94d3042489b4a398c961db2506c6130cc61cfc3b649959f4e200a47ec58909a923ee2d684d891db195c76248eb8c6e4bd246cc1e10ef6118c21648d784be464c33d48d5847a1be2460cfb5038a1562447d20113c521d60b680831f0102f605f86a7017a0b2242ac44121fd20de2248445188d20be1158229086120762a3839a8fdf1c9465547df8e3e1c945cf47dd9b06046c68847d19d963b9a0cdc19b120d1ef67d4871d08291d6e90b8c9b0e4a30b23a1c22704520cf239ec5d90be91c8e3d380908db71b6c88888fd1e091b6e7648ed905a23b1a0efc1df04150a7e14f885a898b14f423e84c48daf1b6c85a46bb893a14ec07e90e88ccb07546de85870ada4acc3ff45878bbe3fa2274c2150825133e14b91ca896b073c0df858e85e70bcc42a442183b2440c20880c324ad105619b8a6887cb223c3c243e38ee63dda19bc7a30f4e29fc53e82a98dce0aa215cc5f1112a22643e288150fa10ad610a85ab209217da154d0a7050f171c844423d869e1ddc85341a38b0e15242e582130a2a146c02b810e82f316a43a5876c82bb1b0c31741578bce243c83b413f82e23e02077c47321a1031e3a5879c816b02d451c808300fa29c205aca0d159502363258496810f13d425c848080ef031c05a808705720a1c1548337027e0f8c03b808d0cd21d9c3b583e5074e3a2c1ed821c811b01dc1cf808d10ea38ea046c39f07c619a41d38409080206741ed8e8b0c92057434a4077863619a41138421082a0a648e5831906220c7400b80210046009c03b8401011a068c34a918506c60d7487f86310c9213a420381d30b4a055c0778e3f1a16390497b8e430f1e12e465240ef808a03bc16a8e65075a398a077c6990d6a08f4048881710423f5c3e086bb09d603bc0bc9203056a37243c78c0a82af391c7378d1f1d723aa475782d50972055a20ac31b07b638ec6e68311063a1052210c3e3063619a43b58311063a08741ed8e3b1b9a10567318e8905aa470209fc3371c9e04fc72883ad0812104e2d585fc82bb16bc8c4858e82af18fc022815702b90cde15482b9066e10521dac54d080a23b43934337866e0f8c1da43e5843a0f6c71d43e38a92151c2e685cf199e0f6c18c8723073a0c441d6842c876b1dac334821d07b61bdc7434337863619a437b8e451d0e33446ea804507b60f9414c91cb066e3474188831d0046017c7568ea71cda3ad47ec84b90246191405785231d6e04043ee840485530ae46f98dfb1bea0f6c15483e2850f031c05a808705720a1c6f98df5076a0f8e37b8e04876b0aa41f08dff0c7e330c33483e506220c746fb8e0705aa0ed441d87c107c61d9c3c18e0887c7330c19b8e031c0213d48da42a98636370414c91cb19fe0c4418e805f1bee381c16a8e030246148c3ef4287818e02d404382b907c60a1c20984210cd20aa2209c28708420c6c3348155044612d46698e491bae0f9419b80450c7e3aac2398eb109ea104c69080610972120443887ab015e0c44738441385320f841888412896b1e0c14343e58b020f9410e44218ece0c6418887830827104c7248ea31ce21ef47f583b488270e841d28e48850f104c143441f9d1a103473244138636055432486471d6e39146ea83a70e0e0c64188831d1d4239b475a869d015e103415d900506f90a1e33481550dee39141d082870636375466886690ece1dac75b821d07a20f8491b8ea108260c4418e88371cda3ad434e80af081a0aea1f1c08707c6105637b8e5a87c7021c06380b51ca20ae471a83a106da04fc3c18e5f0c920efc200840907a206ac0ce83e907c61ef41898e4a87c70e840228155102e207480387ef06f605dc382854b0e7904fe3b3813e818b031412a42b98c9a0f8c15c8e5087c70bcc1dd825085731bdc188864d06ba09447e291d907760ae217cc66904390ae67478e951cca23546c241799d42399c6c388d51d35021e05a80c71bf239340bc82b905f20f6c0438e7285f319a4326869504de02360468406810f1934043866905721a542568ccd07a20f9419b82f909a22652043c39f010e095217cce79008e055417c83c31d0248dc320854d24b2214217ccd111cf639e412a825100aa360c0a8812909ee293c171c6c70a310ae63348ccd0eba1d9c3b58e81043a0f441ed83ef1ce61adc1d281550e0e39e491b86410a9a23aa0bcce4d0cd233346fc80b5018e38e402281790ece1dac7408643074e08741e883db07de39cc0aa9237200e205c11e82cb087e39d210ec00904de01dc2c741799bf238e47268669016a031c10e826f02f2101a10ec669199a0f441f283db066e39cc73c821d1d020aa63248287a14a1a5210ec64502aa0e84022854d246e21448038879102e4034241823d095a1ae434a86471cfd05e604686950c92191c69740b5818e15fc2c68765016a0f9c17181d3080d055e40f854d24b102d63b2858d0afe031c72686f71cb602d40e9815682bb0e9c46041579ca210241df813f8f06397a05ace4d1bea1bd406386650eca393437b8e5b1cba1a640498e53016a3954023813f0c7a01ec3a1867506ba395c8e884f50f1e38d40ab91b50c1e235c46c828711723f3441786d70902403447d853b096a)) (q (ReplayFast.packedGroup 6 0x1dc11980351c7240246c14035846600dc01a9009000e00dc11980350c7a0b5c34d86b505960eec755824f05e6364c02c8ce91ade0f1c4388fb7117223146bf8319063a361c21e8d90806b001c16b8077059635f401a8e35008e055418c831d1c7e391c07784f51c8503be31e80ef0901055601e8d0b028603c2023c077000e0b5c6be80351c6a18f42758319063a38fc72380ef090200f40238d0b1be6071c87140ef8d3621c445c843c806b01dc01a8d0b04fa05da01ac0350cbe01dc00382d71afa08cc33a80370c7a1a6c165814300960f246e380f101d613ac2c280ef038e37ca077c065015e0964239822101de120438288711f6e1eac7d9826302a6055474283d1075a0e62147d0b71b8d00d603b800705ae35f411982cb006a00f40238d0b1be6050c07581c70b0908ce0038077046600f41478291054e342a148c29b051f0b4471c828985423442119c00705a201dc119865f053a0a6c03b82330cbe0a3a119c00705a201dc144823305220a7671c828b1c990a4614d8077051208cc147c28f1c690a2613883b50c7a001c16b807705963ecc14e88cf11a621cc3e6848109d60acc1488061010a0464202828901e235f2202c0f11afd0ace138800705a201dc71c8e4d1cb60a3408c91b11a210a7613882b285230a4468682891a150a46148829d1c690ed631e9194846709c40bb800705ae0b4403b82cb04660ed414e8d7d1b8e0f260258143216d0ed61658e391b06372c027863e84670b2c6858d1119d233dc02a8232856718f433e4037800e0b4403b8e3d1cea0a6c01b41778cbe12ec31e8093a32a231201bc6b500ee38f47338055000e0b4473a863d0596093c8ec9241073e3a4c74c80371bfa011c1d78e830e0e024c256875f0769024e3af8707008e153431e80930e4e12ec4778d130fe2050c0bb81ab0149024e023863d078e0ed443c860b11a619e201bc2cb00aa0aca003ce65012639a431e803700ee38dc35a82cb07763aac1e482a105360a8c6878e551cd6235c6c7800719950f2673883bb0c7a12b41278fe504a2005c00d8059009e360430986170c9a37dc68784fb1cd615341e388711f6e401c31d8e71079209f4725826f07a20f6c8df8e6287932eb42438bae800f233c6fb8055000d0f1e0238404812701dc71b805d059619641e48256806f01dc71b83c7053600da003c873000d00de1e380771c6e1ad416580371cd60a7c8ec8092806f01dc71b82cb006e120e02c82b38782093a01bc2b31a1e01dc71b82cb1f8a39a425d86b51bee120c7338d8109f600dc4388fb71c1a006c1dd917104a239c430b854d091a18ee1d28e6307320f441ed8e4b00c6197c13e8260891b30cc61885eb1c0d120e02a824f07930eec73243c780ee38dc35a82cb1caa363c02a8e651c1a0b2c03b8e370d6a39546c780551cca0f24738863b0566343c246900b078e193432c8e6b1cd23984003c03d0976120c475854b09d6062c0148006891b0b2c03b8e370d6a39546c780551cca0acc6878df711ae39a47ee92bf0a1e0eec24648d7859601dc71b86b51caa363c02a8e65079239c431d88d71cc321e44698cca9b9319348694ccb84e20a2c1518e4b1cd6197c25d867c91af00e416580771c6e1ad472a8d8f00aa39941e48e710c76101425d82a31cd50ace03b8e371cca0a84159463f826e42da159c2cb009e3832049c3bb1ccd01de35a8ccb05b618fc16a82df1cc236041598d0f0096050c153834300ee0284052920d00be01bc03681c703a2163c7258ea9008a024c75382770cbe097c46b88250eba206411d839f074210041ef8e6281271bd40494077809639840a182cb00ee03aa1a1c06b0382027203bc4ad1cc20a9c0a18ccb016616146e481c1038e074403b8eaf1d4d01de37a84cb00ee163c12c809381260d0a757c6751d5e392c13b865f00ca465a757c31d0df13ab604f8ea3804203aa668c04b107321ec07542b385961ad475182db05aa3ab47578ea9082e33441d38839102e401c15983ad1cc63ac4205843a85671ad41598ea29d6305548ea4eaf85961ad47578ea29d5b3ab4757c3bd087d3ab6141827500ee39aa119c0b304653aae16591710cae434c755829b1ca93aae14d8d8e9ccf399c6c24cd19ce20b5475b4ccb99960b546684ea9a2c637da753ce6b05aa3aca751d2c11d293a8632f88d69a6f013c69b4e8b80a24332744c6350ebe19e2743c5890ed929be27b812914dd3a063b6874f0e920e6273fce6505a638f2739c6250e7d39be2a68b47968e034420a4e5f9cbe03340688b489cdb0a6c7e24e679d2a0b5c7324e5f94ee034c5104e5d859e399272dce571cc2360c1698e391cea0b2c1dd843e9caf0b2c07843c9879212ca72ace5505ba0b5c7304e559cda0b3c73f4d8f9b06363c1688d809bff085c6ff4e4f821e3e62722c1810ab121b643684709c3b0d641824e098b4e3e1485a4dd59baa442a703c05d22a1381685085d5001d37fe08492089003112440042358bbe05b422282349bf7137c9144df98e963ef26fac45f0461375e0b690189bab228444890ac9ba31d2c80f4dcd83221a4a6e0c5e70b3e1ccc8ff8a39209d341e0c881d51a0d34be2ef92c89a4340940f44cff82da165c8c5412f819e21dc3f1812e99a7117c5ec4ccf804203b20f5c5df02da07aa666c5e3019e49fa661c74b2119302e03f902a83f3) (ReplayFast.packedGroup 6 0x17b42a082350bba17047fb84df12c5121e23a801f0062479c24391fe927b07544118fe08b471d3c53845638b461ccc2b1449992ce274c4d1893d0f461e9c4fe89fb132e1d2c2d48a71031e26d43ff8faf13f2270c24c87d7130927e6008908d087926d62f2882903da270c0ea908d1309268e4d189fd0f46274a4d1c9d31346066490087a713f5268e23b85450b5647c44da896713a611d44c289a313f2479c0b085e50471268e4e984770a8a16ac8f889b512ce26148f789a316160fec4fd4b0b8f4e274a583c5a50abd2c160f090dc9607479c1e291fe954b179c8fe4a718b52484a152c2a51e01291e3a781a5242528fe2c98dbc932f11d40b0816d23ce27e24cac0fd0fc63ee2477c0d3019a29e23d8c6c50f611a66433883a82ab1a640aa48eb8b521db21dbc657076d235e1508efc91a7137c45887ff202d1eae2f684df11621eaa465c3070de2348a45cc11d19d121e677e876c90e7127423e84df0982407429344ff911a13fa2bcc49d0af2130242cc1d90b3611f4067816d11c9215e10f8661119520e689d82549063349c13c8ebe904b1a3c38145b98b72156a400c11525a91fc639985588fc303dc65f412f8a7204ba3d5c8870a051c9e0cc8f6e8e4733c405c8dba8db316e43e285bb21391b560ea8a7117511aee234923c8d67033c69046ab915a2284942469b81fa14ec24e819121362342259d14f096519e62ef8d2a8c7f178c06781d51a8216ca31dc0250056045c3a14013932e004a21bc59308fa14dc24e84368c6700c400f818520ed183e45088ab10b2215c91a920487731c341dc460b8b8e1aca2f5c81b035d13d6026908a89b702cc7b344c9a2422252262c9952061123636c86b2890f1ccc0c2443d804e00c40d4921282771c9409d44358b26154a080c74b018e435c3cc403782020aa401b4417842e41d20cdc1cb0382066c80990c2881b11f4211440584fe38d21f3c2811d810f260ed8554806f02443d1803681df086483a40778326234201bcb0d006e418c6074037806e040403b83c916c607542d48f7b18123014307859310ea36f407743c98b523dec6048c050c1e2c348318c0f10ea13a455540778122415c01b860f00ee22cc3d18c09161a291c06790a511c208542f38aab181e05b403e8d2080ef1e8c0808b6307922fbc1f783f51556064447085e700ed0f2608088e10bce2c3460791ef100203be07783fb15550f1e0c98fd4876b17ac8c7431d8bca2d7a179c6490e6e0ace30f8694851f02041594101851e040401b8413080d0a3e048828f0f4e2c2a147c0370202101c0e78091043208547bd828f03aa1e9c5f68a45180e3dc415dc5e3019e3502159c5db09890a7603e903682872f6c23841018122499c0a14037806e02441f9810102871e8c0a14101a4ce00de04887a3020202441fe803721b6050a147c7a716c1098e0ea86ba8467178c53e4037820202441fe803702871e9c6084037806e04041fb83fd012210d40a191490f4e2fcc8b484431e61050e3d38bec820300dc0a183f90b52098c080823317ae2a945828be317de05ac063874b0d9a1e6441485c70ffe3dec51f88e111222fa45f590ad17cd08ce0a183f9006e02441318101086a08cc5818b07051e2c32119c14307f200dc0488263020210d41198be117ea110c1b78f3110622aac148c16b1c3d0a3e8a4828988861aaa080cdd117de040455542638f46024209fc07f027d050e3918bed1552064c8318c0d01221e8c6088b0b02da200469a8b610fea050c1968a45206207a45f980cf211a301c2bf8f7a84b33fbc40d9030846700dc0e3c6e7018d05de0ea85548287418c60682171166447c6018693180d04ee0b89113213104060c9906300ed03be3d18be0806f00dc1fb83fd07e202443d187a718222fb45ef90db08d62fcc26d8b60806f00dc1fc83f301221e8c0779063020103be0778aaa820303bc6078be1109a2fba077c74b0b521a3c1b08f7b0dce429c37d86a3230e1b2a03bcc0f222e2f82023c4ad25023b3201bc0910f461e9c5548c1121b611ac5f98b6120c6303411a8b0a806b192c5f84007806a001c16b82d100ee0b2c01b8e3d1d1e39b473a4037806e011c6c48f891f89011e1dd90d31fca19647c54037806e38e46be8e411c8603bc02b8cc9008e342c1538343020238d403690e301420744264858f07ce3b0a080c2a70792371c02b83430c661a6c08088cd027612b441c413b80ca197c05784750276098c412882d1fc6219c15d91b31c8e0c8471f8e89081a392471d865504561c348f0413b8cbe19e43ae82a707a210041df8e891c9104066e380650cbe02bc7db8fd71172098c15d81012366391a080c40b0dce0c8471f821123564672023c0ef00ae18cc023828e81271974049404780f603dc05780610246011a077c6330232050c09d8d0b1b8e390c0578061008f011c72385231eea03bc08040479a16371c25e8047063a38d2023c65f04fa19f48c98fb2806f00dc02341558cc2148c08086d501df219c3f04037877603bc73c922d1b0500d600382d705a201dc1658037006a011c1dd80ef1b06372473e40ef87760a6c14f8fe51b19011e3c184171c9100d601b800705ae0b4403b82cb006a12b425d84b7008e0eec0778fe5049e013c67440ef85360a22023ce391afa342c02382a719a1011e0a18d18806b00dc00382d705a2))) (q (q (ReplayFast.packedGroup 6 0xf2c49846278b521e8c2fb8a4709321c9c6618627112d231e4a980cf1381225e2f485e7125a43dc4a645d78ac603ac23a801f005a009c7fb90f701da24844e789cb12b6033c2eb8215126e121c04f807f23da33ba2ebc921139e033c23a8fb523da36222b1c41701d5115e15e84610ef611e431585450062175c2b2845683ff05ac0ff89a881d703ac2b18989042e06e44e28563131229a40754563912e25042b181b9138a25bc48c877b03aa11d423c85e90a2e277c06188c70ffe3ebc7b892631371231e23a81eb118d246650388971282158c23a847903aa17a428b89df01861134819880d0fb20cb4463ca0124de07a22b1c563112f2ff407545638932158c07547418a9a389a2b1c96f13ea178c4a0847508ee418c500859702da158c29b89e90b4e135403d81ad0fea0cb47ca81e909ee375a2b1c94120c628040b6801f0062061c2f1847508ee158c70189e9042e169c26a898900f6075481b4563928211d400f80311402061c0b6874081d7225c24c8927128225bc00f802d004e03ac2b189f501da27a404f80cf0a7201fc6784897924e225c4c4849912de03ac11989f4912f06e46fa89c488af0e6421843cb803e009c04f8475006200b47da81870796257c4a7891708fa01fc68b43cb8796105422b89e6879711d40b68e011ade11f40678922837306e43d383ca8ac711d400f8477004e169c2b188c6837306e424c83cb112e24bc4a0896f03b2007c0168ee901d6249c4fa89830ee6085448c492f8372126444b9045140225bc2ee87730a8217b40ec90310ffe22c426f905713e9225e1e581b90932225c4978980930727d44938573131126063d3896e925f26048318bfd1306261c49787a7140124be0ec8235133627d44978988930f1e9c4a04983a0c62ff43d385e31a862504500847d205d26060ec85ed003e00b401380eb01da1e9c4fa892709be178c067901714fa1ffc3b98989123222c410a809f128201fc65c49758bc64a2a49cc4df0a6e178c7e880d32129225e1e581b90f4e27a2171c0e705c518ce35a90948c430da401b43cb8372126400f86210c32009c4ef83cb131a18cc49088971396028434a853b0cee02046ae4897912e18cc1e58475003e11dc01385a709d2231e04e84d4912f25fc31989210932256c0758233139d18ce1e581b9112e25fc5fe89370c66101a44bc217131a277c23a801f0c4218640138bfd1166447c7da893713961a5405191ed0cee020c6ad45558f42278a1e5c3cb124215545fe89368aab0f2c49081b913be126423a90671396155446389cf125e225c4bf492f8bd24082463c9df08ea18ac30c84eb0a6e225c4bf82171f6a276c8f687370e3a3d9244bc75f0c66418c4d7895b1ff2276a2aac3cb124206e42aa8dff135e277c4ad891313b6223e10b8fb48aab0f2c49081b9093225fc23a90671396277c2aa89af0c67418c4ad89db21f2499c4f1455592fe06440ed849d0b3a17b423a8745089e156c2aa880f02c21f142a091e713b516ce8f3856923fd158e23a84770ac50f2e08c81b9093211d423b80eb0796158e2d3915c8797256c4e780cf0a72046400f802d01da277c23a802713962b2c4ed8aa523ce47fc3198937013e0f2c03f8cec81d711d400f8479005a17a47bd90570b3e42ac28a86c701d507fe23a816102da158c50241e7a2da00da0dcc1b90932079c0ff80ef124107fe00f802d03fe25fc0cc821512b6223c0ec87750b6624644e745b383fe25fc2b7c215125d07fe8f989af01fa07fc4088897101a076c3b98ff7139e137c29c85e10add079e0dc81e70b5225fc49b8a47090e256c4d7825913b5079e0dc84990b66079a3fdc53712e916ce2f681db09be24dc2d9880d118e40cc4f181c78882071a2d9c77312d6121c4ed41f7832207da0f3c1b91fee273a0dcc5a903ce1fec0dc85b3087a1d2c3d189428b671e8c93389428373079c0dc849923e616cc7fb80ef136615cc48e45b383ce06e424c85b3032a076c7fb90f71272279407e909d0a7620443f483fd0266263a2d9c77303b617b426f898112d620342d949818bc215cc4c080ef0829260623a91e70bce05848c08239122d25d62f0854108fa164c4bb8973910e228427e893b8f06153a0f3c7fb0932079c4c2893b127f1e8c4b9493b930a08543d18626927303bc431492f8bd217e248cc1190bda13ac26f85e3202e033c07687ff198222c2313c475003e00b420b8ff721ee3ed449489f701da47ac0678d8883cf105c7fb90f7090e24b448a893b127224fc0ec901708fa20144468ccc837312643fd892f0062007c013802d23e625d43ae840b08ea15147fb90f701de260c4c0891903ce251c2f180cf03b207bc401880510a62234666847d130e479c8ff8fb50bce05840c087170372189c7b689a6930b066490047fb89321fec0d584870b52291c20b8ff721ee25344c289e704b226c24c2c997032626124cbc9b7123a21644d9498583b2007c018802d004e131420a89ed1037405c40d88d0929b007c018802d004e25344a7891712c6257c4b3c1930b2e234403f847d0ff2249644184c08ff706ac3d187fb13161d2c538818f128e121c26289868ff712643d187fa8adf17b4457856f2489218e7fb89248ff716a43fd880d065a076c0d5801f006200b4013848712ce253c50288630e9626941f7843c92cf1fec40a81db0ee6) (ReplayFast.packedGroup 6 0x73c21c81010f4e100c397877702b20a22148c7770ef2171c38b87250f063d0c148855923fe167c95392c508ea19be337913c85230624498829115b11cbe831873b1e8e1c94498897b0fbd073e3d381010e5e073c4bc906316a22e7c4bdc31d15b1073e2358671038a19c410c85ab0ef61e9c3b481cf0e5e1ddc2e381c7173e126620a86e51ef632c41198498839f073c831873a92f311a420141cf8e5e1e9c3bd8439039e26942ac8e2b16a205ac56c41cf8ef61cbc3d386710eee171c3b485e5039e07140e38bfd0b561b9420a8f7b196229f465541cf8eee171c0e788c1842a2e7a397c7a70ce21dec21c854b0e4a1cec397876902ea07147154769965e08542d582190dca2bc47bd8a21169a15cc5a4472f8a960624715817522511ca641490fb07c519c62e385fa8b4b268c779410182021b9c220923c890f167c7f942898baa06941098757136108363d38af0838f16947f9410188821dec21c87770baa0e5c39481010512071c106840320b2121a106c1c70ef610e43bb8397088204041448729041a0854243c7a716f108360e3840282031ca422087770ef6171c4d6820d0ed23e8406381010e5e121c10a897b12f219c2243c5c7088226b4106876902021ca43bd8487118240e44bc48c18e5e110406387770ce104062ae883302f211d432588c1258a04023b4c7290ef617543b487a7170d1da622089ab080508364d687690e521dec1068ae5170a1c943bd85c71366213454a821914521b944708f7b17062dfc5c085930a76449a4d9c5c70bed083622085d50b8e26cc10681991f42100a4d9c2152072100a4d6c57f10a91da639484410ef610e45ba89ad0f5e167c58d8ab102d60624622872508061da471549ad8baa26ae0cc821504191ca6224877b088a2c6c0ea89ab135a11043bb85c713662ac44da8c43147e31142d289b71fe6157439480c6936f1dec2e387a7106e07147d049b58b8e23824d9c4490ef6111458d85c71a0e166c4708c428e731adc32b8738839f073c0e28ff293630fa419a923c860b0c144d7c8f3006d26a63298f96934f0c1c36d8036934b418c0c449a385063afa4cbceed1e2e09cc13d82791da23d041528d48903b152440e480b89c2202c826499188be42a2430c77303b22184208498583960292175c2eb006d214611485470a8a1a9c7f346d384f6261234ecfcf10a1197634e91a50cba20ec43386d2931f092c01b4249849200da4c6c23f006d262e09e924293130a8c77f498780a2134a4c2c65f1b2d260e02892c292ff18e413b897e930312b405240a9874e02a24bfc65f0cf9248e25d892292bf170c2bd85f492a70184090808482ab047c0aa494f9e3e367c16b8f0492832504649490d8b2624324a6c5c50a59250e25c8a6e92831e9c657493f99361e8464e49378f462a02498c72516a124be2d585f4925b12b4866415580ca02ac0aa41c98ea60722494c491161228e2493c71d2509248e01e8de088c7178423144378bb610da246c779091918f62cb8dd682af167c0ab40878c7a021a36bc5971a5d139e27386d681970aac06548d7809e235a17ac2f523f124861809176923f007c6a3491d8e86435248cc5392441245e2f092e0922b176c84048c781ce4ab228ec7590a3922d62f3926c912f11348e1486383960ab2411c04b216d1fbe557816d16311c9e3be8bf68e3f2f24355c30f006d189e1518efc8baf1a9c7fd45638c2a39ca2aac251049e185400c82c889331c7c3f744638a7237ea1e6c4ad09550cde5c8871d172500b61ac92a0804f177c0b688231a69007e00f802d066e0f340139063126e276c22bc71d14610f3624c801f005a0cdc2d58bfd0f4e24841198f7b139d0f2e0b187b2877316542a085ed093a1aaa19bc02712b506e62d5821a805b06e4016833707721dec0074337803e00b419b83cd079510f62c6908c879b063c3d3893712b623744ed85e7160a1dec2aa43cb805a07841dc84630ef62f647be8457065e236421883ad087d0ee600f80270aa90cde016801f0eba06640dc83370b5640d454f4337805a06e4131c463046106e600f81b90f4e26fa0ffc745032622b20c3c833079a157a075d2950aca0ee42af402d92fe009e3d3801f805a06e400f897b01d640fc4c587a312fd007e07585a90932007c013818713c61d2c6e8879f14e227e422086cd21ee063c077895b1396098c4904187803e07fc2f389db0a8217644ad81d5093217b43b885e9139e137c45a841d01d643dc0c389cb01de47b42c98dd7126d07fe84480ea830f126400f892101d63fdc4e7823312b5009e00f81b9137d007e0dc81870f46007c93389c6803f1e8c0758187093247cc23a801f004e00444a18ff721ee0fcc4fb89eb1322028c29b808320c647ac6ac41878372061c4d687a321b626ea0c3c02d01d606e40c381ff0f46271a0ffc5a90e9610f44a981d51ee21794406832d03de3fdc07788c7123d061e075903f01d6126449f85e50f4608e40ff89431fee03bc4fb8a7d125100c622a8747233e3f4a016c5d70ac603ac0dc801f006216a452383cb042a121c0c383370f46189c2d48a470932007c0168ff721ee03b44a6903908ea27dc8f581ff1af1189e4a18cc312610cde243891d066e245448b8863032643dc34989228797175c2b180eb0f4616a40dc801f005a17dc2f480ed0c4e271c4e0898521ee)) (q (ReplayFast.packedGroup 6 0x3dec47081b1188e296462d8c5703b24a720d8c16d0b2e064c0d884c50fea31e463b8f9522151d862f4904c82c70d9c0b1471b898a2e1a234c4690eae0fac4d045878bbe34d41bfc37f0c79103e7b9839887af1e743cd858d244d0f56025887b01d90f2e18381bf06150de6183924f061507e60ea858703f20de21d4c1750e4a0ea2184c359006d0ac62e4820a804f06440ea802683ef276c406417788d605a67e385c91355058e362868b0e0502b61b4905705c61b1c1844015802a058c37386e521b6499c00f80ad15b232c463e8c6503b2064c2218169173e2c4c406880f1f5e17943b9832d10be1fdc43489b7081e440c238836d059e0d1460684c70bda27fc38086ff0d6a191c36386bf0f0a2a54471871709be1e5c41f88af24364b8c2b38bd124a2328a0b4d26718ca064c86d8c7d03b235843eb85c70afe23848108f7b1946105440d8a9482c7005405680d98f4632da056c7a7002b326c49f90db24ce31445b68b91258e436c6388ac503261d145c8855b101e213c1ea837507ae1fdc3048063117a2034196859d02ee058c0b481d90dca325437389d913aa17943b99103136e02b41e580150f761f5441a8843105623143b0871b01b204640fb821b223e2a5206cc0ad18e21dcc2f689d9082a0d8c15880d9234a0d4c26f8cdd115d0ac616582b1059e10ec42b8f2096db35843eb85c70afe17d2534c21714d11ff63fe888496d7454c1834b678f621bfa5b2c6c50d121c0a5b1c017199d2d862e885d3085516e60ca87450b711bae07e849d0a7642e2046c7030a2a023428d4397872e1baa108d135021e08425abc74b0f720fec08043099fb60c2258ac6c705c646343814b1398ca156c5cf4b0d83b24a62585c3f317812c261fc8bc0960b273c184415d8d7a0572570c0e924552ac635a802c8a6b14d400f46c98c5e1b2493943cb82d20f2a552c2ad077646da54fc0cd03d122961178d94887b10f44524a95991e1e9c65587a3055232b253ecf591dae0b7c6d841858bd22e9a017c02f003a07140c24a719bb60e9c6e24a6f87321e4a528d0411a4d06fe02a8efe82e306fc0b88a86949f117c374914083e7271c0f94a4984ea34f2523c5c9085d28ee76e8f2305b236da50bca171da90ace30b82b29473005c01080f29467018c32f913294530b3c7864a2793ca0cea50bcf0b059a3c6a503ce3d1cca0b3473a4a0188ee11e4296801e93fb0a8c8ec494f929e00da4fdc6830e0127e637186810e0126fe05b89be93ef02dc16449f58afa3a1a4f6c6830c5d24362ed890c93d7279437f49e98dfe198c38149e78f1e38a24f2c6e9003e47824f1c02b23b5276e2f6925a93a73c8c6db82cf1e25273e0a589cb865e1bfa4a7c94f1396273c1678db2939f3c3c4e5c2dd05a2366a4e3c029003603ca4e2cd2904f23b021c8c62d0ea600cc1c887149387187c3ac921c83170074017818a93833edc8cd49bf809603ca4ddc17502d62b6a259c4b3106526e600c9160936f076c81e855a936b013c127408d80ae02324d8c345025a04846b648f78c2623da4d6c2bd006d1bb637687550f3d268e2e48fc6934304043cc497b87121c524bcc2bb1fa524c62e38796925f240c3c2481382021f4a338c5c90b8e0f84338452f8a5a14bc36680f710261e4248dc0f720d523261a48347147522de41b8b7908862e1a440d1ff1f4615623efc1750b0e1de67c7910a8ed3166c44087f7116d1ce639c8125025a33da39ccd110246372a39ace7b1a32049c6c5472f8b5a0ffc1df876c8ce30f6c218466f8c720a0c7b4438b87161c522e6c7350ab9169674a87831d3115b66aa87831aa1107e20f8e82872f1ddc3bc866e83f31ffc2b681f8853b05ac14e42898b4a34c2143c3f5182904061438100837f05d40b58ac482b300645fd41018ef60a240ac81d90202171c1cb85cd0bea16442cf8dbd158a06240b581be8b9b30b4556899b0933418c615415985121794080877b0b8e1b9463781590b563f1c8c08f7b16fa297453e8c6c82b304043bd8289183e0a1c63985c711c231ac3bb8ab9251e2df48108a5d00fe45d40ac8c7088eb05ac03f8d2088431c94518428982020a2454383978b8e24ba144c287051204045884289835604043bd8289035606240df817182e22ce2144c7770b8e05620e7d2a70df6071e3258649106506fe39d84390eb638aa0acc9a5090d04062e381591f8e05643bd810108721dbc2e387a7037e2b845b38b710bca076437288e117fa16ac2fc83fd16de2dac51381cb16ae17b40408cbd039d06fe3bd810124ce071c0ac84390b8e06fc58785ab23021b947bd8a17162a15cc58941bf8ef61ddc1cb85c70bca0a247b88239101a3ebc0b08869037d0a461a28f92837f07542f885c7230217e42d5885f065a17943d387770ede173437288e11ef6007c148891b14a62944527874b1bf20ff41a784df039606fc5198739115e11c400988c919ad0a462f287770ef61dbc2e39299202e00dc4d08c3718420d742108df907fa1ce2144c5ab23021b947bd8a49183208cc60b41cf8dca3dec5b788d316d905661438158838f2d946098b6682b3499c201406580ca3a82080c2870ce205640e2877b0ce21e9c0ac8769039e040421c87770b8e071c70f873b02ea3d1c46085ab043212620acc1cf0f4e04043bd84390eee171c0ac82911e8e121c39d41598ef6) (q (ReplayFast.packedGroup 6 0x4b7a15bcca7205232d43b982598bda42ca0fcc4dd0a2905ce0ea81d9170d026e2d7809a80cb1e8c0b9806500ce0fd41fd83fd1fee03bc1c382b704b231740fc823311c2318c2e290ba856f0fd41fd80ef070e3fdc2ef8b73173605d439280cf03d2029c4018b97083a404c346855703964a2212cd1ef0fa907e60ea8bb518ba296c62c847f202d07b63a687490f6105ce033806503da1e8c0fc8abd03b22a6c3b986650b523fdc2fa8aaf15a617141f78ab702e63dc440689db24622b5a0fcc597004e2e2412c81d907de36f45b941ed80ca019c1bf87a30bbe2a6c0ea85a91fee17d456985c70b920f8c55b83ef07e60adc557849f154607b439290130d1a200c0fc821b10a611041d483ab06c60db41178703086210ac1778aaa87c707542ef91ef1ee218fc557880d14220cb40f78fd101862aac21982bd23324a7a1bfc06500ce1e8c2cb816d0bbe24f42cb816d0a9616a47fb85f517360dfc1f783f303122dcc5ae869f22ea1c94887868d04ea0a0c13f8e131c360c44338437f9fee1de41f1871706fd09665c48a9b04b22dea3bcca9b1ff22dea34fca9b16ba2e6c43a8b9687c70f8c5bd456b819e029a2a9c9e508f243b400f406589d2019223fc34b0fca0b0a056c2e3006d019620b806700ca02b43d184171fee16a455e8ad314221dcc34f8805065a1fa44358173156e06941f98aa306960b0c56788e107de1724238891b08fd0b0e29e808122e505ce5088ff70d3e0cb443587ff10ba110c4618aaf07f211c41a58aa2815b019c05687a307e63fdc161837f0e2e1c3c0ec8a6102e631ea161c553106e05cc1f78725106905ce067816d1b861b5a056c0670f463fdc161871706fe02b43928173183902b60b683f9015a154e4058c7a85873fe438781d91891019620b8ff70b52019c161806507de32fc1f980f70f4611fe2ef8ad314220adc5578aa3019e07a4392834b1006201420e87e92216155c7dc8acf08f6290c56b40658f460192103c175014f1de40f440658586105c7fb85a900ce177c2a58ad31422033c0538189056e2abc0f487250ffe200c448841d0aa6442c2ab856b159e11ec23f868d1332135c1ff8ad7052a09c429c927b1c22019471840a7882e28447fb8ad303c216a42a588490e62206c80988e10d1a437c1d9876307f20f0c1df85c30b8e2b5c551842b014e14e41038ec31ea23b5413b8ef090373fdc1fc881a9093105c7fb85a90a960fe440d901310771a343b6858d0b1223ec26980511306262c38186f906422f6240dcaa315a6284456780a50fbf14f42d1c08100090b0e033854b0fbe0fbc0c487a30e9e069422d92b707e6168c1f7816d03c2105c7fb854b05861c5c36b88ab0f86202440d88e10d1a171c0d6807b09ae195487a842b06ef0ddc218481b82da206c6af883794ea21d451e42c387e61d3c2cb816d1fee16a43938d5706fe1db4343862f1f36206c41a85df0e4a2ffc454843f06da0b0c2184835986a21d45d8481b979e328453c8c39010245d23efc16d082e3fdc03387df0e2e3fe436b88ab10121e8c62e8d5f14b51f7e20b8ff700ce0dfc3d187df02e6317452d8c59027e30720b9c193109a161c0b9847d18691f7e1fc80a502da1f7c219881b015b02b406781e910061fdc20e8fef22163162056ca5b015a29d240dcbcf194229e4041834b06ba34f21bfc16d0b52177c346876d0b1223ec269807b08f60dfc0d647df82da177c40d88ef03d2200c3fb841d1fde1f7c31e481b97de30140568c08902316042c6876c90172f3c8168ca08fdf1a342d689988fbf317423e8c588fab18fc61c469f83b240c480b8ad2893f2abc56987df159d0f8e54d8b9b015a2e5a1c3ca5514b647bc51743758bd2202a1acc35924910dce0898386847f10cc11f82bd1c390bee0f0845f22090ade0ba87ee84730dcc885417395a6445c61c41438e8e17bc7e981951f5902b60c9869280cf02b42d58f7b0dca2ff40a182a900ce436c080887b0472498c0b94239903628b20b9d1ef0552019c86d8837183607e20a1c2a900ce436c05685ab0bbe150461181d91092294c3728f7b18761f5461b40b1893a14dc448907280cf02b41f680ad0b560aa42ef854121b6019c62381d90ee61b945fe8f7b18c229643b78c5a80cf436c424887b117a019c05882a90c7e1b9440d40b1855228b452f81d51ee21dcc372880d13b629ea033c8bd055222dc3c385df0a822e6453b8c790be207547b882390dca1dcc406881102ce05cc65489b7115e0cb442f80b10d3e2c340f783e306ea03f40ca89f113e60adc41a883b0f66050c24f886701fa04ac09390e900ce0bec42b48bda18e02b243dc4e9015921265fe80ac9057164c94e481b8bbe15045c38b9d173207643eac7730edf17b4469471ba55648ba2d0c49d0a6e2122224c8c925ba2912056d267015906c610b8e04815b0aa420182a903622ad438d8a991ee2203442f832d089207543728ad50bda177c2a58541047207bc0b080c30ede436c55d877307c626dc4ed88af06da0abc56884dd015a17a482b8517155210ec7ed921f0b411dbe54c86e515aa086c507911f04662b4238dc2a90dca2b542f685df0a821b9c86d846b21fe358455d83d70afe1dbc0ec81091ef6283c4698ad0836306c486d82a9221222dc3ec871a8363436c0b6859705521b9c23590ff1ac20f5c2bf85c70212) (ReplayFast.packedGroup 6 0x153470748d5a0c62f92469cced02560032466c8cd19da047467d48d196761e8459e48cf8616253a466c121024e35aa464c57d0ce501c60388116843b19a43b5821c8173429405c48c585b63d62461c8c31a4e0a1476b48c3850209fc6a74831906209fc1398d3089031914024848125a625fa24ac4ad092922de25d88b6918304b40908dec8d5f08a47cd86ae812712f404948bd8c72197c4bf88cd119e3edc40c825f00023da245cc6a10e0122de01e863712a644c48d142f78ca60bdc69b48b58ca22fc2457ca15150601fc57b421d8eca0872454ca1f15f2020459f487b9f2a2432228c46b0dce0f5a225c54d0169111e22884471662112c58d4451964a2cf42288b1c856306641584877a4620434374853310eb1714843487394162afc0408a9c90cf2d2c5a28537169d217e5758ae908fa2bba42bcb4b08fa2d1241bc837164a114c59e48539446213e0688b4a9093286c07e8b3690772cec38e8b38906f11342228b30906b137c3f24827904e324c2228c7a904f11342298c6c9047076c930481ba38a2e320fcc5410ab207e42e0480b958a1c74563480198e21c7463947e58be222bc406889314811f760328a2b019e2e32003c0071d291f560258eac8ef308cc64a43a39b2a0e8c6d44753984e11f4612474d80ca03340698a648e7b3b6c6da82d31e211cc635c90be8e572ef41198bbe8e5308cc64b465b83b233fa108c211146a020c531421180fe01f45dd417f88ca066432d817f04211c6e0678bbc8dab34f408d8de48993494c26490ac8d67177c2f18a948d3f08cc54a467187ee086a337c47b0ab109a61348a26841f085c2358109041d039e3638b1501ce2c12332c163006d0ac61588fc68423066423282108c7f427c8f3415789ea055a0acc59f0bce44fc0768159116918f629c86d48c33075448c460d86d6439a2ebc115149d11de29c887686e711dc1b945af807619ba2bbc77d12f515c609b88228acf0bbc2eb45598bbe18f2043c03d010d068e2e181a281d74a5c075404789d6011a049c27d0125154e50088d483ff16740ff45358a6e2b2a24fd1010fba048445c42b98eb216243a9908483df0ae414e40d9a0be16ca032c7a700ca07bc83180d90826005206cd06300ca07bc06c849f152a319400a88c1043218fc20a449fa18e005223fc7510f7111e6235839686cb11ac373914306ca0f5a09ac07f0a7604d2224c3bd0891036603281ef20c6499c06c4449877e15621f1c75925990a7626f829c86ef1b3437f43738c3218ac2a9436d905e2a9434589ec86cb060c0be810e86b70d9401b41fb88ee11e429a41ef80ca07ec83181ef07ea1e8c0f780ef082a3fdc54a835b16ae2e821adc63f0466319c3728c5e83df1e8c2d481ef0bea171c3e985c920c61cf45d08adb03aa0d6c38b83ef187a0c744dd8441088a183463f836d06ee28921adc74f0eda0fbc346844883df1e8c2d485f50b8e1f4c2e485c520c61cf47fb8a95174228145018adb18ce07549768f710c7e2d7c4068415187a0cb491883631fa232cc60784df03de1cc439591e10e021bfc33f87b083df07546338f71101a0cb40f780c31fee2a547e88c0f25da2b6c7d7886908e2203c42787f716be30f431f8415032217c45018a050b52355c1b98bd306b631fc3b988af0ace15c481381b486b70d8c8f28433057a0d6c7ce83890f610dce34783f902f24bb41f18c3c830b0dcc06e81848893075456d8c3d194a06440b5882687c72d7c56d43b38012348a1b7c2bd0e350a7629b8576846b109c895842c83f713a48318065082e10542f2829d207207ec1f983ef0f462b6c63f8c3d046a2f4a0fdd039082a0a741b787a318ce31fc61e8443137607ea1d4c1151f0a43921b7cff7152a033c2f287a318ce31fc0ec844314fe0d2c1fc8bd2858736d43c78daa856f05ac359429d8f460a7410a9074853b418c66185a9082a2b6c2f2829d187a26ec7fb8a95019e07a440188050fee22340d6807b00fa01fc5e98ca50d1e456426b8cb308f649fa14eccc315b6179420a81e10b520fbc63381931fee2a5414e8ca5202623841fc85c710760efc1d9845f08550a76067807f11a214f43fa87f9065a22243f4901722e616f41a583490a062f4c5588c0e8473078422f882f132108d60ec829c83f70dbc39441738bbe08e2033c6c7006d01963d1806505860adc0b982350b563dec5fe806719022e8c5408941088a08cc80b8cb50ffe3ebc2fa81fb0b8a4b6215bc4e9046b0adc1618234856f1e8c15b41f988f607e215bc3e30586019403385df0a82320456e8a8103b240c43ff83a91282216415b43a980ce0b0c0328c8120ae0ea21f1c2c3075608d63d182348757042481082170b9217f42c0820a8753302c653423580ca019c6408add046a2e8a161c7a300ca019c1d485ab1bea2e8c0ea8f7b12822ff454080cf058630fc8648233194e32d43748e088587019403383a917fa2a042d58f7b128237d45d181d5046618fc80b8cb518d220143748e09252e0fac3f48ca708920b0c5ea43a980ca019c56e816d004e2e8c5348a810756250406781e90752200c61f841d21310eae5348a8108be2b744008f7b20ae32d42c08ca717b201fc29d8111000a02947ef83611c5a11bc70c43a994d22a0422f80cf014e07a46538805205223844468cb50aca118c60843878b2614dc439437f8bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf42d5823303aa17d42e28c99202e200c20e89272176322a3f4d28d171913b60ea897888c72d5c4688c9f08c631cc3ba8ac7011a324459d81d9202e1ffc4018805101210743f484ed191221645b844ed967617bc56384ed208a2ad2276c0cf0bc615042ac85c104b211ec2768c971f0e2fe493b49998f422502273c07f24e111d62cd807f0a7a414a231cb5711a22b1c0468c911676033c2318433185a11d40b58c8903d2238440185e7083a426455a446396e202446488b3b019e27744ef8ac7023205b42b581e91912200c40285a711c2429420e888d0b8617142e385c9043615642318f7f08f6382425084e713320814104832f0b1e4b8c388843088eb033c23a8c2c91a32d5c5b68b57011a1e844688c93019e2dbc5b8d06315692dbe0b68dc313252d7e2248ab495bb0d745b289ea933f1154474c3f516391b662f881950e8a3eb42ad41db83b62c92073c49d0b3217c40ca87450db223a2046d0c71ef616a456e808d15220194563408d95ba02347bd857f20c6415c5af8b6f133e039a5b7c06516db1e845644b5f8f4e2a1a589ca310e1e07645be4add811a3dec2d4906320ae2b745ae8b1301cd2d7600a8b5096273dec2bf899f1ef616a488f8217160a2cec0138b92960b3dec2d48b5695bb023456e905720c6039a56ecadd1ef615fc4cf4add811a3dec2d4911f042e418c56e8a03956a00545014add8e3a0b8c51887a711a10b8e3d387a11729039e21d836905c63f6c07347e195921e8456347bb8f461e9c56e4179877e05e2293d1150f750f4e6258c25190e064c1e9408d9fee02320fcc1d503222c12046c08d223e3dec10d857f0fad02362f4808d1ef617ec10d857d022a3e0a046cb5720c62ad404681f9167a327c56491c718e907e65ab90630bde497c3d081f9158d02365ab9063156a447c10d9057011a2cf45368c9f1592322c64c85df0e3a266c4c9816d00fe14ec24e90610b7a22840c9889118aa1f84293408d96ae418c55a911f04363dec00f85e920ae234449b87a1158e322464b816d0a762d74644807f0866023401b8b1318a52d763ad873b031238ca5abc065140502360f085810afe32fc22d92b707020fa41df83270aee10c42e8851d063605740464b55992232244868c9a88c732442318c96959717745654b3f80da028a58ac259114105ee0bd81969627064c06685ea961b033c63642bb8576156a2f5c59702da17ac0f441af8b2e05b40d74b058b2e19e40b685ea8ac3179c2b04ae5939a01944b04adb972201945774ad980ca2b9250cca5d00ca2862509ca2b00ca284a56bcb8b00ca2ba250eca6300ca287256acc9f21f231ca258c47b093612c426a8c8895a707545be452589361492568cdbf1ac6049c7974acf96b246b45db489794561054505929114991eee3dd91a718a91eee44b87ba90532b240138b948f7746ac5bb41b59f9606d2272c16d22ce34d21bfc7a7152107e659d8c9b02da17a42f2843b18e61b1c0ec81f91051038e27280e306fd07e64018809083a07e2206c5db08191b460958cf28c231eec3688610959b3c946d081291a7d2b2e2f08a94957b04940958ce4957704a46b44ab78bee162c4a64ab5802a2ce2558ca6b191214f46484a73966e286c29c8b34941f283c03e80811599283e5398083141d2abe5a1808315212aae3d18b4495432f2c5504aa9897a473c2d74aa5895a1a52537c01b00a629ba54dc8fd15352a8e309861d0d950b4e6f182d31bb52a065408cec872b349c68283a11a89056e0ad839495373d446a684bb1e91261e05292430b5a261a540cd3905a6349a53fce250a9a3d6a53cca7f14f22a0254cc04f04a92a0e03784d283bb0b3c6d7419f833e077253fca7f1ad5294e3238a529503379408f8f1a93cf279c70f4a7f9b3e04946d74a7b80360e5253cc12b023a37b253bc3fb014529d66bb8dad0a9a36da469c8d31a7a367c0948f1a94a7238c5294a619dae36c41698f0c94bf3b4478382d31b55290673f8d84906329044188ee49187230c7648d3d05063c724ffc8c113fe34f234cc6992365296e00b8ea2919b0d7401b46d5919a1b5252cc141225d295605b82e921e1294e90d8796884b10947b549ff93fe3c6a527cf3f025236aa524c4bd1ea5291603589068003000412f4a4382823a52520c83114923b2251ec171155928be32686f885af34e46a882d719d928b60318ea091fb23f47a584bd1a9523f625b84b91a9d0b566938d5105aa34e2186c57f11f90a26186828885bf37bc6b582df1bb5289e7688f4305be36aa186c30d04ee09f4693430d9dae353c13a8ef283cf0c340f34a1f9ea63b5416f8dae94232d2c3d18b34941b280c4684a058bd23de2501c7a7127b1e8c5aa4937927a1e9c49b467b8cbe19ea36ac6d51b3d27fe0918de4839b2a4c03f8b44837b07340de858e93e7089411489a693e32ccc59d8b351672494c59b49ed844a212c3d483af0e2927568d48af49377286c49fc7a31445234e49f88d2936f20ec92947a595fe1e9458049a18a6e2cda4c8d11f03723dea335c61f0cd60fe4506497b949a295c4268a0a929f41ec109493f825a049c6d7493d94da1e84535491b9bb637a41d08dc4918323046a6812519f5037e3d38b3481b71ac42be8f7a8007036c00180de92331db43a783fe80e3045c0388fec88cf119c91e42b1842a0ac2477cef91dde) (ReplayFast.packedGroup 6 0x28fc1e340718bca01942d4901311c21a3410d85c30bce0fd41fe81cb038a488c26b84d9077a11ec2c4876d0e2e48fc32a8bdd003201c415b877107a6284c52b8a6703aa07dc7e943d3819e0f4c0ba8d7b19ce048c6b243d380ca30a415ec23316d10ade0328a65184e31345c68c8d177a05d40ca845501fa155c3078cf482c713a40eb82bd03e2105c03e843f087202340b1840d07a60234206906300ca30ac5628415190e01fc15b43d39332152c032897b0ad62afc612872507a510360328c271582313442683c6857b07c420b807d087e10e4046903507e60af420684b1120201946158ac5082a02d415b44b188b606943a785a9206a32fc20b80650a9626640c4892909620ea439844b1814a32ec663821108fa2afa206c06514ca320c6138ac100fe45d41e3d06315290af622d81a50e9e4adc0f085a911c21a342e385e70eda0af4218838f1bce2b720ebc1f107f6075a1ddc77103aa15042f7806507761d1c0ca845512f23f4c50e880d101e164c4ed896b0f8a299c26e849b0a5d0eee0ea806514ae312c067901708fa14f44018805083a223448687830a01075e206807d03e20eec03285a9011a17d483185c503ae13041e38a9715662b0455f8ac50ee207547e985930a8200c440681430d9a276c24d852d15850f1e03283c715b6321c62881911fa6166c1fc880f17821fdc92843c782da0f1c258819312221a4c56b44b180ca2ddc51e8c4a878f019462689111719075e8318065011a086c85283bd03ae2a5c5598a0b09da2b021dec06515b6105454a84ed18a10eee206808d00fa01940f88417089208e41dd8a0b1582033c1fc8abf1582282c29e8ac508fa029454e808119e242bc6ac43bb8892105c04680650b52075c54a841518a2321c584859b03261d1c2f78065078e1fcc3fa832d0752405c64a85bb1209075e2f283bf02da0e7c032808d07f2029410883bd075a0eec6818d011a121c1c32181d686fb1b5c455880902da019438781e903b21d340488433161a28620ebd037035a075c0ec87f506fa0cb480381e9102e1d348dc423983e211242d4808d0d1a08e41fc872f0876162426984d913060d7438140a78bca019436b8a3102da1c3c20e8b8d15ae206c2df8909014e38bc27c878480fb07c403e808d09622d2c077841720c62a4c5798b530322445c58c83f916020fbc2608b4510ae020c0788877169d12c60f8807d0f46023459a80ef082e418c5438ae7167206442588b1d109a2c442608b3308fa0fe457a808301e2181643b8b368af3137c24e8537115a221c27e44c18b5203bc8319075011a1a341fc872f0b12134c88e8983028e1c0a258c3ef222e2c42177c36903e21d3c2d4868d16ca1c0c3b690f505de1164218440d87de07c20fec08301e104ce2c9840c80fb26ec03e84b103fa2cf454981f109d22bcc0998b4f07ca418c5a985a90bea17145a284c116320fd43928b23121a22847d792d9257113061fd81f0826714e407e81330b52404c34683f503962c8c95d857909b107f64dd807d096207c43d18a870f461dc426085ef0b5207f41f290630bea2ccc59c85c50a82164c1fd8b11133e0fd43928b1d121a1d1c0ca88a10c0a22b43c8849b24d107f63d184c1166e21243918b332182226440a899f03fa065447447238b52404c34683f503962c7426c84550af3065424d8c00898321bc83a43e5a0ea16a434681cb099904ce5a290c1113220543f592b9026620bc59141cd8a7a14e45a041b58bc20f9427e40f18b361ff4260407d937606ac25881f10b5201f421c843b089203c459c8b3d0a82165c2f781b5166601fc23e83ef163a1d1c0c98579166e41d41d4821a836b255c4ad81ab0d1a0fbc1fc872f0e9207b456e40f18f462d4c2cb83ef07f22c8c2238b01069621b41e3407d896207c40da80f100fa418c59c407d9622213458e83f315ea01f48ba40f18356023421980f1006e03440e682390436404a0e6cb330a7a01fc831872308fa2ce20dac1f10f4606d458c81cd0bce2d4c4269175164601f4417c3f31601073684481f0836b07c425881ab06ce10cc01b80d1069206ac25881f107de08e45918b45039a064c2cd81b509cd0d9e10d907482c707840f885a921ee238434685c70bce0ffc1b381630e061c0417786bf0cd6117c417843103da002c3b648f1835601f445747318e9e163c009807507d2247c255861321e908e61f785a921ee238434685c707f20ef41d6872f20da16342c488fb09a6014411c44b1811a2842231c0d30e6107c64788a0d00ca07c48318c9a83e3283403288f108c629ac0468c9117fa2b1c2a585970962322445981f117261d6c9418c2c896305b403283ab02e607545c941f18b2e15044788a0d00ca327c2f7808d1922118c53588b30b4e2e4c0ea87d903222b540fc86790f1a10cc03d87ff115a00dc25881f0947b07540b949998a9601940b68a3c92731ae449c48f1941a0194231808d133224dc5fe9063156a1e84564871d132628c44508b951122042c45982172042326464585fd0b920a742c090c483e305b42ac8f8f03e1234624e88f08ff7137c3fd4463811a118c4688b5720c6327c3b885ef167632442f18c9b0a8213a45c9823303aa325c80b89790ffe200c62988b1083a137485d8b5507da1d6a468c46316ae1e8446889dfa0c63272468c08d192623442748b9491a3)) (q (ReplayFast.packedGroup 6 0xd960058484869f002c1e743358a2222d20d1c545034507ee0fd891c863b0dcc1b242ff84fa28ca023c54b008d0ade3158390841b179c243410f822a007c08741f78efe433a0d9c8f30b6a2f220bccaf300ca2e5206fc22921de3e62048c6b90bc21e12046c5c70dd5002e106831d00161b9406f8065011a024421981b302f211240fb86750d1a2b944e489bd13a2275c24e847d0a6e164c0ec877313b621fc25f41b3811a037c032831d01221794219800b0dca06cc6488c9718e617b426f82ff066a0d3c5fe9063158e0adc00a42ff81be019404681b31922002c3728c9709be17b418e8091086631cc4ee85e5003e13a456382b706ca2d7215bc77303b215042e088090cf106ce04680df00ca0c74048843300161b940d9836917fa0df415b800b01be06cc032831d01220234219836906fa2ff40ea85e50dca0bfc1d68c8514ce029e0538926875b150403284df0466297453189771142249a17fc00b01be06cc032831d01220234219836917fa0bfa1bec00b17fa037c032831d012210cc372808d191a31b4532837d152a411464183ed0b3216e4626437d81be0194046800b0dca32345fe8a65063a02442198c6d0b2a0df464185b907da31321bec0df00ca2ff418e809108660bfe0fa82fe86d31794372806520c600542a0859506d2009c5618ab90e3a137c3b9897706050da60ea806506bb266c56041b3811a037c032831d01221794219800b0dca0d740d98bfd09d22e3c5be87dd142614e41b48adb0302479c881847b25250da60ec84df0bda15040b58ba48367037c0328b5f06ba037c032831d01221794219800b0dca15042a5859503662b0c4058ab90bda137c3b9816b06071ffc45089030a9e1e1427d9102836715041ae80df00ca0c7404885e50866002c37281b3171e2df44c985ed09be05ac45041b381be05b42ca8065063a024400586e506fa408410b81b10bfa0da445985c70afe1e5c366899311561f0c1d68193122606cc33a807b0e060c0c0a843ad989e3754625437d81be023438e837c86bb037c032808d171a0d741bfc4e915810d7606f808d00ca0c74048843318da07644cd844915290d3e032872914d50cd606f806512fa07dc5c942b78892019415b431d8596002c86d843a83ef002c372801f03ed037e06f820d841a10e217ecae9164e156c58f41f1888a0bf20e6c47d0b26127426440f188fa176c46840df81be41d40e68bfd01e1037e06f800b011a1b9400f81cd0432418c18e80f10b521d2c0bc81f112521a3c012801d12ba25a44b289491256028c23e853701063562078c31d01e2002c06f90630dca436c19a8b2f16a22d0c3fd8b4c866b1e9c5998b37164a1fec59c431d91c2171c00592670fa61ee492a8406839b002c15480f1066a083400592670dca037c18e884903990c7606f80f100161b943d3831c839b2cec50d8b1d16662cdc0e680e6866b03c40fa820d05fd0c765978a210ae62d3217fc8e10b8e002c372801f0dce10ec3dc835d0eaa1d4431d8b66841b436c00540f181e241d40788fb501be002c04686e5214a08345778af115da2ba442f85db0e3a137c29b8927086e494c45386750d9a223482884fc841b429400586e51f6a037c046843d0876083481085fd06d2171c2bf82ef0f2e1b3417f883b13e10bfe3d38b51169a2d0c11cc47d0a6e3a92106c00b1c0a42943728fb501be08e41068b3b150e2c7459c883b166e2ccc0c98745077108e60bb800a841b0dfc0058e05214a1b947da80df0f4e28845908b51169a259c5a140f181e2085c4a28947001607dc0788217041a2b9a078c00b01e205e411c9039001503c618e886f15ce037c00582ff066a2a1c58e819314362a1c4ab895b0dca238459b8b3300fe03c423e836515690c7610680df001608543d38a2115220bfc590831d066b171c6b0431d832625b44b786e511c22d345a1807f01e211f41b28b5085ff499c0054239928e25140f840df811a002c4b0896301be2d240fbc17903e30d3c1df83ad107d037e04680de83af034c0f49093122d02c6058888682d71dcc0b54173914e16f427f416b83b222c20b1c8f1115e020454440a79f1e405a03ec3fb043501c665f840e801701f403281f1011a002c6498071185e029c5ca8163191607540328a3f13bd058e0328b950b52058c1fe8bc517fa05ac0ba89de82d701946498a6d019e08cc64c90a51f0e382425083350646072c0e291571ae5058e0328b95159223842f384211939029e0328c2f09d201944ef8065159205ac84c88ab1012105c0328d5f14d901c603e8065001607c42248c9d00e20fec032882880e3023403e80650016324c0f88417089229b464e84e9159205b42b58c8b07de08e2005c16300fa075c21f808d0bca01940f885a900e22ff41b485f520c6171c2e4800b05de029c5628adb190e30ac0b5831d032207542cd845521fa31440418b0a814f07dc0b980a685df34b4940870282e7266403281d502e62afc2108c24814f06240328a9716d21c94053400b887e0da45fe843903e216a4046868d05de2d941ff87030e024bac04c82ff0d7e159c33582ad00160ccc21841f780ca309c5c68ac108422a52038c08d03ee0d9c038906307ea0ef2038c07107ea0f1c1dd8a12878f01941dd83c702ea2da21e3c0650ad60eec5c542b78ef210520fbc07100ca320c6138b8d03aa) (ReplayFast.packedGroup 6 0x3b847b080031ec5032e19586e9062a044c1f58271135a017408a810d0d6214b42e282b90d22032c80a86fe81971b9400590630bea0bbc2d580cb07c612246cf8f1b1a7a1cec09489430f7a3caa244c46f0e761d6c44b8ad1025a1b421f1c937159a0f4e6d58f3d1da2000c79f42b9862a43aa0cec62d0a221a2c37e4113935a0c5408a832706560434374822902261bfc0ce821b0d8a0ae41e9862d07c60e1420443e391a22adc1f4419d8d8a0ae42d5819d07d20fb41f1881d0c5a410c15990ea876b343468882731a15044e18a86e90dfe0c5437486c521d638248238695094e1b842e285cb080e12d42fd405d862a02ec374805d0dfe16d4175405d8dd20c540c2810d022602ec4d682c7076a017436586e9062a1bfa0c2c6531095017611486b10bd21d842708583094e194c28b869300ba06121dac22900aa48e406e85e9076a12247ed86008a6314cc43a853081eb018c07a92b491b3037421748d18afe4b92331c9b11579092e331824a91970a843f548c7865e0532462cb7700222df245ec1a502b51e06389878087cf09ec1f348b7895a028a40fc3ff0d1e100a1abc41514c611f453240038256010432284f703760d5c40f80651f9e000a45ac125023e33aa42dc12310b522b66b6812d1575035606a8f6887c70f8c2a489c291330f6c1ec833a90df21bc19f487f8cc619a419d487b9cf6362c08e8dd290df0f8419e486d80ca2a4a432c6a70d9503c685680f111261e0c43d46d782da1b5c7c78a9e878f137c48a86b5078d217e5878065183d216e4d88d6d0236368a42bc2c903c219e2426c63b0ed9212e32686fc8b7b16f438048458ca6094c033483f8ba2171c02a805d0a2d20e61e083af20d912ee31b84bb05fd20be95386ca86e33eec46c42cb85960dc2414c2cb13ed090e165824289630b2c258424f8596093a411c2cb22d506ce16581b2830f0b2c0c3443f859610fa149c2cb052500de8968036860f0c1c01b43bf877e00da1e7c3cf006d0ef61de8036875b0eb401b481585962a8a1c8c391006d1f5616587d4836f0b2c0db40e381c600da407c2cb137d202e1658a5a900b0b2c8de48038596475a3fec2cb25791fee16590708f5b0b2c3d6469385961a4a06cc2cb01b10dbe1b78036847f08fc01b435986b200da0f6c1ed006d0bee17d803687970f2c01b437986f200da3f5c2cb136907ce16581f28f8b0b2c4e347b18596278a3d4c2cb14711e4616589fc8b670b2c2d9477f859643c22b8c2cb0ae102f616580bc8b6b0b2c2da455585961552075c0eb006d120e16584828ef3232c01b462d8c5a00da3bac2cb10b51d2e165905e853f0b2c14f4747859645c2398c2cb21a51cbe46380368acb159401b402d805a00da394d297006d07ee0fd80368b7716ec01b472385964742388c2cb23b11c3e16590b68b6f0b2c2db4569859615a2375c2cb1f8902fe16580be8d831b0401b4301860200da120c241006d095e165825685d30ba401b42f185e200da074c0e9006d0b061608036857f0afc01b425185960942129c2cb04a51afe35f80368d970b2c36540f3859603ca164c2cb05911b16362803681c3038401b40e581ca00da36fc7750869007e00f803683bf077c01946db941e2a82364c9d3241e29d41678e150a9a3c2216ed20f14ea0b747138f4d0a9a3d7a363cf531daa0b6c78d423ba39e08ea357ce951c7a0b6c73a424b8d5a144200fc01f04950f3e00f83ce81bf007c06f46a5803e294a34ec01f13d91a4e00f86ae8cf3007c4a7417f803e05fa15cc01f057111e600f847886db007c1b64185803e0612335c01f1c9d07b600f81ec8c87007c965415d803e057231dc01f109518be00f90a8872f007c1cb41c9803e0722316c01f0f6118ae00f907a847b007c11e460f803e4b8a300c01f25ad122600f84888b83007c43243b5803e0ed22dfc01f21c116f600f921a8b77007c8b241a7803e069a06ec01f01b916e600f87a88b43007c67e456b803e18022b3c01f11c5156e00f88448a8b007c7cd452f803e3e62288c01f0c5d00ce00f80328a0b137c486847d0d7241fa280c8fd1a9913fe76b88c51e3913ee35c84f9971a019457544f19ee632fc8c844ed8c9e4bba224d06d021d062e4f0806512e100be224802f1f6a062a224c00b089218b4112861b04561e4c831873e89bb08a41128505135d13262e391388983007c11490ee849f16dc1278055119d12fe0f5880c803f007c3748a00896711b42938e76896304e405987ad21e20d3a243c4e30d4a1452242cc7300ca2cba224c99d00ca252a222cb5900ca2b7a149cbc905261b6a0c3cfc5030d10fe82f84b2865b162c26941eb9f2a0cb40f584f10ab110ee0ea90a3223510e62ca872102ea462a21bc16f02ca1eca21ac5f11046474a219c5e502ea1c9421a44318322203c3fb81ae884303dc158440f94f620e2206c1930e8a1c741dc43078056007411282290a0a03b4363830687a717ec2e286e081cf03f4073418d82da06321d8c71107610dee011839886870d0c483809c861f09ec686430b9bbe1a741bd42ed85ba3c6a125c30f0616092c17643cf80161b221e3cdd523d216821dfc00b15c10ef65b5830e877712e464143ada4ea0d3a1c8c00b254505ae2f2816a839b14dc0e6437d84ee22f210ec297043903c629b80f086e70a1445b435980160d621b4c00b0dbd))) (q (q (ReplayFast.packedGroup 6 0x385c1d383a11e4608dc78a4267873e3b5471183a707423d5c11b8f3284bf0e7c48d8a711be208de7e48fab09e1080e331856f20ae03a408c800b017e27fc04f805f00da080c138824501c629e4174806709d6099c11b8ddd1bb6097c6f74237824a3d4c76a8ef1046e205c4108fb70f82106c6cb426780be01b403384eb00163b2478f8ee504bf08dc40b88211f6e1f0420d825e840704640528163118234f2071c24500ce002c4d381190cc60c1c07180e9017e3fdc2b7862b0526080c297833904ce09ac2034293a0aa0816203898d080503a600586630ade415c07480bf040903a60058067077e03a42044245a0ae02fc331856f0016081608c8a790faa27fa100cc550f42314a088c015165902fe00580bf00ce044418480e90dfe1c0c19789a7131a2622074c0e90571044605f88cd02210676179856c82233fdc331856f081202fc0338201023217a400583070bea415c37f89e90e0615ec354832f05660f3a065d0631fb502fe331856f0232002c05f870f0196262c088905702321c3c0ce8163823208440328162833b33b45408d27062a0b6469e41118dd6211428c40cb86c2046433180bf0e1e0814104906300161374065829311e602ec19785b5022219ac00584dd0bd2415c38090ab0d062d841c9815c8197046433180bf0e1e15bc00588d320ae423a05fc00b048a0d8416a8663040a080410480bf019600740058119003209141b0826d02ba151c35e86c31fee02b42b785e911e615c428585130b821e0438584b1033a1bc4134c2970675091633182050402082405f80cb003a0064056856f0232002c204824504d209b435e815d0a8e0b540d985130f021c2c25842d580aa013c469426d919e1dfc4d34269803a109c2168389107e05744d34245817e046400c831b048a15c43bf805720ae13ac005826905aa1bdc24042698cc602b42b78119160a0842122c66304120c6c7fb856f0812081405f80cb003a418c0058407048a14640f3848b1fb509162f4815d0bea0e1446840cb823200748318ff7015a198c2b784eb00160994204826904da032c122426d863623dc00c85710efe1eb402b92cf04da1bdc16a8b57042109b62408211016a01944778583115e09d476942698dc621fc38042658c3e184c1b08268848b101c1b0824511e5032e3718ff70ade17a4005875904da0fa419d8361081214cc1d786010dee23242fa40bf8cc608041048019003a08142f4800b0d26032c05f82650a361b0c28e85b4817f032c331820100320c54193801d20c63fdc2b785e9001602fc2458fdb00a2123c5e481b30d7a141c35241a3966e14ec59940bf8cc6082406585190d863fdc34985e90a2e02fc0058b610712138c00e8511062a0cbc2b789fb080d032e34986630402082408c8019062a0c9c00e82051fee15bc2f4800b0ae21dfc02b856b0d56068c28a84c9090e02fc5b0838906da032a355c6c30d7a142c80a86a58b824174203456b84ca145436190150a3b15ac1c0851c84cb099405f46938cc6080418a832f0cc615bc204801d0032002c38086ff0d061a2c2da856b103d19ce86380ad1fee1eec3f04671991201945a14663823226422dec0ad1609164638e86d6815b02b47bd857f0bd21f5c0dc41f18d4a1c02056cf7b0b56164483185e911c21b947fb9021015a2ad42a081f10b7a2cdc5998ae7093a436c59286d924ce2c722dec5e911c23dec2c885ab2042418c0568ff7156a07c42a086e50b7a2b0c55f8a97093a198c36c92671565198e86d8ab88b7b1c744c98a3123ee22ac46287c31fdd07c68318ff71ef616ac0568ab50bd240842bf8b3b158e2e4c42a87d8815b3dec2bf8ff700ca02b41b587a712da1b9c2de8796815b3dec2d587a720c617a447086e500ca3fdc0058a9115fe2d343319021015a2bc41a381f121b62cba331c06515fe2abc5a1800b014a288429d8d4c815b02b47ed872e88133fdc20446018a3602fc8b6406f89ae134c03791788b07248c53f4211842221ca240cd4b1a9e34c428084811a4d14ce203840906d311641b4450999aa338416d8cda89c3324c29e8c8a8983279c53644b38396488a253c0690981122643d84891ace04ac6e54489824a1c221f1c7391cf6374c0908d1887a72cf464e8bff185d0df63d08c8a80fb01f483a4375966a2ccc50d88db15e906e62fa81b90bf50bbe03287a316950ae612086aa84cb0e045b041138226001445a866319f1000e37480030a61067613284028227216c45640cb88120e04203409b9aa234f416d8d2680bb2eec29e8bbc8007043418a805d0006032c35386e90136191c87540cb80162f241498e5700ae281204dc0db0d961bfa001c05d062a0454193832b021a1ba4372800b135a000c83a8ff70a12086c83186ff05de40541fd83f50a4e3c5c29383d30a4e265a001c2c100ba0c5408a8327021a1ba411481130006067425386830dc219cc2e2857f057217da001c9ad022a032c089805d062a0c9c195810d0dd2185c001809b0dca149c3388fb509663a747298e3f06ea499415690df1d3e3a2c1be84b71d350dd634882ab1a5a345474d812d0972287204dc61700ce481c93e837504361cb4722400381b61b94293800b1d1a1b9429382710436026c83186ff05de1cec80a800316ae1d6a15cc8630435032e0898115021a032c1f8857d043617f2001cdb91e52) (ReplayFast.packedGroup 6 0x16a404f82530a1623843468ed50bce051486f850714e5142e10880a51a4d094e04f86eb1006201412985b300b21c641088d051a9633b41e184e3013e39bc6aa44f5845e002c1b188cd06c201943d182a9013e395c5118b4b01a23654375880507f61c640b18cec89e30aa404f871909e62f045dd805d21b22ef205aca750169112e4a184f71aaa34142a68a9487cb00347a48e2308963d5a117c8cd06c2038c12883e5102613d4117800b06c6233404f8e5709e2141c50d8b3501a23652283c74d1b2913c64668363013e395c409800b00ca13c46ca87a3109d13d61b084f3119a0d8c04f8e5700160d8451a8af5019a36ba279c06523510f961b088cd04a213cc1b083ff09d20d841ff80e300160d8c46683e5013e41d48318e57038a29cc3a692f31b2a08bc5e043e58dd2204c071800b06c623341b083e515ea2c7459e8ae7045e1154298831f1da10f96071809f07ca395c3a688a500b913ce07188cd06c20944005836309e601943d1809f0552395c5a58b0101a22292279c36309e30194409893e89df149c8bd44e380ca1d341088cec89b7171430544cd80ba01943d1886680bb017451a44c986c6395c46644c188be451225fc0a5042200120b3c16714d912ee0b38a6d00ca288a258ca51050609dc6984213842601c445e44a1862e079a24cc21b000d02a67118ef11bda3d5c76a80a91ea905162fe81451cad123e35686a1134d122e51b8b5b01fa2f1a219ce211c4613dc6bb4369a072046403e881286af282c0328a0882eb29ac0328a2082cf418c3d1809f14ca17840b385a9082a41d450d83570d1a0da43f988a10866135c47d847b0b1215643b68a0b0e2e0fec2ab817501c510ce03d81cb2122282a1b4c7a3013e2994005816706ae055c53384df0d1a42242e485c7143610542a085e10ee216a43c385ef04b205ac0ea8a5d145613a450583690b0e3ff423d871711f10da620a8a1b141605b4005819314ae0fbc65f845b03121304197842c86af1e8c0b38a1b082a150404f8a65001617bc531835708662284455836910122864881816b09e613bc7a492811ea510ce50d85590866282c1fd80e286d31e8c04f8a65082a286c53183570916299c7d7836903aa175c51543698f46027c53284151436298c1ab848b14ce164c6de80e30bae1e8c50d8a1300063f4c1b48a568917164c2a085e10ee217bc26f80f10a6e121c3c5889102d622c4892829d14ba07540c780f719a628aa243c5e112e5097e2c985410bc2449412f88a11275059e3c3893681af1ab437d403f807e1ed406b806502ce24d449988be89030a844024223958a0194547421f843e08841118ee2887f1a8436541dd9e16077478d439b81c60e6c3c9441b87b646ea204c34f0f26038a0adc76b0b1e0f740ad43cf83022c1a169c2d31ad50ec6329805904a50af63ce879b0afe26ca15cc24324650a9e35386530d950a1e323870082b30ae45884157a0c616a404f8f8707ca1a3425084cd0fde455c4c382a717ca260c38f40e385722c441d88119013e309c07186e501d21ba4617906316d206e47048c2b03aa171461285410b2620ac4cc852d09361e840a182871859038e15c809f184e2c441d88c29079e038c15e85c90572309458883b1013e309c067811900163f1c0f08aad183e01fc42c8c2b02b2055c67643cf8572027c61383b10a722c4400588e10bce30ac1198b6909d206244cc8e2281c70ae4614809f184e2c440058c25079e10245b48fc7042a26ac15885e7063e30ac07187531d1d102624e83b1057204bc30c8081032a2eac1f88c14879f0ae46128c2916220ec404f8c27019e2ab403f813309310ec615c83cf16d20ec4588809f111e042c20b8bfd1166309c6158c290e761d6c0c48999184a14dc71943cf85720f3c55690631856009c58843cf97fa0ec21dfc1d5097e446a1d8c2b9149909961328544872709dc33d436d8d6a24ba19cc1191cad0b5604f8e568573019415c81010f4e1f4c58b42b980ca1e8c58c40e78a76039a101c05504050ace781830484cb188c1324293807a12ea0c3c187087d09ae09c84da849708a4125426787be0ec20fbc4592562151421581f7071e1442115c22b0e1a144212fc5ed0af1091630b869c846f14e441a4203873e29ba0d1c5e510c1038e9408be5215e1c7a058c53908fa038c093812101623e32074c11501d1046e4538925114e2234450889108fa176c93f811b053906763298a2e81d31ba429840e3870e0474099401f8c5a233400f40ad8b8e291a04fc5bd013e3fdc0718a6b0f4202b2071c0ad0f4217a42de8ff701c640845c940e39fee16f433981ab16e2009c59d40ad8b7a19cc05685e91fee038c0749021172903a659e81ab004e2dc2071c5bd013e02b4536409f813e447a05fcc8500ca2d0204fc09f01d21bdc0ce80e3017e4b5482b86631fee02b42b7811900160d840528163000a2d5c0d180cd19da33ec6a983350a46140464240e981c6418c04f90570cc63fdc2b7811900161be41b080e8833b038c831809f20ae198c7fb856f0232002c03383090df203a605281630339038e2f485f50b02418c05f809f20ae198c08c80e30ba60c8410940e38de6146c28a8057092e186c4668321101614ba04fc0e3048a03a482b80bf0cc63fdc2b78119001629e417489ff013e008c101839f09ea097c13381251d92)) (q (ReplayFast.packedGroup 6 0x2ad453a874d0499031e5678bb90889003637582250df20674391877503920e0400688d108320fa2006ca550246003468f8d0d1a3a33dc0aa8ce881270084189831706c2006406384068043043c04986f506c2233405e86eb00160d8c01084d70421043e04986e700320c84191800b06c623341fa809f028a0b9c0dc917b228a2d5c087409381260d8446680bd01521be41f6877481270d8446680bd0dd6089400583630932084401088e10b4e1c642e484db0df2067426a840701261dd4307848b0b16119418d838507d10086375872300410846052812305aa0b5a091c16304220d5c50e8065010622ba087c10f0e9a36cc27d86b9104d043e41b8ae6817b1324037409388a2415400c406f812601bc0878317062608bc00c80bd07ea2d5a05ec363001601bc087800301260c5c189822f024602f410d8e90817b23341b1800b00de043c0018093062e0c4c11781230032069482a8bd90b92173c2ea80bd143d08be1b182888247019404f8122821f01bc0328093013e002c1b188cd03ce043c379917f0a62048e3d180df969e288c29c8b4a80df024c04f800b06c623341b0822f0e9a037c0f38d6b0dee1bcc39e906322fe14c42918a67192a3234091853d148202fc2d38a81130601bc21981cb02da2b0a06fc09306c60c5c18980df0513499c22882bd0152086a06fc28906260c5c1b188cd013e08bc3a6800b0586037a144c363119a027c117874d04ef002c6d7422f8126027c0058363119a286c59a80d1045e000c5398dae845f027c0f386f322fe14c45394093813e0d8c46680930e9a08bc126ca1b01a22cd2117c363119a027c049874d021e1e8c429410f86c2043a049c315119a002c0f3917f0dee2984191873d063e0c6c1b1836114be1e3c11780651b0a36546cc863904ee024c50a8b0115020da493381cb080d08be04f836306c2037c087d267055202a420340df94da324c27085391c123262054c0190dce08bc0058363119a0d8404f81770dca16ac72b81b9082606742e387970f3616241898319063e079c8bf82d30dee1944935898506e900660548019042a268c17e401986c2101c11780190c9a195c05483610b5242240ce876d0b920c842c6824c8043013c052809d0b4e2a0a00cc22f06c60d8400c8021014a23fc2034021845e006432886f7013e23341b180a91cae002c1b084d7004245fc53080df080e422426084b109c623f45408319088e293c50e40df813e0d8c1b084e500ca0172010c22f0032194437b84d7015203a41b1809f00160d84188828909ca133403284be803308bc1b080190d0e101a00cc09f119a0d8c0548e570016079c18a8313045e186c30a8361003202942c285a70592215c5ec805106590066054809f119a0d8c72b800b03ce0c5411786150626289c010801905922f642c5858114fa000c18883610962395c50f84d9099900860548313062a3dcc1888317013e23341b18e57045e186c30a800b06c2215c0878021088e037c27185812075043e0f0845f021e0b1433c424d8c360ffc41c824d0c5d0bf60cc820b063e416208fc09f0a7225043d18c9081530bf4117800b06c623340548653033a0b5418b81b9228a11c2054c2fd045e002c1b188cd06c20b541b3831501521bdc343811f080d0d9e0dc91450a4e297a054c22f06c223341b182d506ce194432786f3013e18c400583150622000c2318407082607140e58d7109ae0a2426680a888c71944831907511fe261414484f086cf002c25086f885fb0d8c1b082fd06ce101a17ec8cd028a0c4c117800b05fa1bdc32681e685fb0c8417e822f0ca61be217ec321063e0c64189822f00160d8c466836103ce298432886c322fe104c29881cb09ae12c426642df95ea2f045dd8bbd23be118a129c7a11785047e08f8412845f0bf41898229072e08b418b8311062a1324129822f00160d8c466836109d2104c2d585f5023e094416f83af14490b7e2938eed1bd63d0c7a28dab02aa3cfa08fca1f05be24dc091811f039633b2245c57f0b12135482342fd919a0d84116800b0992079c12883af044a094c27485ab0bea17142e380ad08e21b9c17e447188da13ba1bac28911fa122a17ec48d05c3159c3cb422d919a094c0a286f30dee1ad4129822f00160d8c4668361068a027c83186cb057218a435386a30826072c2d5906309d2027c11686eb09222f748bf8a810966136400b8019022e16241698797024624da116c1b90b92418c26b822d22fe2a0447e8671143a04a48ad422d89ae027c200822d075e10bc17083750e9a456c5588dae85c3135c04f806516ae0e5c220847110d221ac7d7883d1f2a0bf417085011cbe2d1c49388a8828b027c2d5814484a708bc1b08406845f08bc0058363119a027c15485a904a601941fd9075028a086c3d182ef144603a406888a3169d13961b089d48507019415491a884a708bc154809f06c623341b08253176628d45de80d107f62a740c99063178213944ea4253801608bc2d4809f04a608b41b188cd06c20fec27a86f70bfa1b2c40a86a7028a45fc530821b050609dc0748a730e9a2a048dd8d9889eb0fec00585a9045a0d8c466836109ea47ec18b83110a16408c052450b896229f43468767042215b227ac09f028a2332129c22f00160d8c466836109ea094a264c09f0991094e1fd82528a0f200c4028cec84a7) (q (ReplayFast.packedGroup 6 0x12408c871f0dd617fc18940638016027c77a80391aa200ec7a6814720c602e201dc00b1dea00e46a8803b05ce002c7ac80391aa23c7c0318def026e04f414488ce80c7002c13d86370cbe1b4c41688bb0cfa12dc7a9403b80163bd401c8d51013e046401d8ed9001a3c7c4d3871f04e6203c17281ba8077002c77a80391aa2027c01d8a431b6500ee00582a51ea613dc8318a950016235c1e087411ebd00e60058049023200e413c827504fa3c7c76c8f590c420bd416586eb1b663d4c7af8f4d09ee190421440398016012401c8063095a00ec7a680d714923d6206bc09f20c634b201dc00b09723d4a01cc00b007a00ec01c8f4d1db2389c32c924c80c7002c0318049023202143e788bb01ae3d64149897f05fe3d3476c86350d6e0f0c7af40d78016046403180850f9a211c3e7889f0092027c7a9853f01ae23543268f4d09ee36cc40182f506a23c7a06bc0f520c6035a07ac0490d1a0a0c5dd40d780163b6408c8063010a1f2440c87c71f6e079c06b80f50c6227ba0f3c00b00921bd47ae8bfd0cc2101c1e8826081eb002c76c811900c602143e48819013e1c7c06b80e503762f747a640d78016046403180850f9a211c0248f1f134e03d47ae848f0586436c0f383548093002c04f811904e20dac78f83031db21c7c06b8f590d161a445f88f531e9a191402482dd1aa212e418a81391bde01844a9823b0f8e0e7c7db82971dea096c1e88bfd103d0c560058e9485bb002c1b5830305b9035e005836b06061c7c521800b0cea0c546f7836b06061c7c4d380b71e3e027c6a882ad01ae0ca47ae83731e9a03ce02b80f281af002c18a8def00c20c0c76c82710232035c7a9431580160dac18182f70e3d0c4e6f7813d1d290c460058a4286070a8c55342fd86aa1f2c4a942f782723a52173c1471d290b76521871e850f0a1c36542bd80160dc214fc00b22dd0a6e08f8c9684cf002c74940078016001a12bc00b140d093e00586ae848f0644800422f854a1c0a101c6430f2d07ce006912281b31a647e140d585422a62020c04101a9028e15580a281af00ec55440d180ca1e8c5a98a93252205e2029c00d01ae038c04f800b01a2152c029871f0486379c3928a3a80a7036404f80530c4a090c41488250e061d9c39383ff17fa395a029c0d901a2152c06b80e3001607cc284855100a61cfc343870280a705cc02b804b0e32014c00b85a90016355c101840909561d3c93c41f381b203442a580e3013e16a43538de70d96080c3a7918681b303442a580d7013e002c18289a7201e090c6f381f281a3035c04f802f00160364121881501a2194428886a7060a087e80790450669034604f80d90486035c00580d1060a07cc8318de683e7087c04f91ff03e6002c204839907360f648a29088843f027c3e240d1813e036412180d701c616a4154800b0d4e1b2c327918723fe1d3c54a820314760344133821f01a62ce43d18b52843f36541d38d7681a3027c54a80e300161e4c106841501a20e8a106c0ef0311080e005820302e5036606b800b134e1c7c0b9805301b105ce05b809f01e5036606b824700161024412800b0e3e142404f85a901b203bc381855107fe1ea43b283dd123d036600582d50e3d035e2d4800b01b21d2c46580d70eea1ff42db88230e8e1db43a783ff17fa003437d824f05ba0cbc0b940d785361a3c80180d682e71b5420a40d78b521a3c06c829b07fa08343b6828b04e21d2c071809f0eba00bc00587fb04ae1cc431d801b02e61a5c74080d70d4e274c15e86c9043e18d420a8a9501a208bc6cc8da906921c1c4ec829f0d4236d214fc66106be404206bc0d7119d083606c809f0ac6195c365870282e7027c2d4800b02e60dac14f8747123105ce465814b02e6272c46741738ca616dc365868f1171016e2cf85e7001626b401b9147071e0e3402d820d229619b40b942d78aee1442169c8150d96156c1a642c9801a1c0a163c6210e050b1613f82731a65098e1318ede858720a418b871e857b36c45148f1c851b361472e8e748513231c37e42639df609cc793425180960ab2126c6cd0a4908be6ce8da7074a35d20edc1db03b22b4a0edc1db15cd08b65a8806519350846032834b15f22bdc57e8afb0bc202c20e7c57f039e159a0f3c065068e1e920e4c71b1469067664880651691006629c801882e7079c4678569061223b20aac00d0dfd051606785e31056442c23e8172821f41f42ac40bd869e0d941ce40b5851a46ea049c16720c6105450d82a914d6024c1318357132622ac3e180111fde295a049ca5d20c610541548a6b0b2a286c38e80928153418c50d875d14ba10542ca871d126e024e20a85410ee617940ec809f0dca2994533802184b20c0a00cc5e3019e18f423b8161110e18fa006c361119a02f400686f705ee194c11683b1124216dc00583630032027c1f683ef0e2e1bac26b85b307ca00842258f4b1a961d7c36d40218dd602d4283401986c2233405e86eb001a1bdc17b84d7124216dc0058363078635546db8f571e9e027c4a1400d801a00841b088cd017a00642aa83ed0152003200cc09321b60062049c00d07da233405e836104a2008418b819c801b0084188831506260c5c1b088cd017a0d8c049810f058e32fc10d800c821f008405e8361119a15541b1809f24721bac2d9800b24ce120c1f783c316ae) (ReplayFast.packedGroup 6 0x2a72022c2c90d8a00bc0f685a90eda150c00690eb00020164154804520c6379c30f819b074e13a40424045859200bc0f685a90eda000402c82a907fe418c36285430e2e0034875806709da379c3858045074e0d0c031804b034a119438091af06090116054808509e6275417d8bc1153a2ef432d8bb680030034347870300b200341fe80010596014c2d4868f01c600bc0f6876d20c60624276831107420b9a000c0530b52027c347827100b2038c017875d01be00041d08045024609440f6876d024a418c2764125862618e48378821103222ec42083932022079413e834706660bfa000c68f07e6014c2d4809f00b200bc00080a9048209440f6876d134a0492128c00d070a0c8437d83bd06520942092c0e3005e1b141328ef705fa04ac0968125063e0e548aa83a48483269410d83148003037c02985a90d1e09c402c800d01c600bc08c870306a2453433289a503da1afc42182830eda3f04000822b0b5e08ec14a839481bf1a3c00690eb00b20aa407189a5068a048c06f822fa0c605c206fc09f00ca1e8c06f828882470aa4071841720c603440b840ad87b60dec137405980b200341178059001a209402c8053001a02b409183a30e0508460408426810b027c22284f30109048e02c8053005e0b0431d8687059102b62d4805900a6003409182e9139e02b2091c37907461db202cc0530d8a418c06a80530602003402c80ef015b0f040544059815a491c02c805300ce2f9438c83010552038c091821101a205c417e842b07760c5a108c00506be0c0c14b817109ee0bba091c5a9001a105c1d480a902460c0c0f3821102e102b6029806717ca16a41758301005e07b400682a90eba09c4347824107fa0fcc3b6818905160edc05682e5082e112408980a885cb149c236836906ce0d841728637145902b605685f4885f0bc4906833c84cb117c4d6826505f5054e0a98038800f2484003400b80162a6a146c00b051910b600589f283bb002c0ee442b801610ca204c00b081110a6005848e884f002c2b641f7801607da20fc00b13fd026e005809a87a7002c1e9426d801609b200fc00b003d02b600580ac882b002c46c41578016055a200c00b0d910fa600586c685f7002c17d430780160c1a1f2c00b09fd0f7600584dc8367002c0d94037801600da1e5c00b0f6d0ef600583bc8783002c46943a78016230a1cac00b07290e96005891a846b002c11a43a380160f2a1bcc00b06f10ace00582b2873f002c5ff439d801616921cdc00b119d0e660058a16871f002c3bc438d8016107a023c00b008d0e16005871e8707002c8ee437780164512182c00b06090dd60058a2486e7002c66f4371801636da1b5c00b1ead0da60058f4086cf002c7764363801636b21b0c00b1e790d7e0058d4a86af002c784435580163c621a9c00b1e910d360058dec8697002c790434980163a5a1a3c00b1e710d160058e0a865b002c7694325801638f2191c00b1a4d0c8600589a6863f002c6bb431b8016331218cc00b1c550c5e0058e20862b002c6fe431380163cd2188c00b1c2d0c2e0058f3e8607002c68242ff80163cc217ec00b1c450bde0058cbc85eb002c66c42ed801610aa173c00b1e290b960058d4885bb002c77242cb80163b22161c00b1e350a5e0058cec8527002c6c2428980163b52141c00b1c4909f60058eea84c3002c728425b801639d211dc00b1c1d08860058d1283f7002c6cf41e7801634f20e9c00b085d06fe0058426830b002c7854175801634e20aac00b1b9d054e00582ed1b5d03fe00581e108be10b207ac00b1d2103b62d581d281af2774032896c8003197c7e08fff000241ba05cc77708fd02a605484bb055205d2054c4bb0f4e436c05440ab801620c2042ca350e562bd2039c6e702a9018e10d90a5014901263d38afe808732345328b8d19061a6c5604039801601240218f5d0072018c373816680c7012401c80650f46288c1548d2480bf002c02f4061801602cc076805f80aa0cbc4d340498016003478f8f53025636cc0928def025a354404f9154808700341bb403f843a100201ec71105d100ee324822a8073002c01c800d1e3d00e6005803b1aa2018c7a6803f007a11cc01c8227009204641a280431bde052c030805f0dfe0ccc1948f431e1e269c2378221015e1c441a985bb1086054c3d9405f8016354403083451e9a3d4c25c803d1eb2135c37e828512a60ccc19486e70f8e3d0c7878bcd0fb602bc17e844d01fd010e0058345007600e417b8042807f002c01c807300be005c01d8d5100c63d3401e8049013e04647a984b9007e3c7c0a587030dfe418c5fe917d0f52389c042827f1db20ccc77e81bf1d7a3d0c7af83af08de1534213921518e1021604287cd108e0d4201fc00b0c4200ec6a880631e9a3d4c25c803900e637bc02f8473013e04648318bfd22fa1ea47138db309ee02ac54a853f0852227444d8607086e00fa031c00d0e06027c05c80570c96018a05cc03b007200340214063a0c62f72021c00b119e0c9c0a5403b801a002c01d8039044e027c08c8f530dfa19a48c182991e9a0f441888db30e3e233c27b8043009e061439182a5064a0c9c160851103f60e7c1c18def0e0a054c1858f368077002c01c83291486233a01cc00b1dea00e46a88a430016027c77a80391aa200ec7a6918300c63d6478f827b0cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x27c02c8043189a17e43ab808c8247033c23b847d110e49fa05fc2a9008e016459d809f0dca2cd459b9063167202fc085c5fd039a15fc2fd86cd126102fe04f8b3520c62ce42ed86e5166e14dc24e82a9167602fc41d920b0a0a037e92986750c424b6a05fc5db166e2b9c50d88490436039c0588b1d11ce01d61f8804880bb0fdc024404780ba02fc0ec809f0bca1b9402382a900b21dcc03a8c971922137c29b8091045a223c04980730d6a25d2048c53709be15042c9847d04b2121a03ad06300ea02fc02e877303b2027c02380590122313454a82b506b902462f286e5055213a400a8541124e228445582591012313c80b81b1012501d605f805d0ee607642f286e5008e0aa402c80df00ea13a400a85410e3a249c45088ab1f2a107412c87c311ea2424561911921961e1404880930cea1ad416340758dca027c54a8c8d0e3a17b403a837e81bf02fc02e877303b2027c2f2804700b2167c2f3888f1f8e024c03986b5254e220438b87851216201c12e901722322b0205fc6e5013e011c154805916762cd459b80bf163a037c2f3888f1f8e024c543807f0c121fcc448829d01df03dc22840df96761d1441d8b39121a0ee4450819311222a1c210829c817f011c3728b37013e2cd41548b3b00b20ad435d90630d9a26dc55a40a582ba395a03ec309131a18b4190405d80b201f415e8a190552121402e8b25014a2ae403f8b250552027c3728c6d18de033c0998b70814b016410a809f0dca31b46378fb5019e14d4638405d857a0172041c09f192101f615e805900ba042c63785ed164a0aa42428217111e2ff47028ab510022ae4620807582da064c3a284ae80bb0aa43d38484808f1e9c1548065008e1b945a64047808e016486d848500ca1dcc24e8a210a76027c0398b490d6a137c02e889320b60a7436680f708d60f5a02ec5e11112131c27e878508f611f438b91ff16a1011e10b8047087a1212023c06503622c845fe806507a20164548859b0ee6042c5a68217223e3ed45a48b510276056402e8075008e00e203ac6b50739017626f80590a6e11f456587170a0a42f40da80c30d6a0e44203405980ba0aa402c87a70ce1017602e805900ca2d1202ec7a300b3017455f805917162ccc4e4800d00ea322c154846b21b61b9c87f83971ac219c463586150b8e471c0e78c8680eb027c6418059171603a405f8b3300ba0eac53180cf0bca1e843b88c89000201d463581d922061ffc1fc825902c6029417b40758002027c64183ab14c62afc59989c908be07841f78c4b00ea321c3f88dc1030605f42c6862e80eb064c00080cf07f2058c2f5405d80b22e2c0bb8c8b0f42014c644405980ba287402c8c890552322c3b885a9166607542f885e500022ff47bd8abf10ee418c64180bf190e137c2a083bf1162115422987ff189631ac7e8872880bb016464481f5023201f4000405986fa1d7402c8b330dca027c5fe80bf190608cc53140598ce22afc599845720c6321a029c3fb00010126024806500a61e845e185a900b2027c0e48bbd146a020c0d585ef00ea17d4831821b0b8e2f042a0816d00ba055c5df84df0a72031c0eb816b05f62eda02ec065146a2eec02e8144818f05b43ff81e8814705b40a2405d813e0172041c04900ca016404f80831776072454e805301462d640ea8065013e2ef43d08bc320c62f0486483fb1755028e0248065153a014c10a807481070124032805304a60124032809f177a2a7402c8a3520ea055c10a8bbf04662d6202cc09f009201940298bbd00ea012403280831782014c3b887870bde085c10c805916b22a740ea8597077e36f422091e3018e2eac042c38106e9020e2f3805880eb1e8483a8bc280b3014c02480652112094a029c04900ca014c5dd809f177a2f141548bc30dca2efc02c81c90a6a418c5e04059809201945e280531776027c5de86e5177e14dc1548bfd153a418c5e082df02da18841e34053813e01240328bc500ca0aa45e190a50dca41145df8bc123be165402c805300c71ad4039405980ca41145e08bfd11662a745188b5880a701945de84df039228d4119853916b2443410a816d1539012657a91a915ea0aa402440458586079c25c8354802704e412b4001813e011433f86870d1a0164006802f00020e1418286f10d4e214431d85110b52014c0019089135a171c3b390b102b6162c2558013004601d42128340800301140008059001a020c34690630146021403280e300c605c45fe8b6307aa02ac1fa91ca80c70d14188831b04fe09cc181823b043a0fd403140a3937208347b3408580ca1a3406180e317762ef483182071781020e000808305522752041c083008a0aa4051808505dd028e34682a91555021602280830d1a000404283d50fbe02a2042c2a901c6105c83180ef01a1020e0298045166a020c2d8868d1666000457a82a901460f54070808481471f7c5fe8166810b29642fe4083808a1a34599800115ea19fc3438059001a0aa40178a870106014c0428321058218ec288854701be012c3b58a450145037e3b38426810b1a345998af5150e020c00686f1010a1f7c00281670a6e1812042c42f00c7012c59f404580a60b24362802f03da000402c800d0552038c2d4876d0e2e011420b8bfd02461c048449063134a0ffc1a2831105061b8c2e480d1050207dc5e08af51626) (ReplayFast.packedGroup 6 0x24c3788531021a036c02382090372024c37885c501b614c40238209021a086c3708e090c8e0a8c34a83fb01d1021604986f10a62043405480030c8e1bdc04f86cb20f215f42fa80851cae0282075c1e706460b340ba40df96ae1e841e9404781d6024c37880db01be17cc2e283a9008d03ae06f80930de217143708e090c8e03ac1fb83fb0d2903ae06f809300061bc42e286f704d203a637080930de2382432380010d2902861e08304810b024c15580930de214c404f915501b604f42e2852d0952382437b80a1009e021206fc5f50afa03a495781b881b717f42fd857d1299035e11382250161028e29e80a2817f493400d82551dfa0ebc0d08197075902c669182ad0091029e053838b056e100a053c73b078a08ac0af4097887e1c02049c6e9001a1c02046cab50106009a042c0030609020e17187a1167a2b240c8906480fb025c02c400b8016018626b805880b72cac0328c6e808f48c410d4043a0ae0162018c1e108b60e04176400f808e23842e3800e804f018403e8a6b0062121459d81d90086009c5c9808300b61bbc91280db18a60aec0ce408380c22cec03e8a6b004e2e4c119809f0339009e0308b3b0bca01f45358031090a010c02391f520ae016c0ce853909be033c013407d80c201f45fe8ac680fb018459d804300fa11041078b930fb2021203ec03100c22cec06b8043090a01f410c8ac7072e020c01c878323ee0216831822c81070184021820f172606440188b3b090a194432791ff098a08b203ec04300c24294008406180861b9402d809f033a137c018848500ca499c590844300c22a443b985e100fa02a41078af120c608b42a0843480fb00c424280650086499c59084430dca016c04f819d0a7215cc578846b0615018603280430062121404f86e517fa067402d8177015215cc578405b969a019464b404380862d5c59d85e5006212140ec8773013e067407483ab192e059c08f83730edd010e018848516ae327c5c9845317262cec0218a6b17fa418c56387d90459010e04f819d172600c42428b3b03b2046480b823303721ffc64b85c51f5e4a6c872403180c2010c59d809f1922178c0188b9301d2325c5348a6b00fa238402c80b1045a167c067845f04622b1c2cd807f084611ec2af81611066137c86d829b03ae03ac02d407d80862cec04f8c9100622e4c0748c9709be436c5348a6b0536117c1188ac70b8e179c17d8c9b02da075a018c0431676027c64890db193e07d40188a6b20c606e464d85c50466150464b86e9000642ec296837700b2126c22c85930286314a018c0431676075404f8c9121b6327c5fe9063158e21dc64d80bf192e05b42cb80a700b223843b887d91b7a00c42208c2d010a314a03ac6e70ef6498c3768461135a023403e823480c301d403290db193e0184041800d013e3244049816714d22e4c73d8f2d04322b1c05fc5ef00ca1e3c3c49063077e326a049c07500ca027c648800d00c2436c64f8119019e02fc2988c9701262e4c22f833f135a395c6d2878f1b4102fe03a8065013e3244067800d0106018486d8c9f01ee02fc5c981d51f621e3c79640bf81ee01d4032809f1922003404190db193e117c1188115158e325c05f84df112214a43c78f24817f033c3f18887026a3ee48b98ccd00b203dc03d847b0b4e10645ec409388ee2652041c07500ca020c03a806521b6327c3b880610bde13ac0498b9303aa418c64d8541017e2ff443b8ac7192e06441df81eb0b2e1e3440687bf0a42420a05fca6b03722ac491d829a812713ac030807500ca29a40498ab10a72406c64b406180ea019405f8b9303aa027c648806121b6327c2f185ef00ca00343748c9709be1dc47e882f521e502fe04f806114d2395c03a80651922034c00681fa80c3027c03a80650dd2325c4d686cd21b6327c648806114d22e4c05f853700b21dc40188c5308b20ddc47040bf801a0b0a030c07500ca32443748c970dc600344d686cd01ae29ac067853902622e4c0f0845f01fe00dc3be85450c5a0c841cd8061131e084a046c6ed08c211741b740759676010e03290db127900468318010804f440c319807280231b9404f80bf0552011c02c8027008602a410d808d03aa004464b8c8d192a10e40718927114e220c46f805c802302a404f86b3055200441168a9501ce04bc628808100e90046054853b013e0aa40918c9101ce313400887570e3a31b4295877306da01ca046c6e5013e0aa404640438dca027c05f82a9008e01645fe80150a82010c5c98b8d171e206c54b85ed093a037c2ac81d9114207fc462404397fa027c15481d50086037c64884571581037e5fe82a9014e05b45638537093a1c7449c80df2415029e23e85370b2623941e380d30c41010e372809f191a373456140278dca027c05f82a9008e01640218bfd0bfa00542bf85fb0b8e1e5c3cc86cd0882029c01387d91585009e5fe809f01da009c56040ed8bfa15fc2fd85c70f2e1b345fe82a9021637540b68ac6814f2e4c5c68b8f066e494a021c6e5013e02fc154804700b2010c046cb93171a1f745c785351721010e05486e5013e02fc154805903aa010c64b8c8d014e3252021c0a9017e027c35982a900b2010c64d81231921010e02c849d017e02a40ea809f0d66011c073869b008604bc30c863d024601ec0c7816101da088a021c0a90dca)) (q (ReplayFast.packedGroup 6 0x56400c8b7d042a05fa103cb2d00ca31c20ffc2a902fa07fc3d18b2483ff05d40ff806518e21fc410385e502c200140f482a902b206747da813b03ce030c0cd843b07de149a103c105020e16820ffc1ff000a2c940f48159033a05b42ef8541055205f42f7809f00061dc483a81a100b6079c26f815f03b622c40dd88a10cde0182100c2bf01810666044808f0332042408a41ff85521e8c0be41fba0ea009a0fbc1bb0cfe0f320d2c1a5039907be15481198f4e009a04ec1190139045e08c811683d704644c041518232086a054c151015105360a680a8829f053c0544099813202a203ec07d015107a631080a8827304e40544147828e02a2086c10d0151042608480a883cf085c05441e586b602a2045c08b015104de09b80a8820f041c0544103820602a2070c0e10151039607280a8828305040544089811202a2047c08f0151041608280a8827b04f4054404185b20102048c5dd0121059e23e825e824b187c0b3411b8b26046a087c5e3021d048e2f1812280eb003403a40bd824a02f2003c0070519078615382ea80df01bc18241df8f4e324a0ebc4ad0921074e2568496839f12b4249405989b201620e6c4d300b10726348805883771a3402c4099813201620dcc68100b106de3448058836b1a1402c41b1899601620d6c4d100b1069e2528058834b128c02c41a38b5a01620d0cc6d00ca2ca20cecab900ca2a120cdcad916f9065e56180651519064e64980651695063e4368ac8830b31540328b2282fb31d40328b3082eb26f4032895082e7019410041678c4a09120b1c4530dbd057e29b83c682bb009c3d080de810b0194042415b80ca05e45188ac8812b0254054415997fa02a20a5c1ab00ca3fbc55a413b829602a2094cd110e6a04a46c1410f819e043c93f41318b3e01fc29c84df0cea03cc44a87e7111642b428184e70d9a0a4206ac219015100a605c862c80270b040094023809e008c01482a111ae035492682b70baa0682079c7f70ed2425c0d640eb893a07ba050c0a10e01032e006925c816f1bc411e40b387de0002053c26307ce1f4204dc98f0d8a0c82008c001060a0044190809b00ce2d8c1fd83f907de012482580a5874e133c055409b85aa0c1203cc5b90c760b5a008c3050642026c01380a500f202e405387a70021029e19086f100260c14348860f0092089c3a18137015501e619083050136029437886470026030c5ab8bfd0756027c8318287201e2ad407280e101260164340869111c2169c85285c30b8e172409c81410e860cf424584d50c1e04ec25280a700f1024e013859516ae024a052c02701861c043738b5717fa0eac04f9063201e2ad42ca80a501260162052d2e72149026e009830506420004052805911fe1a344fc85ad013616e4426409b8136035a052c305064212b4052868f0de2012405980b7044e02aa05bc3210de219fc3238001002616e411e863b0a2215dc2a383ef043a0cf419d810908d902ce000804b239229da052c321060a12b419a800b0137050483a401388520c14190861d0c5218940ae86bf0f52029404d8701099e004c19e40a586420c1431286290c3a029435f409b8642026c214830510de45542b886c08137189430e862906420014316409795c601945bb4087870a0c8404b809b016e021c0db409780f60012043c141049d017e0d28811080d01166208065163500d641384f8800b00340028035043e00140058791006a002c04f864700be0164432804501d60e6404b84b9059a0cb202fc00500be00d40059063013e1f145fe92a50de2191c3d48719214a419c36582b902720124353840901560cfc1ec84ce80bf0b540024035806a02a401c8005083e02cc065877f0e1e09b404d805700be04b41aa834b010e0c9c43880ab13820b72065c005006a02a420f80b30efe0fa201ac09f0dfe00140658321006a0ca405580f320ce0122079c0b701e5032e01a80050196183437540cb8016419c38840358072001402c803500aa3f7402282d102e6025c0ba403580b2001404d83e9019612f401a83e48197026c01c81310089025e1ab84b90309001604b839b139e001204bc09f012e05641828653000a0f74121906317fa235406580590d1a1a44186873707620b4c2008a028197077402280cb09720a5c167817481970d8c1678356812f05641828653012e002c0ac83050a1a2384065415982b200147df814a82b3191c353809f0d950016054800502b20b0c09481fa82b304b40938276800b079c002812b052d055e04f88d48293053424480a8828b0cac18241438292127c0544007800e095a09dc581034e0be201fc407007e00240e28365096904d60cc811482630fa416d84b9065904961ef834e823f0c941408266822b067c0ef410b8b4e016207fc8e100b1010608e81bb0c8a2064020884100ca292a076c7b107b903a654580651581037e5a780651931036e55a854115862ae42f684df03450286155840681271e8459e8ac9128205e40b6847d250d02160138ab50f42011e59e8ac90146250201dc7a1004d000e001800d0aa1000e04286bf01261bc4298810d0006036c0238209013e382483186f70dca0284182826b01d217142e385c90dc2086c183862d0076074c204846d0ece0fc4179403b8076226423683890002037c01340e981261bc429880db021a011c10481b88143) (ReplayFast.packedGroup 6 0x12c072808903ce003483a842d0c56042408a814f0116066420340bf8062079c031804b001a05341cd83850152092441c84a68113012c0f3810301c200340a640638062079c0fd800d0062079c0318109029d021608585fc80c71e8401881e700c604240a640638eba00c40f38137033e012c17880e501c200640318033044e032c0c5406381160224203404b83ce0014031800d01da04240a687a9009604542c085fc80c7079c88f403788be00da018c4e90062009c031809f001a00ac042831d007902160328019010a027c006802b063a1e8462a4085813e003401585e5000601943d0831d1932077c06785390b3a179c07f911900fe12743fc88830262130a031c015004e027c032871d00c603342c8833915820dc435c82b90071018e00a8541013e1acc013800300ca021400781d90ee6471c56081970f4214e406787ab00c62b22042c00d08be26b42b2809b010a03fa05dc6130c2e007a042c09f001a00ac23c809f010900ae015801d23420f7201ec7a1031d00c601883f9009200f43b3800d07f201241e183a6813b26b40074047801a06ec06b8054807b000c03280a3007a06ec29d85a2807b003400285a90eda035c0f6821100a900c62d4809f07f207ac07f81bb0bce00c44fa81cd13060b22018c1eb01fe170c0dd85a90ec600f404e801d00a900661f78019004e0fb403292670006027c2f287a1159232640c9859d019e00c407f804700fe0054211847b160500c61f6806524ce009c3d08ac90b8e179c0188015238e003a057c095004502b62a485cb0b9e080401940a380a6000405189d1032e16a404f8c8d00aa418c2fe8c9503ce37345c740a380a6065c4e885a9013e323402a80a300fe32543f885e70e66060c1fc883303d6125421380050d8901f6029819713a207d40a88fb5013e015464a80a319190156000800d0b5206ec38187010d421b8c2dc876d13ea015431d406b81ea01ac03e812d015101a683a8068811b07a4086814c80d303d401385fb013e000c2fe85c70afe042c3d387a10f72077c29b8c9880bf268459a40558ca2073201ec1a7148a0162011c049000f017c003825b04f20982003c22104e2008c0038055007a0c8418286f100ce3ed42fe84130bf641d42bf858122aa171c2e480270f4e1e5c105808c807b09c402a804f007a24840a480690bfa104c45b81ac807b0154326827113d217f483a8aa50359008e011803d044101ae6748d11015204ac68c403d804609c402a805f00d600f40568e4d1afe049c05440ad84e2015402f802300d600f413c807d825202a2035c3b500d609d413c8e3880d7017c2028e4c8047017c1e58055054a1c8c0278271007a1934011895f015e01ac0d8814900d2129c05d883920ea081405f807d0ba6045c197852c80d7013c05681c100d622da057c7230ed6074410240ad854a013c3268667154a1d941fd806d948a22da011c055009e1fb4138803d0c9a0524253802304961bfa02fc05504e2017c0578299009e01b415280ad07c20fb4088809d007a0c9c0a640af815e017c1388327066202b4088405f80aa017c06080af05320f6c1f081108183015402f82710cd20cc495483db0221017e193814900be0ca417886fe815f0f8c0a7405f80aa093c32386a7223e1b2a02ac25b023e09c402a80c5015e2484329805f000e0c9c240814280bf09c4175811107c20cc4060805e815f0364062805504e2031c1748111066602ba063c0c5018e0e6a06cc0c504e2001c063c3290df90316063825a80ab096c13883af015a037402787eb248e0152056c3af07b602b40624055875e096c13880550736031c1ed89ad081d015613883af04b6015412a861301b202b406ec0dd050a0c3a056c6170c2602b206ece5904f2346a06cc25b04e2106c063c26104f6099a060c2270602050c036804f0566105406e85d1018200cc0f180c680bf044419881550222096c02f82210242053a02fc29904ce0a0414c806d0666001c113805f021e0d2406c80f4821f38dc057c9210df9017e0038305009e235c02f810f1b01017e05783490cba1e1c236813500be0452088c38d037e003a087c11d0299031e04e814c80b706d40d2404580a2073a00cc1e702124822007d0630006016c04f81a1008a14e426f800f02fa006410387a3164a028c08780cf021611ec00680c7112204440dd803a82231c0412681cc808b000c02d809f0342137c007817d0ee217bc00c87a3001a2c942f19063040e15042cb816d02be042c2fe81e70336076c0c88dbd12d6096442f87f5114206bc4c9807b03fe009a007d06302d205fc0f3801903560aa40888027013e000c00781a100b617f4022840d021505fe00c81ab05520444013819b0e3a05fc3d38b2482ff28c400c41758e760c620b4c2a9004e00640d5816902fe05d4088899311561f0c7f7818d008a11a402441758b3e179c0ba817f08d60e5c0e392a703e505fe0b482a9003206ac0cd81511f6a019400c81ab02222004301416983de2c9200cc09f034205a400c817d0552009c05c807320c648cc103871d06d5006604f81a1003205a60ce81590a72000c02d4019834200643c3816908da149c67180030ee2016c3d1817e82d313a40ce4019833a1e8c04f80030ee2068402d8019040e15040bf846502d105fe0ce8b250bc605640cd81db046d00660ce8b2502ea))) (q (q (ReplayFast.packedGroup 6 0x10a033c15700ae0e1403381d7039101960ab8385060a0186178832b022604ea02fc65125d101760d483ff0b1e1d8c05e40598642403c18240418082008a029c495039e19542f3859f1f6a109c2ae81c303d5012e01387a116ae00aa023c0370a7200f2003c00700bd011600384468083001c41b403f800e255a01ec007166d00ee0038b1c8073001c5a94037800e2cd2019c007167100c60038a868057001c59e4029800e2562012c00712a9008e0038ae6803300dc00740158216167c0e94007813e418c00a800700021cea00ac0230032001c071802500520dc40678159002900a6003806500021d6a012c0070326000401d40238032001c07180650552009c3ad873b06e2008c0ac80cf152a05dc3f44023800e0aa439d80e3002b06241cf80148033001c0718065003206240b880150046009c39081748047001c0004015800e000400a401981860564001800701c613a400c8dd900430004013401980ca2b6c34f8c94800f027c00380210672033400280190526072c0a84007813e001a00bc02900e5001e01280210032019400381511582000c0188ac2800f001c010800d07f60fdc1f680490056042c07f90630bfa171c0e281cb002e06e40db8023072e00cc3dc83650f2a00d631686fe806709245f283af0c4e122c10140238042001c00683fb07ee0fb4085804920c617f40e58017036e06e407f85c70056008c1248be5075e189c2458715005b18b44f54023800e042c00683f707da01241fd90630bfa072c00b80ff0b8602ac01f915f05f1005e030805917ca0eca003c00d0046179c2cf8021003200b401191e70b3e179c2e680070042006404f8495227e243c03583f702a1001e01080230bce167c00c8049001a001c0a883cf0302173404f8495002e092448783ed014900b60c081510bed008e0128021003201940118a971722000c04f8b8f171a033c099808100b9008e01680270066012433b802101020064032809f00721c7414780230a76039c7cf8c4d10fa1ca493380350ae900e604f800300ca2a540978c948067009401083f7013e000c0328ac501d2048c0cb402d87f20124016809f006500b6010808100ca04bc0164033804a01940298ac0805b000c03e40258042009400c81ab02a20194001802d014600c629c80f4805b009401080190356054400180cf00ca03d4016853903aa2e3a016c02703563ed47c88014804b008400c81ab02a20214010801900ca027c011869b1719008e032800300710086831802301aa009400a8027013e0064032871d00422e3451880e88043008401180d5004a00542a08027013e1acc01680330bda006403284df007a264c45088ab02d61f0c007814b0e52315404b81d5006100f60108025004e008c06a803c8043008c06a8025002a15040138595013e1acc019801900ca436c00781db0ee61c744cd8021158100c62a089930ee22c52012c025008e0094011814702820f7402a8023028e0504018839b055e027c1c2802d131e0f7403d80330a3e035400c8065004e00544d681db008a266c06d87a108820e5c56440318d6a01ec04f86b3006617b401180d5003200c401380150a821c7402284df0082003c3b9816b125d0106013807b0046035400c806521b6020a018c023028e05041ee802500a900b6012810b013e008c06a8019000a051c0a0809901da00b402a8030805b179c0c38087060a1a9c4174025813e00cc01180d50032019401280050bca01ec0a0802d171a03a402281d50322166c2cf85e7121e43f40b091e70b9a1252016c0d30a6e09da012c02d04e2008c06a80410d7e1b142f280250de2012c03cc2a908ce101a025d063013e00cc01180d50032019403c867f2112171c2e4804b001e076c92f808909be14dc0488373158a2e440b18c9c811301945c680e9152a00d43ec402580821b1435f81e9005a008c06a8271004a006483187010dce1b8c4f280790b721d244754025804a007445b80d680f3009c00a87a10e3a056a020c1e9085a00b413880230e0627a437f86dd00c60e140a0804080c7263c55285112112171c092404186420ca4055402d8032019402481e5131a010406183eb00c600b4190800f03b60abc3b991030ffe217420880730a4d018e02481e5131a004c01180410186027c01980d500320bc40089063002a009c03280930a6a273437381f0808301240f2898d047e0104831813b07d6003c182838507ba00cc24e802301aa00640a2832713520e5c1fc8027002a16642a081730db20b8a020c385013e00cc01180d5003201ec09e90631306011429b82c304ee0d34144835301920102025c38300f100ce01180d500ca00cc0018ac28073027c64640338066019400180a302b900ce01180d50552009c019819120c6237400a4033803201940018b8e8047008c88f80c31f6a006483a84130bfa17ec00a857f0216171c3dc80928047447c7da801900460014006907501da05340838105006217e404785c9006605ec0f183af036500c6013800500f6011400a80d30d721c7401c82b906e1008e0f480a900620264011404580ca2e3407481f9152900c60f480a900f6053407b808d223e3ed400c8031015e3ed40328045152a325429b80f4808b0194022804b0862420a025c065158208e40cb4045971e0e1c5c64031808a073c07280a8803300c40318019017e) (ReplayFast.packedGroup 5 0x1584000400f912211f42c9848680170aa43d1818b00a900263d182a90316015400287a3055201fc00480390002001e04f80050e661fc48ff83f90306001c0294009813e001400187a30552037c24e8193027e11d4071888507de1f0c03b8184800f027c496400580d2027c00381e7000a0aa406a906301a2038c3d180390012063c0c8800301be064c0c5805507f211f40fe8048801307bc0bc400783ce008c0038005809600140284007800e03540184007813e064400280590006418c01b803f005600f4019805502ce1e2c07840058012001c00240098026079c008800b001a001c004800f0172012c34783ef009201148e68d3b058a2712009c00b044a002400780b9131a187c31280630376012a008c00b0012003c2a380b900961a3c3a485a907de0be2005c00700160034380800d01621b9c19480110095002e0ab80070015003e00680070012001400780d70026279404d898f065202c2009c007001e0014009800a801f00240038005001a003c09c83dd003e1b8c33f868301aa01e4025400f801a003c21686f10e85003e00780150dce012a00ac007000a003400a866906820cf403086fe802b001c002800d0069003e0038005001a19fc343868f009200b4113822504520e3c3a1400981c600bc003800501aa002400780150002009c831809f159603440198031048e008a00ac01900b61c4c00a40098042079c06a80e3000e0014004802f002e1e9c01880230082167411783c8801f1b9c007875100ad005608480190086017a004c61f0c2600bc0048755020216fa004c0010095001e03880b3001a05041ee8071027a0004003801500de0e6c1ac804f03da002437885a910f10056038800d02820f74000800701760b0431d83fb00d6027402281e700aa422400185a9239a170c00e83f9116e012400d804f009a06a402e8ec303ee029a003c09f001a05041ee807100d6019c02a8003000e1e8c0c9853701bd0026009800d07ba07b4037833d2392013c05a8009015a3fd400a81bd00d901c602586e7027a0034038809524320282038c0d524ce101a035c00d0dce154c05b870080cf027c0ee829f03c2054a020c40b00810176205805c801f01d400740658816076a02fc071001d016e17d800e808b102c0224059a07e003a02bc79f001d014686d800e8087117c007401d948a3e9409d40158346016a009c00d0e02017c0ab8015002601547fb890103ad004e009804a802b08a483180588027010c138805f0552004c311801d07ba2a9402b80fe8027017c0ab801300a200543d782e080af143c2f38bdc80a3015c0288065072d010e02f80490e02418c0338bdd03a6)) (q (ReplayFast.packedGroup 3 0x3f40ca844f01d5001e0008003001200f4002869b001603bc0114001813e00240148025006e000c01e80050056003c07b80fd01f203ec0068023056200c4008807f0b36012c00085e1000e00cc23e815f01e2046c2a7816f02ca1b3c3084011801200fc009400f801200fc009809f001200540188003007a00dc26f8005008e0a7400780330022012a00ac009007e002c009c0550095002e04f8003001200f401b84df000a011c14e807f112a003c019859f0bce03ca004c1190f46000c00282a901be00240c7800b01ee03f415881788017027c00582a90f4600240c78193000a000c06f853909be0a7400780390023) (q (ReplayFast.packedGroup 1 0x1c07f90630b8e1764019854100a235843b980650fca008a003c09f00020aa40138599001200dc001803d000a0144933803b0e8a001c01881770046) (ReplayFast.packedGroup 0 0x13e00140018009008e00f401b84df0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31787 : (runProg 6 (evenMask 217) (s31787,get4 s31787 0) p31787).2 = 0 := by rfl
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z752,Z4684,Z752,Z752⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z5472 u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u49 Z2491 49),(R Z7181 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z160,Z3654,Z160,Z160⟩,⟨Z1002,Z4902,Z1002,Z1002⟩,⟨Z1754,Z5751,Z1754,Z1754⟩,⟨(R u120 Z2660 120),(R Z7341 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z323 u23 23),Z3868,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1140,(R Z5087 u78 78),Z1140,Z1140⟩,⟨Z1966,Z6749,Z1966,Z1966⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),Z7558,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨Z501,Z4220,Z501,Z501⟩,⟨Z1281,Z5260,Z1281,Z1281⟩,⟨(R u107 Z2230 107),(R Z6919 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4765 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z5600,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z7258 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z190,Z3707,Z190,Z190⟩,⟨(R u92 Z1029 92),Z4949,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u107 Z1815 107),Z5795,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),(R Z7373 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,(R Z4012 u96 96),Z359,Z359⟩,⟨(R u87 Z1183 87),(R Z5135 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2003,(R Z6777 u16 16),Z2003,Z2003⟩,⟨Z2962,(R Z7657 u30 30),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z554 107),Z4438,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1315,Z5302,Z1315,Z1315⟩,⟨(R u107 Z2270 107),Z6974,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R Z4803 u96 96),Z921,Z921⟩,⟨Z1572,(R Z5653 u96 96),Z1572,Z1572⟩,⟨(R u49 Z2530 49),(R Z7300 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨(R u87 Z1072 87),(R Z5013 u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1859,(R Z6037 u16 16),Z1859,Z1859⟩,⟨Z2770,Z7403,Z2770,Z2770⟩⟩,⟨⟨Z390,Z4112,Z390,Z390⟩,⟨(R u87 Z1199 87),(R Z5158 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6823 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2998 u126 126),(R Z7771 u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u92 Z599 92),Z4524,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1347 92),(R Z5376 u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2312 45),(R Z7037 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,Z4858,Z960,Z960⟩,⟨(R u87 Z1613 87),Z5690,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2588 49),(R Z7320 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3820,Z276,Z276⟩,⟨(R Z1121 u30 30),(R Z5060 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 Z1918 109),(R Z6586 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2819 120),Z7466,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z459,(R Z4158 u78 78),Z459,Z459⟩,⟨(R u120 (R u87 Z1234 87) 120),Z5219,(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2204,(R Z6871 u104 104),Z2204,Z2204⟩,⟨(R Z3076 u28 28),Z7801,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4586 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1391 92),Z5442,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7092,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R Z4733 u78 78),Z758,Z758⟩,⟨(R (R u92 Z1465 92) u96 96),Z5487,(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u49 Z2495 49),(R Z7186 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z172,Z3672,Z172,Z172⟩,⟨Z1016,(R Z4912 u78 78),Z1016,Z1016⟩,⟨Z1769,(R Z5758 u96 96),Z1769,Z1769⟩,⟨(R u120 Z2666 120),(R Z7350 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z334 87),Z3876,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1144,(R (R Z5092 u78 78) u96 96),Z1144,Z1144⟩,⟨Z1976,Z6762,Z1976,Z1976⟩,⟨(R u113 Z2921 113),(R Z7598 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4244,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1287,Z5267,Z1287,Z1287⟩,⟨(R u107 Z2238 107),(R Z6925 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3213 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4773,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1514,(R Z5610 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2517 113),(R Z7262 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨(R u92 Z1033 92),Z4963,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u107 Z1828 107),Z5820,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),(R Z7380 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,Z4048,Z366,Z366⟩,⟨(R u87 Z1187 87),(R Z5140 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,Z6785,Z2020,Z2020⟩,⟨Z2975,Z7665,Z2975,Z2975⟩⟩,⟨⟨Z559,Z4468,Z559,Z559⟩,⟨(R (R Z1330 u28 28) u30 30),Z5326,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6983 u30 30),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z4826,Z926,Z926⟩,⟨Z1578,Z5662,Z1578,Z1578⟩,⟨(R u113 Z2550 113),(R Z7305 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨Z1093,(R Z5020 u96 96),Z1093,Z1093⟩,⟨Z1867,(R Z6234 u16 16),Z1867,Z1867⟩,⟨Z2779,(R Z7425 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z400,(R Z4126 u78 78),Z400,Z400⟩,⟨Z1215,(R Z5169 u78 78),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6848 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),(R (R Z7776 u30 30) u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4554 u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1351,Z5384,Z1351,Z1351⟩,⟨(R u109 Z2317 109),(R Z7055 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z969 87),(R Z4862 u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1617,Z5706,Z1617,Z1617⟩,⟨(R u113 Z2605 113),(R Z7325 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1127,(R Z5064 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1931 109),(R Z6715 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7507,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z470,(R Z4166 u78 78),Z470,Z470⟩,⟨(R u120 Z1243 120),(R Z5237 u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2211 43),Z6889,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u92 Z3094 92)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4612,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1412,Z5446,Z1412,Z1412⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z7119 u30 30),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3464,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z775 u111 111),Z4750,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1490 u30 30),Z5507,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2505 49),(R Z7209 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3680,Z179,Z179⟩,⟨Z1021,(R Z4918 u78 78),Z1021,Z1021⟩,⟨Z1778,(R Z5765 u96 96),Z1778,Z1778⟩,⟨(R u120 Z2673 120),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u87 Z343 87),Z3885,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1175 87),(R (R Z5117 u78 78) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1988,(R Z6767 u16 16),Z1988,Z1988⟩,⟨(R u113 Z2934 113),(R Z7602 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4312,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1296,(R Z5271 u96 96),Z1296,Z1296⟩,⟨Z2242,(R Z6929 u16 16),Z2242,Z2242⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4784,Z898,Z898⟩,⟨Z1518,Z5617,Z1518,Z1518⟩,⟨Z2522,(R Z7278 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1051,Z4991,Z1051,Z1051⟩,⟨Z1841,Z5840,Z1841,Z1841⟩,⟨(R u113 Z2726 113),(R (R Z7386 u16 16) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1191 87),(R Z5147 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R Z2046 u104 104) u111 111),(R Z6797 u30 30),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z2987,(R Z7697 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4480,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),Z5351,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2278 107),(R Z7004 u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,Z4831,Z931,Z931⟩,⟨Z1585,(R Z5666 u96 96),Z1585,Z1585⟩,⟨(R u113 Z2554 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z3795,Z263,Z263⟩,⟨Z1099,Z5033,Z1099,Z1099⟩,⟨Z1883,(R Z6278 u16 16),Z1883,Z1883⟩,⟨Z2804,(R Z7453 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R Z405 u104 104),(R Z4146 u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5180 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2177,(R Z6852 u30 30),Z2177,Z2177⟩,⟨(R u107 Z3037 107),(R (R Z7782 u30 30) u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4562 u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1360,Z5405,Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z7061 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z4870,Z989,Z989⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5711 u96 96),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2617 113),(R Z7330 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,(R Z5070 u78 78),Z1131,Z1131⟩,⟨Z1950,(R Z6725 u104 104),Z1950,Z1950⟩,⟨(R u120 Z2867 120),(R (R Z7533 u30 30) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z475,(R Z4186 u78 78),Z475,Z475⟩,⟨Z1258,Z5244,Z1258,Z1258⟩,⟨(R u43 Z2217 43),Z6902,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R Z696 u30 30),Z4637,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u92 Z1447 92),(R Z5454 u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7143 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 Z821 112),(R Z4757 u78 78),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1496,Z5591,Z1496,Z1496⟩,⟨(R u113 Z2509 113),(R Z7232 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z186,Z3688,Z186,Z186⟩,⟨Z1025,Z4934,Z1025,Z1025⟩,⟨Z1782,(R Z5773 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2682 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,⟨(R u87 Z1179 87),(R Z5126 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1992 u104 104),(R (R Z6773 u16 16) u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u62 Z2952 62),(R Z7653 u30 30),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4338,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1304,Z5289,Z1304,Z1304⟩,⟨(R u43 Z2250 43),(R Z6950 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z4793,Z906,Z906⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5631,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2526 49),(R Z7295 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1067,(R Z5002 u96 96),Z1067,Z1067⟩,⟨Z1850,Z5953,Z1850,Z1850⟩,⟨(R u62 Z2754 62),(R Z7395 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z381,Z4088,Z381,Z381⟩,⟨(R u87 Z1195 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2053,(R Z6809 u30 30),Z2053,Z2053⟩,⟨(R Z2994 u126 126),(R Z7702 u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z592,Z4504,Z592,Z592⟩,⟨Z1343,Z5372,Z1343,Z1343⟩,⟨(R u45 Z2306 45),Z7014,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4846,Z936,Z936⟩,⟨(R u87 Z1609 87),Z5679,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2558 113),(R Z7315 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3813,Z270,Z270⟩,⟨Z1107,Z5044,Z1107,Z1107⟩,⟨(R Z1888 u104 104),(R Z6457 u30 30),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2815 120),(R Z7457 u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4151 u78 78) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1228 87),(R Z5198 u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2199,(R Z6863 u104 104),Z2199,Z2199⟩,⟨(R u107 Z3045 107),(R Z7787 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4567 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1387 92),Z5432,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2329,Z7068,Z2329,Z2329⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z4882,Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5729,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2649 u56 56),(R Z7336 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨Z1135,(R Z5080 u78 78),Z1135,Z1135⟩,⟨Z1959,Z6736,Z1959,Z1959⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7537 u30 30),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z484,Z4210,Z484,Z484⟩,⟨Z1276,Z5255,Z1276,Z1276⟩,⟨(R u43 Z2225 43),Z6910,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z747 u16 16),Z4652,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1454 92),(R Z5465 u96 96),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z7176 u16 16),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z753,Z4690,Z753,Z753⟩,⟨(R (R u92 Z1462 92) u96 96),Z5478,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u49 Z2492 49),(R (R Z7182 u16 16) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z161,Z3656,Z161,Z161⟩,⟨Z1005,(R Z4905 u78 78),Z1005,Z1005⟩,⟨Z1755,(R Z5753 u96 96),Z1755,Z1755⟩,⟨(R u120 Z2661 120),(R (R Z7344 u16 16) u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z328,Z3873,Z328,Z328⟩,⟨Z1141,(R Z5089 u78 78),Z1141,Z1141⟩,⟨Z1967,Z6753,Z1967,Z1967⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),Z7564,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z505,Z4224,Z505,Z505⟩,⟨Z1283,Z5261,Z1283,Z1283⟩,⟨(R u107 Z2232 107),(R Z6920 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1501,Z5605,Z1501,Z1501⟩,⟨(R u113 Z2514 113),(R (R Z7259 u30 30) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z191,Z3708,Z191,Z191⟩,⟨(R u92 Z1030 92),Z4951,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u107 Z1818 107),Z5804,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R Z7375 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,Z4016,Z360,Z360⟩,⟨(R u87 Z1184 87),(R Z5137 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2006,Z6779,Z2006,Z2006⟩,⟨(R u62 Z2963 62),(R Z7658 u30 30),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4444,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1316,Z5311,Z1316,Z1316⟩,⟨(R u107 Z2271 107),(R Z6976 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,Z4805,Z922,Z922⟩,⟨Z1573,Z5654,Z1573,Z1573⟩,⟨(R u49 Z2531 49),(R (R Z7301 u16 16) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1077,(R Z5014 u96 96),Z1077,Z1077⟩,⟨Z1862,(R Z6170 u16 16),Z1862,Z1862⟩,⟨(R u120 Z2772 120),Z7406,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z391,Z4120,Z391,Z391⟩,⟨(R u87 Z1200 87),(R Z5162 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6824,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7772 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z602,Z4528,Z602,Z602⟩,⟨(R u92 Z1348 92),(R Z5379 u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2314 109),Z7039,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3606,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z962 u23 23),(R Z4859 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1614,Z5692,Z1614,Z1614⟩,⟨(R u113 Z2602 113),(R Z7321 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3821,Z283,Z283⟩,⟨Z1124,(R Z5061 u78 78),Z1124,Z1124⟩,⟨(R u109 Z1924 109),(R Z6605 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7490,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z460,(R Z4160 u78 78),Z460,Z460⟩,⟨(R u120 (R u87 Z1237 87) 120),Z5221,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2205,(R Z6872 u104 104),Z2205,Z2205⟩,⟨(R u92 Z3082 92),(R Z7806 u104 104),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4588 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1393 92),Z5443,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2338 45),(R Z7098 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z772 u111 111),(R Z4741 u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1466,Z5493,Z1466,Z1466⟩,⟨(R u49 Z2496 49),(R Z7193 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z173,Z3674,Z173,Z173⟩,⟨(R u92 Z1017 92),(R Z4913 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1770,(R Z5760 u96 96),Z1770,Z1770⟩,⟨(R u120 Z2667 120),(R Z7351 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z335,Z3878,Z335,Z335⟩,⟨Z1145,(R Z5099 u78 78),Z1145,Z1145⟩,⟨Z1979,(R Z6764 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2924 113),(R (R Z7599 u30 30) u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4252,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1290,(R Z5268 u96 96),Z1290,Z1290⟩,⟨(R u107 Z2239 107),(R (R Z6926 u16 16) u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4774 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1515,(R Z5611 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2518 113),(R Z7263 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1035 92),Z4965,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1833,Z5825,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R Z7381 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z369,(R Z4050 u78 78),Z369,Z369⟩,⟨(R u87 Z1188 87),(R Z5141 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,(R Z6787 u104 104),Z2021,Z2021⟩,⟨Z2976,Z7671,Z2976,Z2976⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5342 u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7001 u30 30),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,Z4827,Z927,Z927⟩,⟨Z1579,(R Z5663 u96 96),Z1579,Z1579⟩,⟨(R u113 Z2551 113),(R Z7307 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z257,Z3774,Z257,Z257⟩,⟨Z1095,Z5023,Z1095,Z1095⟩,⟨Z1873,(R Z6242 u16 16),Z1873,Z1873⟩,⟨(R Z2785 u126 126),Z7426,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4138 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1218,(R Z5171 u78 78),Z1218,Z1218⟩,⟨Z2155,(R Z6849 u30 30),Z2155,Z2155⟩,⟨(R u107 Z3031 107),(R Z7777 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4556 u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1352,Z5387,Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R Z7056 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z979 87),(R Z4865 u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1618 87),(R Z5708 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2612 113),(R Z7327 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3842,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R Z5065 u78 78),Z1128,Z1128⟩,⟨Z1943,Z6719,Z1943,Z1943⟩,⟨(R u87 Z2828 87),(R Z7513 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z471,(R Z4168 u78 78),Z471,Z471⟩,⟨(R u120 Z1246 120),Z5238,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u43 Z2212 43),(R Z6892 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u92 Z3098 92)⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1441 92),Z5447,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2360 109),(R Z7137 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z776 u111 111),(R Z4751 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1493,Z5587,Z1493,Z1493⟩,⟨(R u113 Z2506 113),Z7210,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3682,Z182,Z182⟩,⟨Z1022,(R Z4920 u78 78),Z1022,Z1022⟩,⟨Z1779,(R Z5767 u96 96),Z1779,Z1779⟩,⟨Z2674,(R (R Z7365 u16 16) u30 30),Z2674,Z2674⟩⟩,⟨⟨(R u87 Z345 87),Z3890,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1176 87),(R Z5119 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1989,(R (R Z6770 u16 16) u30 30),Z1989,Z1989⟩,⟨(R u113 Z2937 113),(R Z7603 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4330 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1299,(R Z5274 u96 96),Z1299,Z1299⟩,⟨(R u43 Z2244 43),(R Z6930 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3250⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,Z4786,Z899,Z899⟩,⟨Z1550,Z5619,Z1550,Z1550⟩,⟨(R u49 Z2523 49),(R Z7281 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1063 u23 23),(R Z4992 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1847,Z5842,Z1847,Z1847⟩,⟨Z2731,(R Z7388 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),(R Z4081 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1192 87),(R (R Z5148 u78 78) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R Z2047 u104 104) u111 111),Z6798,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨Z2988,(R (R Z7699 u30 30) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R Z589 u28 28),Z4484,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1337 92),(R Z5353 u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2297 45),(R Z7005 u30 30),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,Z4835,Z932,Z932⟩,⟨Z1588,(R Z5669 u96 96),Z1588,Z1588⟩,⟨(R u113 Z2555 113),(R Z7312 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨Z1101,Z5035,Z1101,Z1101⟩,⟨(R Z1884 u104 104),(R Z6286 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7454 u30 30),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z406,(R Z4148 u78 78),Z406,Z406⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5182 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2178,(R Z6853 u30 30),Z2178,Z2178⟩,⟨(R u107 Z3041 107),(R (R Z7783 u30 30) u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z613,(R Z4564 u96 96),Z613,Z613⟩,⟨Z1371,Z5407,Z1371,Z1371⟩,⟨(R u109 Z2326 109),(R (R Z7062 u16 16) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z4873,Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5714 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R Z7332 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1132,(R Z5072 u78 78),Z1132,Z1132⟩,⟨Z1953,Z6729,Z1953,Z1953⟩,⟨(R u120 Z2870 120),(R Z7534 u30 30),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z477,(R Z4188 u78 78),Z477,Z477⟩,⟨Z1260,Z5246,Z1260,Z1260⟩,⟨(R u43 Z2218 43),Z6903,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4639,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1448 92),Z5461,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u112 Z2474 112),(R Z7173 u16 16),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4758 u78 78) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1497,Z5595,Z1497,Z1497⟩,⟨(R u113 Z2510 113),Z7233,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z187,Z3690,Z187,Z187⟩,⟨(R u92 Z1026 92),Z4936,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1784,(R Z5776 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2688 49),(R Z7370 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,Z3998,Z354,Z354⟩,⟨(R u87 Z1180 87),(R Z5127 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1993 u104 104),(R Z6774 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u62 Z2957 62),(R (R Z7654 u30 30) u104 104),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4339,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1305,Z5291,Z1305,Z1305⟩,⟨(R u43 Z2251 43),(R Z6962 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,Z4796,Z907,Z907⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5635,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2527 49),(R Z7296 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1068 u23 23),Z5009,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨(R Z2757 u56 56),Z7398,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z382,Z4092,Z382,Z382⟩,⟨(R u87 Z1196 87),(R (R Z5154 u78 78) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2056,(R Z6812 u104 104),Z2056,Z2056⟩,⟨(R Z2995 u126 126),(R Z7703 u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u92 Z594 92),Z4512,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1344 92),(R Z5373 u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2308 45),(R Z7016 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z957 u23 23),Z4848,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1610,Z5684,Z1610,Z1610⟩,⟨Z2575,(R Z7316 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z271,Z3816,Z271,Z271⟩,⟨Z1108,Z5046,Z1108,Z1108⟩,⟨(R Z1889 u104 104),(R Z6458 u30 30),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2816 120),(R Z7458 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4152 u78 78) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1230 87),Z5199,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2201,Z6864,Z2201,Z2201⟩,⟨Z3047,(R Z7789 u30 30),Z3047,Z3047⟩⟩,⟨⟨(R u45 Z634 45),(R Z4568 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1388 92),(R Z5433 u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2334 45),(R Z7073 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z996,Z4886,Z996,Z996⟩,⟨Z1731,Z5731,Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R (R Z7337 u16 16) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z307,Z3862,Z307,Z307⟩,⟨Z1136,(R Z5081 u78 78),Z1136,Z1136⟩,⟨Z1962,(R Z6739 u30 30),Z1962,Z1962⟩,⟨(R (R u120 Z2888 120) u128 128),Z7541,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z488,Z4212,Z488,Z488⟩,⟨Z1278,Z5257,Z1278,Z1278⟩,⟨(R u107 Z2226 107),(R Z6911 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z748 u16 16),Z4664,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1455 92),(R Z5466 u96 96),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R Z7177 u16 16),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z755,Z4692,Z755,Z755⟩,⟨(R u92 Z1463 92),Z5480,(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨(R u49 Z2493 49),(R Z7184 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z164,Z3660,Z164,Z164⟩,⟨Z1008,(R Z4910 u78 78),Z1008,Z1008⟩,⟨Z1756,(R Z5754 u96 96),Z1756,Z1756⟩,⟨Z2662,(R Z7348 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u87 Z329 87),Z3874,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1142,(R Z5090 u78 78),Z1142,Z1142⟩,⟨Z1969,(R Z6755 u30 30),Z1969,Z1969⟩,⟨Z2893,(R Z7569 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R Z506 u78 78),Z4228,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1284,Z5262,Z1284,Z1284⟩,⟨(R u107 Z2233 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4769,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1503,(R Z5608 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2515 113),(R Z7260 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z192,Z3710,Z192,Z192⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z5806,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R (R Z7377 u16 16) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,Z4020,Z363,Z363⟩,⟨(R u87 Z1185 87),(R (R Z5138 u78 78) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,Z6781,Z2017,Z2017⟩,⟨(R u62 Z2965 62),(R Z7661 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4448,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1317,(R Z5317 u96 96),Z1317,Z1317⟩,⟨(R u107 Z2272 107),Z6979,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3548,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,Z4810,Z923,Z923⟩,⟨Z1575,Z5657,Z1575,Z1575⟩,⟨(R u49 Z2532 49),(R Z7303 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3767,Z251,Z251⟩,⟨(R u87 Z1082 87),(R Z5015 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1863,(R Z6198 u30 30),Z1863,Z1863⟩,⟨(R u120 Z2773 120),Z7408,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z393,(R Z4122 u78 78),Z393,Z393⟩,⟨Z1201,(R Z5164 u78 78),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6830 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7773 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 Z603 92),Z4544,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1349 92),(R Z5381 u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2315 109),(R Z7044 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3345⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3612,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z967 87),(R Z4860 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1615 87),Z5695,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2603 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨Z1125,(R Z5062 u78 78),Z1125,Z1125⟩,⟨(R u109 Z1925 109),Z6713,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2821 120),(R Z7503 u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z463,(R Z4162 u78 78),Z463,Z463⟩,⟨Z1239,Z5235,Z1239,Z1239⟩,⟨Z2206,Z6884,Z2206,Z2206⟩,⟨(R u92 Z3087 92),(R Z7821 u104 104),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u109 Z664 109),Z4592,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1394 92),(R Z5444 u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7109 u30 30),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z773 u111 111),Z4745,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1477,Z5496,Z1477,Z1477⟩,⟨(R u49 Z2499 49),Z7195,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,Z3675,Z176,Z176⟩,⟨Z1018,(R Z4914 u78 78),Z1018,Z1018⟩,⟨Z1774,(R Z5761 u96 96),Z1774,Z1774⟩,⟨(R u120 Z2671 120),(R (R Z7362 u16 16) u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u87 Z336 87),Z3880,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1146,(R Z5101 u78 78),Z1146,Z1146⟩,⟨Z1986,(R Z6765 u16 16),Z1986,Z1986⟩,⟨(R u113 Z2928 113),(R Z7600 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4276 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1292,(R Z5269 u96 96),Z1292,Z1292⟩,⟨(R u107 Z2240 107),(R Z6927 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 Z3218 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z4781,Z883,Z883⟩,⟨Z1516,(R Z5614 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2519 113),(R Z7266 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1038,(R Z4981 u96 96),Z1038,Z1038⟩,⟨Z1837,Z5827,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R (R Z7384 u16 16) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,(R Z4052 u78 78),Z372,Z372⟩,⟨(R u87 Z1189 87),(R Z5142 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R Z2043 u104 104) u111 111),Z6788,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z2982,(R Z7675 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4472,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1334 92),Z5344,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2276 107),(R Z7002 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,(R Z4828 u96 96),Z929,Z929⟩,⟨Z1582,(R Z5664 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2552 113),(R Z7308 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨Z1096,Z5026,Z1096,Z1096⟩,⟨Z1877,(R Z6246 u16 16),Z1877,Z1877⟩,⟨Z2787,Z7429,Z2787,Z2787⟩⟩,⟨⟨(R Z403 u104 104),(R Z4142 u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1222 u23 23),(R Z5175 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,(R (R Z6850 u30 30) u104 104),Z2175,Z2175⟩,⟨(R u107 Z3033 107),(R Z7778 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z609,(R Z4558 u96 96),Z609,Z609⟩,⟨Z1353,Z5389,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z7057 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z980 87),(R Z4867 u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1621 u96 96),(R Z5709 u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2614 113),(R Z7328 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3847,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,(R Z5066 u78 78),Z1129,Z1129⟩,⟨Z1944,(R Z6722 u30 30),Z1944,Z1944⟩,⟨(R u87 Z2831 87),(R Z7531 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z472,(R Z4178 u78 78),Z472,Z472⟩,⟨Z1254,Z5239,Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R Z6895 u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4626,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1442 92),Z5451,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7139 u30 30) u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 Z810 112),(R Z4752 u78 78),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1494,(R Z5588 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2507 113),(R Z7218 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z184,Z3683,Z184,Z184⟩,⟨(R u92 Z1023 92),Z4926,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1780,(R Z5768 u96 96),Z1780,Z1780⟩,⟨Z2678,(R (R Z7366 u16 16) u30 30),Z2678,Z2678⟩⟩,⟨⟨(R u87 Z346 87),Z3976,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1177 87),(R Z5120 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1990 u104 104),(R Z6771 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2942,(R Z7634 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),(R Z4332 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1301,(R Z5276 u96 96),Z1301,Z1301⟩,⟨(R u43 Z2245 43),(R Z6937 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3255⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z904,(R Z4789 u96 96),Z904,Z904⟩,⟨(R (R Z1566 u78 78) u96 96),Z5624,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2524 49),(R Z7293 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1064 u23 23),Z4999,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1848,Z5851,Z1848,Z1848⟩,⟨Z2734,(R Z7392 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),(R Z4083 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1193 87),(R (R Z5149 u78 78) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2048 u111 111),(R Z6800 u104 104),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2992,(R Z7700 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4488,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1338,Z5362,Z1338,Z1338⟩,⟨(R u45 Z2299 45),(R Z7006 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,Z4837,Z933,Z933⟩,⟨Z1591,(R Z5671 u96 96),Z1591,Z1591⟩,⟨(R u113 Z2556 113),(R Z7313 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z3800,Z268,Z268⟩,⟨Z1102,Z5039,Z1102,Z1102⟩,⟨(R Z1885 u104 104),(R Z6314 u30 30),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7455 u30 30) u104 104),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4149 u78 78) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5191 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2179,(R Z6854 u30 30),Z2179,Z2179⟩,⟨(R u107 Z3042 107),(R (R Z7784 u30 30) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4565 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1383 u28 28),Z5416,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2327 109),(R Z7064 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z4875,Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,(R (R Z7334 u16 16) u30 30),Z2628,Z2628⟩⟩,⟨⟨(R Z299 u78 78),Z3859,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,(R (R Z5078 u78 78) u96 96),Z1133,Z1133⟩,⟨Z1955,Z6731,Z1955,Z1955⟩,⟨(R u120 Z2873 120),(R Z7535 u30 30),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨Z1267,Z5247,Z1267,Z1267⟩,⟨(R u43 Z2223 43),Z6905,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z724,Z4640,Z724,Z724⟩,⟨(R u92 Z1449 92),Z5463,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z7174 u16 16),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1498,Z5597,Z1498,Z1498⟩,⟨(R u113 Z2511 113),(R Z7239 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z188,Z3691,Z188,Z188⟩,⟨Z1027,(R Z4942 u96 96),Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R Z5778 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),(R (R Z7371 u16 16) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,Z4004,Z356,Z356⟩,⟨(R u87 Z1181 87),(R (R Z5128 u78 78) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1995 u104 104),(R Z6775 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u62 Z2958 62),(R Z7655 u30 30),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4430 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1306,Z5295,Z1306,Z1306⟩,⟨(R u43 Z2252 43),Z6971,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z4798,Z908,Z908⟩,⟨(R (R Z1570 u78 78) u126 126),Z5642,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2528 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1070 87),Z5011,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1856,(R Z5993 u30 30),Z1856,Z1856⟩,⟨(R u120 Z2763 120),Z7399,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z384,Z4096,Z384,Z384⟩,⟨(R u87 Z1197 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2062,(R Z6820 u30 30),Z2062,Z2062⟩,⟨Z2996,(R Z7769 u30 30),Z2996,Z2996⟩⟩,⟨⟨Z596,(R Z4514 u96 96),Z596,Z596⟩,⟨(R u92 Z1345 92),(R Z5374 u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2310 45),(R Z7022 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z958 u23 23),(R Z4849 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1611,Z5686,Z1611,Z1611⟩,⟨(R u49 Z2576 49),(R Z7317 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z272,Z3817,Z272,Z272⟩,⟨Z1111,Z5055,Z1111,Z1111⟩,⟨Z1890,Z6481,Z1890,Z1890⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7459 u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4154 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u120 (R u87 Z1231 87) 120),Z5207,(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2202,(R Z6869 u104 104),Z2202,Z2202⟩,⟨Z3052,(R Z7791 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z657 109),(R Z4578 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1389 92),Z5435,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7086 u30 30),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3384⟩⟩,⟨⟨⟨Z158,Z3652,Z158,Z158⟩,⟨Z999,Z4891,Z999,Z999⟩,⟨Z1742,Z5740,Z1742,Z1742⟩,⟨(R Z2651 u56 56),(R Z7338 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z309,Z3864,Z309,Z309⟩,⟨Z1138,(R Z5082 u78 78),Z1138,Z1138⟩,⟨Z1964,(R Z6742 u104 104),Z1964,Z1964⟩,⟨(R u120 (R Z2889 u104 104) 120),Z7547,(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨Z495,(R Z4214 u96 96),Z495,Z495⟩,⟨Z1279,(R Z5258 u96 96),Z1279,Z1279⟩,⟨(R u107 Z2228 107),(R Z6917 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z749 u16 16),Z4672,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1459 92),(R Z5467 u96 96),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R (R Z7179 u16 16) u30 30),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z756,Z4728,Z756,Z756⟩,⟨(R (R u92 Z1464 92) u96 96),Z5485,(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u49 Z2494 49),(R Z7185 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z165,Z3671,Z165,Z165⟩,⟨(R Z1014 u28 28),(R (R Z4911 u78 78) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1768,(R Z5755 u96 96),Z1768,Z1768⟩,⟨(R u120 Z2665 120),(R Z7349 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u87 Z332 87),Z3875,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1143,(R Z5091 u78 78),Z1143,Z1143⟩,⟨Z1975,(R Z6758 u104 104),Z1975,Z1975⟩,⟨(R u49 Z2902 49),(R Z7597 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4232,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1286,Z5265,Z1286,Z1286⟩,⟨(R u107 Z2234 107),(R Z6924 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4771,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1513,(R Z5609 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2516 113),(R Z7261 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z193,Z3712,Z193,Z193⟩,⟨(R u92 Z1032 92),(R Z4956 u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u107 Z1827 107),Z5815,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R Z7379 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z4040,Z365,Z365⟩,⟨(R u87 Z1186 87),(R Z5139 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,(R Z6784 u30 30),Z2018,Z2018⟩,⟨Z2970,Z7662,Z2970,Z2970⟩⟩,⟨⟨(R u107 Z558 107),Z4460,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1327,Z5324,Z1327,Z1327⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6980,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z925,Z4812,Z925,Z925⟩,⟨Z1576,Z5660,Z1576,Z1576⟩,⟨(R u113 Z2549 113),(R Z7304 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,Z3769,Z255,Z255⟩,⟨(R u87 Z1083 87),(R Z5018 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1866,Z6206,Z1866,Z1866⟩,⟨(R u120 Z2776 120),(R Z7414 u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z396,(R Z4124 u78 78),Z396,Z396⟩,⟨Z1212,(R Z5166 u78 78),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6833 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7774 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z605 92),Z4552,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1350,Z5383,Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z7053 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩⟩,⟨⟨⟨Z113,Z3613,Z113,Z113⟩,⟨(R u87 Z968 87),(R Z4861 u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1616 87),Z5697,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2604 113),(R Z7324 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,⟨Z1126,(R (R Z5063 u78 78) u96 96),Z1126,Z1126⟩,⟨(R u109 Z1930 109),Z6714,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7504,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z466,(R Z4164 u78 78),Z466,Z466⟩,⟨(R u120 Z1240 120),Z5236,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2210 43),(R Z6885 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u92 Z3093 92)⟩,⟨⟨(R Z665 u78 78),Z4600,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1395 92),Z5445,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7112 u104 104),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z774 u111 111),Z4748,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1489 u30 30),Z5498,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2500 49),(R Z7206 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z178,Z3677,Z178,Z178⟩,⟨(R u92 Z1020 92),(R Z4915 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1776,(R Z5762 u96 96),Z1776,Z1776⟩,⟨(R u120 Z2672 120),(R (R Z7363 u16 16) u30 30),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u87 Z340 87),Z3881,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1147,(R Z5116 u78 78),Z1147,Z1147⟩,⟨Z1987,(R Z6766 u16 16),Z1987,Z1987⟩,⟨(R u113 Z2930 113),(R Z7601 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z512,Z4284,Z512,Z512⟩,⟨Z1293,(R Z5270 u96 96),Z1293,Z1293⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6928 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z4783,Z894,Z894⟩,⟨Z1517,(R Z5616 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2521 113),(R Z7272 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3718,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z4990,Z1042,Z1042⟩,⟨Z1840,Z5836,Z1840,Z1840⟩,⟨(R u113 Z2725 113),(R (R Z7385 u16 16) u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4056,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1190 87),(R Z5145 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z2044 u104 104) u111 111),Z6794,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z2986,(R Z7676 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z587 u16 16),(R Z4476 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1335 92),Z5346,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2277 107),(R (R Z7003 u30 30) u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z4830,Z930,Z930⟩,⟨Z1584,(R Z5665 u96 96),Z1584,Z1584⟩,⟨(R u113 Z2553 113),(R Z7309 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨Z1879,(R Z6250 u16 16),Z1879,Z1879⟩,⟨Z2801,(R Z7435 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R Z404 u104 104),(R Z4144 u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5177 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2176,(R Z6851 u30 30),Z2176,Z2176⟩,⟨(R u107 Z3035 107),(R Z7780 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4560 u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1358,Z5396,Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R (R Z7059 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,Z4868,Z986,Z986⟩,⟨(R u64 Z1634 64),(R Z5710 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2616 113),(R Z7329 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z3848,Z296,Z296⟩,⟨Z1130,(R Z5067 u78 78),Z1130,Z1130⟩,⟨Z1947,Z6724,Z1947,Z1947⟩,⟨(R u87 Z2833 87),(R Z7532 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z474,(R Z4180 u78 78),Z474,Z474⟩,⟨Z1255,Z5240,Z1255,Z1255⟩,⟨(R u43 Z2216 43),(R Z6901 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3105⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4628,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1443 92),Z5453,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7141 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 Z812 112),(R Z4755 u78 78),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1495,Z5590,Z1495,Z1495⟩,⟨(R u113 Z2508 113),(R Z7229 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3684,Z185,Z185⟩,⟨(R u92 Z1024 92),(R Z4927 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1781,(R Z5771 u96 96),Z1781,Z1781⟩,⟨Z2681,(R (R Z7367 u16 16) u30 30),Z2681,Z2681⟩⟩,⟨⟨Z348,(R Z3980 u78 78),Z348,Z348⟩,⟨(R u87 Z1178 87),(R Z5124 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1991 u104 104),(R Z6772 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2946,(R Z7652 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4337,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1302,Z5284,Z1302,Z1302⟩,⟨(R u43 Z2246 43),Z6939,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z905,Z4790,Z905,Z905⟩,⟨(R (R Z1567 u96 96) u126 126),Z5629,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u49 Z2525 49),(R Z7294 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1065 u23 23),Z5001,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1849,Z5861,Z1849,Z1849⟩,⟨Z2744,(R Z7393 u16 16),Z2744,Z2744⟩⟩,⟨⟨Z380,(R Z4084 u96 96),Z380,Z380⟩,⟨(R u87 Z1194 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,Z6801,Z2050,Z2050⟩,⟨(R Z2993 u126 126),(R Z7701 u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4492,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1342,(R Z5363 u96 96),Z1342,Z1342⟩,⟨(R u45 Z2301 45),(R Z7007 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R Z4839 u96 96),Z934,Z934⟩,⟨(R Z1594 u23 23),Z5677,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2557 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,Z3810,Z269,Z269⟩,⟨Z1105,Z5041,Z1105,Z1105⟩,⟨(R Z1886 u104 104),(R Z6365 u30 30),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7456 u30 30),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4150 u78 78) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1227 u56 56),Z5195,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2180,(R Z6857 u104 104),Z2180,Z2180⟩,⟨(R u107 Z3044 107),(R (R Z7785 u30 30) u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4566 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1385 u28 28),Z5431,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7066 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z993,Z4880,Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5722,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,(R Z7335 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1134,(R Z5079 u78 78),Z1134,Z1134⟩,⟨Z1956,(R Z6732 u16 16),Z1956,Z1956⟩,⟨(R u120 Z2879 120),(R Z7536 u30 30),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z483,Z4208,Z483,Z483⟩,⟨Z1275,(R Z5248 u96 96),Z1275,Z1275⟩,⟨(R u43 Z2224 43),(R Z6908 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z746 u16 16),Z4648,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1453 92),(R Z5464 u96 96),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u112 (R (R Z2483 u104 104) u111 111) 112),(R Z7175 u16 16),(R u112 (R (R Z2483 u104 104) u111 111) 112),(R u112 (R (R Z2483 u104 104) u111 111) 112)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1499,(R Z5598 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2512 113),(R Z7257 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,Z3696,Z189,Z189⟩,⟨Z1028,Z4946,Z1028,Z1028⟩,⟨(R u43 Z1802 43),(R Z5787 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2700 49),(R Z7372 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z357,Z4008,Z357,Z357⟩,⟨(R u87 Z1182 87),(R Z5129 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1996,(R Z6776 u16 16),Z1996,Z1996⟩,⟨(R u62 Z2959 62),(R Z7656 u30 30),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4432 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1307,Z5300,Z1307,Z1307⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6973 u30 30),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,Z4800,Z920,Z920⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z5651,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2529 49),(R Z7299 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1071 87),(R Z5012 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1858,(R Z6006 u104 104),Z1858,Z1858⟩,⟨(R u120 Z2764 120),(R Z7402 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z385,Z4100,Z385,Z385⟩,⟨(R u87 Z1198 87),(R Z5157 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R Z2075 u48 48) u56 56),Z6821,(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R Z2997 u126 126),(R (R Z7770 u30 30) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4516 u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1346 92),(R Z5375 u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2311 45),(R Z7025 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3327⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨(R Z959 u23 23),Z4856,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1612 87),Z5687,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2579 49),(R Z7318 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z3818,Z273,Z273⟩,⟨Z1114,(R Z5057 u78 78),Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R (R Z6577 u30 30) u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2818 120),Z7463,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z455,(R Z4156 u78 78),Z455,Z455⟩,⟨(R u87 Z1233 87),(R Z5212 u96 96),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2203,(R Z6870 u104 104),Z2203,Z2203⟩,⟨(R u64 Z3063 64),(R Z7792 u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4580 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1390 92),Z5440,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2336 45),Z7090,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3388⟩⟩,⟨⟨⟨Z159,Z3653,Z159,Z159⟩,⟨Z1001,Z4893,Z1001,Z1001⟩,⟨Z1748,Z5742,Z1748,Z1748⟩,⟨(R u120 Z2659 120),(R Z7339 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z321 u23 23),Z3866,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1139,(R Z5085 u78 78),Z1139,Z1139⟩,⟨Z1965,(R Z6748 u16 16),Z1965,Z1965⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),Z7549,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨Z500,(R Z4216 u96 96),Z500,Z500⟩,⟨Z1280,Z5259,Z1280,Z1280⟩,⟨(R u107 Z2229 107),(R Z6918 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z750,Z4682,Z750,Z750⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5470 u96 96),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u49 Z2490 49),(R Z7180 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31787 ok31787)
