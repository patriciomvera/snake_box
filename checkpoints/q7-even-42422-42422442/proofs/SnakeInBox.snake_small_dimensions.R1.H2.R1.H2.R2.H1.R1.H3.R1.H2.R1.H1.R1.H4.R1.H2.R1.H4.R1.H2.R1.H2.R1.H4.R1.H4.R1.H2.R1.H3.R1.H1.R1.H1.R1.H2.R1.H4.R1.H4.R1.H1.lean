import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s35602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007261) (lf 936838893184614436) (lf 57349)) (node (lf 10671579275) (lf 12080021539) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 927841584031383580) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007699) (lf 9150666030031676768320) (lf 1007699) (lf 1007699))) (node (node (lf 13745036271621) (lf 3178789) (lf 1044925280752042020) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 1080973874818842696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777927) (lf 7084369466302363254814) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 122609506451536) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794823) (lf 3473751) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369155863667154988) (lf 9150449830861283524624) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 936861435992506508) (lf 136351925076026) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722712141) (lf 855771899257929736) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1220629) (lf 878301992559493136) (lf 1220629) (lf 1220629)) (node (lf 12282388647) (lf 9150422813661565763608) (lf 12282388647) (lf 12282388647)) (node (lf 1728707) (lf 954862083492184116) (lf 1728707) (lf 1728707)) (node (lf 66528306045013) (lf 7231916387398939181068) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1204363) (lf 2089201) (lf 801737501433020464) (lf 1204363)) (node (lf 105014166282383) (lf 1335392) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 918839882200645660) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 950352988990685192) (lf 1728667) (lf 1728667))) (node (node (lf 9731907717) (lf 3211569) (lf 1071950177185398826) (lf 9731907717)) (node (lf 1450121) (lf 1144046259834699888) (lf 1450121) (lf 1450121)) (node (lf 114912455614661) (lf 9371900839435329765406) (lf 114912455614661) (lf 114912455614661)) (node (lf 1099005867796758692) (lf 1004407181648838694) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 26939175854093) (lf 3228003) (lf 26939175854093) (lf 26939175854093)) (node (lf 63225610018867) (lf 927825091356753944) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 136353133035596) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090831) (lf 7674611221371986198536) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283269) (lf 83569326448664) (lf 117110136283269) (lf 117110136283269)) (node (lf 2039991) (lf 1116976278525444120) (lf 2039991) (lf 2039991)) (node (lf 9002984002601856041108) (lf 7527136373262611120182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 792721504877281294) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1044939577892864062) (lf 4630814725)) (node (lf 105563922038928) (lf 1116991674574110772) (lf 105563922038928) (lf 105563922038928)) (node (lf 1663171) (lf 1144026463994478620) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 1044957718492545036) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3162431) (lf 1044931877821808688) (lf 13624254603)) (node (lf 26941055131685) (lf 918813493921284112) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 9150422824656682041388) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 1004407182319927344) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061900174174208146) (lf 9150359763266782461976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192783) (lf 6863008549512073887796) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 936823496532164616) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893319) (lf 107214597963804) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610995) (lf 837764092583575580) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728711) (lf 9150449853951027707962) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 8781587005880947834894) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 765702103854563364) (lf 2617368583)) (node (lf 11611185285) (lf 918839888039215168) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 102265185058846) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 950357387842568212) (lf 876611) (lf 876611))) (node (node (lf 112709673787531) (lf 3342667) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292645) (lf 9664462864) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 102266795671606) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 5239505895649074839560) (lf 16175145161) (lf 16175145161))) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702322573477) (lf 7600869289869380583448) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858316945) (lf 9150422829054728552500) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507191877809) (lf 882793497290637324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780631) (lf 139648916504604) (lf 10805780631) (lf 10805780631)) (node (lf 3959791645) (lf 17046683676) (lf 3959791645) (lf 3959791645)) (node (lf 6510288921) (lf 9371846814931498893376) (lf 6510288921) (lf 6510288921)) (node (lf 16712114409) (lf 6494019607249497178132) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 548871) (lf 14093884496544902398014) (lf 1098968479770247204) (lf 548871)) (node (lf 837756402512576650) (lf 13087719478) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11732696719620923932726) (lf 1116992771199516700) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007643) (lf 9150539933640156676168) (lf 1007643) (lf 1007643))) (node (node (lf 9739988966106397196292) (lf 3309861) (lf 7231916403891613597738) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 1080976073842098252) (lf 15637733541) (lf 15637733541)) (node (lf 57729259987013) (lf 7084387480700872769566) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 14966587500) (lf 7047258149) (lf 7047258149))) (node (node (lf 113809185431687) (lf 3391835) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460909) (lf 8855355968876922372112) (lf 12953460909) (lf 12953460909)) (node (lf 1695823) (lf 113262583201856) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 87970057912328) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29139004497941) (lf 107212048171024) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292311) (lf 7600923333064909127704) (lf 12819292311) (lf 12819292311)) (node (lf 64327403610181) (lf 1080962874132398132) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087123332661300) (lf 8781442889593360089100) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 1597587) (lf 2040049) (lf 1044931881311469616) (lf 1597587)) (node (lf 8191210140627843104918) (lf 16107044931) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 1080969471201902620) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224371956932425629850) (lf 122604674187272) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187435657) (lf 3195187) (lf 801737497943359536) (lf 110511187435657)) (node (lf 10994520700901422022666) (lf 6862873421732043227152) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107132035269) (lf 102266124582956) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1004407181917274154) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 3178857) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319405306755432466) (lf 1116976278524887064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191291231262545068174) (lf 131955220676686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 792708308456046600) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230218758660702340) (lf 1116999920173121560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2039989) (lf 10603446300) (lf 2039989) (lf 2039989)) (node (lf 729111) (lf 8855301946572114755638) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 936836692953399310) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 1044942876427747396) (lf 13221568645)) (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 42336097181701) (lf 116554675683356) (lf 42336097181701) (lf 42336097181701)) (node (lf 2089183) (lf 122606285078542) (lf 2089183) (lf 2089183))) (node (node (lf 11476885643) (lf 3440961) (lf 8560226103384309628990) (lf 11476885643)) (node (lf 59926403964965) (lf 1116971880478375952) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214667) (lf 1144008871808598060) (lf 5302214667) (lf 5302214667)) (node (lf 13282196226605860044900) (lf 122607358541872) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 97317584773263) (lf 3482023) (lf 97317584773263) (lf 97317584773263)) (node (lf 3557187605) (lf 105563317338136) (lf 3557187605) (lf 3557187605)) (node (lf 62127843418185) (lf 7600878312461798129716) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 6493893502061884063756) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 109964249595932) (lf 10671546503) (lf 10671546503)) (node (lf 138001260109995) (lf 94564442800156) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 954865382027067450) (lf 2023647) (lf 2023647)) (node (lf 13872496543863466164312) (lf 792721505279934484) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 7674638258362913259556) (lf 10134560903)) (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 131951999451166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 122606553661476) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3440975) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 6862999522521609830416) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827885064449117683724) (lf 113261912113206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 630578721870413832) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443154581) (lf 9150395792063801491480) (lf 16443154581) (lf 16443154581)) (node (lf 132505178579145) (lf 7822284277342989189172) (lf 132505178579145) (lf 132505178579145)) (node (lf 1990771) (lf 1071944681640542220) (lf 1990771) (lf 1990771))) (node (node (lf 14563877013) (lf 819744752982736926) (lf 14563877013) (lf 14563877013)) (node (lf 3557138461) (lf 900818886352863260) (lf 3557138461) (lf 3557138461)) (node (lf 14564368585) (lf 9371864829330008408128) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 7010564470111323176980) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 17114816759) (lf 936839992696242214) (lf 1138821)) (node (lf 10551960965571011592206) (lf 12886237248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866551) (lf 918836583665713180) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 9150539936938691559502) (lf 1810635) (lf 1810635))) (node (node (lf 9740205143287027277828) (lf 3227943) (lf 9002803834970951778346) (lf 9740205143287027277828)) (node (lf 1908903) (lf 1080980471888609364) (lf 1908903) (lf 1908903)) (node (lf 44535120437257) (lf 7527136360068471586846) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 950356289404665892) (lf 7852564517) (lf 7852564517))) (node (node (lf 711647915559436422) (lf 3408225) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132504104607917) (lf 1116971880478933008) (lf 132504104607917) (lf 132504104607917)) (node (lf 100948774286038799349235726) (lf 136352327729216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 878288798956634136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953510069) (lf 9371810764144247308312) (lf 12953510069) (lf 12953510069)) (node (lf 102762974726248130400632852) (lf 7084387493895012302902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 8560226075896518934540) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409359877) (lf 139654621692096) (lf 855781796473192498) (lf 1409359877)) (node (lf 88521357598865) (lf 17047249022) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581233) (lf 927851479636181020) (lf 1581233) (lf 1581233)) (node (lf 6510321693) (lf 122606285062156) (lf 6510321693) (lf 6510321693))) (node (node (lf 1138699) (lf 3424567) (lf 8781505959779352690736) (lf 1138699)) (node (lf 102815948431499) (lf 9150269686876188377104) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 11543511084) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1044951123436044330) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 3342697) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816485367955) (lf 6715326495137909162008) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 7674701293364533772296) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1677910035) (lf 107212987154460) (lf 1677910035) (lf 1677910035)) (node (lf 16711688345) (lf 927828389891653660) (lf 16711688345) (lf 16711688345)) (node (lf 581655) (lf 1116992771199860790) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 1098966279539032078) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 114359947591760) (lf 11074183301)) (node (lf 1466531) (lf 1080971125167358006) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 131948912312348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 1004407180038225934) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957921293) (lf 3195205) (lf 1071961172301676606) (lf 24740957921293)) (node (lf 59926672416805) (lf 94567664025616) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 109963242962996) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 122608700719172) (lf 16175145191) (lf 16175145191))) (node (node (lf 97316510998665) (lf 3277173) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557072917) (lf 10201333784) (lf 3557072917) (lf 3557072917)) (node (lf 62127843418129) (lf 9150404814656219037748) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 6493920523659648335884) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 116559171977244) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 12885426204) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 1116994970223116346) (lf 2023575) (lf 2023575)) (node (lf 1693419988130267224) (lf 1044923084413141012) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 7010564478907416199204) (lf 11208351879)) (node (lf 1324087979878400006) (lf 1080969474624847936) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5302198343) (lf 6862999530218191224862) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 96767761342512) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401546) (lf 3244369) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119165653132) (lf 819734303461523472) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724082829) (lf 136351656640566) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 720657313366704136) (lf 7449960523) (lf 7449960523))) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (node (lf 34638307680295) (lf 7822239225953552613400) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 9371810779537410097204) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16577896691) (lf 7674584201973245181964) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 900827138461597726) (lf 1269787) (lf 1269787)) (node (lf 1423172670111186972) (lf 98962489376796) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 14564270233) (lf 9150512907644345892928) (lf 14564270233) (lf 14564270233)) (node (lf 2089211) (lf 7674728321559367811092) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138823) (lf 17114783935) (lf 855777398426681386) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 13691805772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019871287689398) (lf 1080966172666970140) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056415) (lf 9150666041026793046100) (lf 2056415) (lf 2056415))) (node (node (lf 10268778631) (lf 3195179) (lf 882798992701292586) (lf 10268778631)) (node (lf 15637815461) (lf 136350381572192) (lf 15637815461) (lf 15637815461)) (node (lf 99135754527527676485877828) (lf 8855301933377975222302) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 116009483468836) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764486) (lf 3514795) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607889) (lf 837753097467166744) (lf 132504104607889) (lf 132504104607889)) (node (lf 131405666967751) (lf 13422559304) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438291535) (lf 9002749773083725561864) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235091) (lf 837759151089598488) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581239) (lf 954846690329395224) (lf 1581239) (lf 1581239)) (node (lf 134704470204565) (lf 837769592691966006) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 1071933684510982156) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1071954578587369522) (lf 2483134469)) (node (lf 88521290481808) (lf 878307492533633076) (lf 88521290481808) (lf 88521290481808)) (node (lf 565315) (lf 1144024264971190300) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 950356287794053132) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885804043) (lf 3195197) (lf 8781532981377116962864) (lf 2885804043)) (node (lf 1053936882281627786) (lf 819734300642738192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 6715425585324827770924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1071972721200316458) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605734408) (lf 3260781) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213598867) (lf 9371657641756916432920) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 17046683744) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 7674728314962298044424) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 1597468) (lf 3691241495) (lf 3691241495)) (node (lf 4228341811) (lf 1116979577059786780) (lf 4228341811) (lf 4228341811)) (node (lf 1827033) (lf 7600923351756606799930) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 7674638246268285353998) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1105927) (lf 3293453) (lf 1071984265401319528) (lf 1105927)) (node (lf 10773348923200854310916) (lf 864793393975787578) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 1144050653250650140) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 116009215361044) (lf 876645) (lf 876645))) (node (node (lf 80999653353768227677749252) (lf 3342661) (lf 1071971067906326608) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 102264245534736) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 12080382004) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 127558314983528) (lf 16712016101) (lf 16712016101))) (node (node (lf 114910844559501) (lf 3375481) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170917) (lf 6715425574329711493144) (lf 12148170917) (lf 12148170917)) (node (lf 62128917192721) (lf 7527109350565335220276) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 765699906978791436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573011789929414664) (lf 131952334995484) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362559533) (lf 14227767324) (lf 4362559533) (lf 4362559533)) (node (lf 8120901717) (lf 7822320312737077985344) (lf 8120901717) (lf 8120901717)) (node (lf 16712114409) (lf 6567779561946705330196) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 882795694166409252) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 1144021520621748288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 7822230222052832739358) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 122608298491966) (lf 1925315) (lf 1925315))) (node (node (lf 17043571204107) (lf 3539285) (lf 17043571204107) (lf 17043571204107)) (node (lf 62126769446957) (lf 7527136352371890192400) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301325) (lf 113262180548666) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 747685508200841224) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 139651063988259) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 7527109335172172431384) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1080978823225868432) (lf 9150503893848021368884) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9224480056519836713138) (lf 6494019602851450667020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080595987) (lf 1080971123556745246) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956091) (lf 837769590141796380) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 9150539929242110165056) (lf 761931) (lf 761931)) (node (lf 17114816699) (lf 792723705108496420) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 90117) (lf 16779215068) (lf 1044925284241702948) (lf 90117)) (node (lf 12550660251) (lf 12080930868) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 954863182198259740) (lf 69823216705591) (lf 69823216705591)) (node (lf 679963) (lf 9372026958916594040896) (lf 679963) (lf 679963))) (node (node (lf 40133315338245) (lf 3195173) (lf 1071946878650515492) (lf 40133315338245)) (node (lf 11879637157) (lf 1144024269602144328) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 7822239229252087496734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 127557510103144) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 3490135) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369155862660481040) (lf 9371810759746200797200) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 990906280989769868) (lf 139650460008506) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722662989) (lf 882793497022201864) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 15944596496403) (lf 864780748316999696) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388631) (lf 9371783742546483036184) (lf 12282388631) (lf 12282388631)) (node (lf 1990867) (lf 8855392017465150701620) (lf 1990867) (lf 1990867)) (node (lf 66528305913909) (lf 7674638245168773726220) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335435) (lf 2089153) (lf 855780696961564720) (lf 1335435)) (node (lf 105014032031887) (lf 786499) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592305) (lf 927847081589604380) (lf 4362592305) (lf 4362592305)) (node (lf 2056395) (lf 1004407179635572744) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499205) (lf 3244337) (lf 1098971775352274986) (lf 110510650499205)) (node (lf 1908913) (lf 684626310076760080) (lf 1908913) (lf 1908913)) (node (lf 128106595147973) (lf 1116979577060327454) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 950356289807319082) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3260771) (lf 44531361898509) (lf 44531361898509)) (node (lf 63225878454323) (lf 954846689523630104) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405532717199) (lf 139651667968076) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735783) (lf 8560054936911655288840) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810731505810817156) (lf 83569326710808) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711606425) (lf 1143997876692320280) (lf 16711606425) (lf 16711606425)) (node (lf 9003002017000365523092) (lf 7600923349557583544374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 801728704132038670) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 104464342941758) (lf 9463472261)) (node (lf 303139) (lf 1116999922052169780) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 954876376337989660) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 116007872856076) (lf 1040479) (lf 1040479))) (node (node (lf 10403045515) (lf 3350935) (lf 8781695110963702595632) (lf 10403045515)) (node (lf 3288703019) (lf 927820693310242832) (lf 3288703019) (lf 3288703019)) (node (lf 1663051) (lf 7822338316140471222316) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 950373882396278832) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992841) (lf 3375473) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061901273685835922) (lf 98966247473176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 7084369478396991160372) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 8781587002582412951560) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282175639) (lf 102265520603164) (lf 12282175639) (lf 12282175639)) (node (lf 105015911211163) (lf 864785690750451740) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 9371810782835944980538) (lf 2023635) (lf 2023635)) (node (lf 9372063017957968363702) (lf 738678309751390228) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2617434119) (lf 3293461) (lf 8781415881189735350308) (lf 2617434119)) (node (lf 15369347237) (lf 918841539252813888) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 105563719991326) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 1044951121959649300) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 131951059927056) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016073) (lf 720652915320127496) (lf 16712016073) (lf 16712016073))) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702322573461) (lf 7822230218754297856024) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595529) (lf 7379562419573154644020) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175145169) (lf 936836692819181580) (lf 16175145169) (lf 16175145169))) (node (node (lf 88520954912905) (lf 139651063988252) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362510381) (lf 819754091852234780) (lf 4362510381) (lf 4362510381)) (node (lf 8120901705) (lf 7822338327135587500096) (lf 8120901705) (lf 8120901705)) (node (lf 16712016089) (lf 765693307761541140) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 548875) (lf 14093884496544365527102) (lf 792724804620124198) (lf 548875)) (node (lf 1946329101) (lf 12483584058) (lf 1946329101) (lf 1946329101)) (node (lf 106115691405471) (lf 1144014369366392860) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608356753915930) (lf 927853679867445324) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9740205138888510980100) (lf 3326245) (lf 7674638261661448142890) (lf 9740205138888510980100)) (node (lf 1450151) (lf 1117004870861127756) (lf 1450151) (lf 1450151)) (node (lf 57729796874311) (lf 837756398552432670) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 130856044986478) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124972175) (lf 3440987) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686289) (lf 927820694518611984) (lf 11879686289) (lf 11879686289)) (node (lf 61028331806735) (lf 116561118134336) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 1071944681372106760) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190542357) (lf 1080971122617221136) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577454263) (lf 7822284261949826400280) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 1144013269855109172) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 9002803818478277361676) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 7158066364012550996100) (lf 2040001) (lf 96767761547312) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 16107724912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575601) (lf 1116998268757737500) (lf 12953575601) (lf 12953575601)) (node (lf 1810525) (lf 1071979315988381704) (lf 1810525) (lf 1810525))) (node (node (lf 13490069641) (lf 3227955) (lf 7674701315354766327856) (lf 13490069641)) (node (lf 10994736881380184383522) (lf 7526956208386795044880) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912455598217) (lf 105564659515436) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 950367284923760682) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3211625) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319406406267060242) (lf 1143997876691763224) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297806) (lf 139651802185806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 7674647250169005228040) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087049461892) (lf 1144021517937393688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711590041) (lf 837756396002066460) (lf 16711590041) (lf 16711590041)) (node (lf 680007) (lf 9371810780636921724982) (lf 680007) (lf 680007)) (node (lf 8121147447) (lf 1044923084010487822) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 107762877825092) (lf 10000375941)) (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 1080980466318344220) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 1004392886386851854) (lf 1826975) (lf 1826975))) (node (node (lf 13624500363) (lf 3506497) (lf 936853183346114622) (lf 13624500363)) (node (lf 3020251149) (lf 1143993478645252112) (lf 3020251149) (lf 3020251149)) (node (lf 99740291179273090748661770) (lf 100067638165556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 1071979318672736304) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114909770817679) (lf 3506545) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852171315) (lf 109961363914776) (lf 7852171315) (lf 7852171315)) (node (lf 44535388905489) (lf 7822239241346715402292) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722499121) (lf 7674485122781442850828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282224791) (lf 112161125400604) (lf 12282224791) (lf 12282224791)) (node (lf 855786745484361882) (lf 12080021532) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 9150539925943575281722) (lf 1826967) (lf 1826967)) (node (lf 1693419988264583272) (lf 801728704534691860) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 8560081973902582349860) (lf 11208302727)) (node (lf 125906229502117) (lf 954870336271843392) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 136350046027806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 116009618112550) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3457359) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470564) (lf 7084360451406527102992) (lf 96768634470564) (lf 96768634470564)) (node (lf 100344827939109294114947084) (lf 116560447045686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255283307) (lf 720654014831771656) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702322458773) (lf 9371756720948718764056) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 864790090944610356) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679219) (lf 1098966279404814348) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805780617) (lf 878301993499017246) (lf 10805780617) (lf 10805780617)) (node (lf 1423172670513905708) (lf 918833285130780700) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 16711885013) (lf 7822347334334842257472) (lf 16711885013) (lf 16711885013)) (node (lf 8523833459) (lf 7674647256766074994708) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1204357) (lf 17114816751) (lf 1044926383753330726) (lf 1204357)) (node (lf 10551960982613777399830) (lf 12885450816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 927843783054671900) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 1080977167783559246) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432583) (lf 3309863) (lf 855777394937020458) (lf 84122371432583)) (node (lf 15637733513) (lf 1117009268907638868) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 7600923336363444011038) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1004399484933111844) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833297) (lf 711652306021744664) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465358) (lf 139650862661696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 6567779555349635563528) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83418980840614172431630340) (lf 10200834072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499317) (lf 9371846792941266337816) (lf 1499317) (lf 1499317)) (node (lf 134704738771141) (lf 7379535399074901999670) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114405) (lf 936825695555420172) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 936846589766008882) (lf 2483101701)) (node (lf 106113677910169) (lf 819754091852234787) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581217) (lf 954873077803057180) (lf 1581217) (lf 1581217)) (node (lf 6241820749) (lf 1004392886252634124) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3506487) (lf 9002866888664269963312) (lf 1006739467)) (node (lf 129205167038635) (lf 711647907975233552) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 131952938975276) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 1044957720505810986) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389073414974177288) (lf 3178861) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 6862900447727854010392) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 139652204838996) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374734) (lf 8560145008904202862600) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2080579607) (lf 286748) (lf 2080579607) (lf 2080579607)) (node (lf 2039961) (lf 954849988058529820) (lf 2039961) (lf 2039961)) (node (lf 974871) (lf 1144014369366736950) (lf 974871) (lf 974871)) (node (lf 17114800375) (lf 6272631653468280750094) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 1071971071261786192) (lf 13221666949)) (node (lf 1351717) (lf 1116992774085738550) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 136347495694364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 1004417075643023374) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3227973) (lf 936856481880997956) (lf 42333143965709)) (node (lf 3288702989) (lf 7527046280379342618640) (lf 3288702989) (lf 3288702989)) (node (lf 15772278987) (lf 112162266251316) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 122609506025552) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114908697043081) (lf 3309941) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852171301) (lf 131951596797976) (lf 7852171301) (lf 7852171301)) (node (lf 62128917192777) (lf 9371765743541136310324) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 666609717912698892) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1261021641035644936) (lf 116561319460892) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1126002723126591642) (lf 13422362652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 1144016568389992506) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130805) (lf 87970863218708) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 7674647265562168016932) (lf 13355835527)) (node (lf 1324114369164140578) (lf 1080971125838446656) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5302181895) (lf 7084360459103108497438) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 122607358967856) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3375445) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96768634421388) (lf 7084387473004291375120) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713566560397) (lf 139650191573046) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 7674512142180183867400) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (node (lf 11437260579116744491030) (lf 819738701508034584) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 941365585509941392) (lf 8855337974269622157364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443662515) (lf 8560027917512914272268) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080612379) (lf 918841536971112478) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 1080962874132037660) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 9371873836529263165504) (lf 16711884953) (lf 16711884953)) (node (lf 2056435) (lf 8560226080294565445652) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204359) (lf 17114718399) (lf 936842191719497770) (lf 1204359)) (node (lf 88521357615255) (lf 13826023502) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751548574) (lf 1116994970222805020) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826971) (lf 87970057707528) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370119) (lf 3244331) (lf 8560226092389193351210) (lf 110511187370119)) (node (lf 1351817) (lf 136352529055840) (lf 1351817) (lf 1351817)) (node (lf 99135164195684672269221896) (lf 9371810767442782191646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 122606553235492) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394254614662) (lf 3539297) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564863632) (lf 864774695634042904) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912858267791) (lf 113263388508236) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584177088541573222) (lf 7674593206973476683784) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 117110136283283) (lf 878307490654584856) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953510041) (lf 9150539907251877609496) (lf 12953510041) (lf 12953510041)) (node (lf 9003002018649834406084) (lf 9150422830154240180278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 1098955282677858316) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 1098976176351641650) (lf 4630618117)) (node (lf 105563922088088) (lf 918841538447507508) (lf 105563922088088) (lf 105563922088088)) (node (lf 581699) (lf 954875276826345500) (lf 581699) (lf 581699)) (node (lf 1810645) (lf 1004399483322499084) (lf 1810645) (lf 1810645))) (node (node (lf 9597722763) (lf 3244349) (lf 8560226095687728234544) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 837748699420655632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 6862999537914772619308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1071979318270083114) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3309933) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 94568200896536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412361) (lf 136355548954736) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 882780301003620360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175943) (lf 98966985670684) (lf 3691175943) (lf 3691175943)) (node (lf 4228341803) (lf 1144001175226662940) (lf 4228341803) (lf 4228341803)) (node (lf 1777863) (lf 7822284280641524072506) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 792711606990929934) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3375377) (lf 130852622024812) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 900822184887795747) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 94568603549726) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 122606285127700) (lf 942181) (lf 942181))) (node (node (lf 81000834017453136196747268) (lf 3162439) (lf 1071984262045859944) (lf 81000834017453136196747268)) (node (lf 7315234853) (lf 105562780467216) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 131953475846196) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 1071984269629177960) (lf 15638241481) (lf 15638241481))) (node (node (lf 97317584773257) (lf 3408249) (lf 97317584773257) (lf 97317584773257)) (node (lf 12148170901) (lf 6862999526919656341528) (lf 12148170901) (lf 12148170901)) (node (lf 101553901283135817486237712) (lf 7822257255745224917044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 792721504743063564) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261056275853262856) (lf 131954482479132) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362559517) (lf 786460) (lf 4362559517) (lf 4362559517)) (node (lf 5973385241) (lf 900825485033406528) (lf 5973385241) (lf 5973385241)) (node (lf 16712114393) (lf 7010501419716539875348) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1122313) (lf 3473695) (lf 8560226089090658467876) (lf 1122313)) (node (lf 12282290311) (lf 918844288233209928) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 9150395795362336374814) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 116011631378500) (lf 1925283) (lf 1925283))) (node (node (lf 43431850270731) (lf 3359063) (lf 43431850270731) (lf 43431850270731)) (node (lf 62125695672337) (lf 7600923328666862616592) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793800333) (lf 116560715481146) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 765699906710355976) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 107212047613968) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 7822257240352062128152) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 696403) (lf 9371864822732938641460) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 7674611223571009454092) (lf 2007157) (lf 2007157))) (node (node (lf 2080595979) (lf 1144021518340046878) (lf 2080595979) (lf 2080595979)) (node (lf 35738356211743) (lf 864791188308672540) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 9371900858127027437632) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 801730904363253796) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 90119) (lf 2089087) (lf 90170691780644) (lf 90119)) (node (lf 12550627475) (lf 12080144436) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 100062001020956) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 9372062987713613070400) (lf 1007691) (lf 1007691))) (node (node (lf 40133852209157) (lf 3227941) (lf 792724801130463270) (lf 40133852209157)) (node (lf 1368229) (lf 927853686511222860) (lf 1368229) (lf 1368229)) (node (lf 1646665) (lf 9150404802561591132190) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 127558315409512) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431691) (lf 3539287) (lf 113809185431691) (lf 113809185431691)) (node (lf 1369155863667154960) (lf 7600977371862391160848) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 990904631520952460) (lf 109964048269376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722466349) (lf 936836692550746120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190509587) (lf 878307490117713936) (lf 46731190509587) (lf 46731190509587)) (node (lf 16577388723) (lf 7379562404179991855128) (lf 16577388723) (lf 16577388723)) (node (lf 1728659) (lf 9150539922645040398388) (lf 1728659) (lf 1728659)) (node (lf 13724918087124272316468) (lf 8560081960708442816524) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1597579) (lf 17114800369) (lf 882802294725836848) (lf 1597579)) (node (lf 105014031999119) (lf 1597536) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028272) (lf 954868679756480540) (lf 175926223028272) (lf 175926223028272)) (node (lf 1663131) (lf 950373879711924232) (lf 1663131) (lf 1663131))) (node (node (lf 13490004101) (lf 3326257) (lf 7010564485504485965872) (lf 13490004101)) (node (lf 1908873) (lf 83572547584016) (lf 1908873) (lf 1908873)) (node (lf 128107132035271) (lf 98967589650476) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 950357389318963242) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3309923) (lf 26939175854089) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 83569326391320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532684431) (lf 116562057658446) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058063) (lf 765686710691774472) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954846693886673028) (lf 1080971123154092056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581237) (lf 9372026936926361485336) (lf 1581237) (lf 1581237)) (node (lf 729159) (lf 7822284278442500816950) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 855771899660582926) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1071961175657136190) (lf 10000343173)) (node (lf 319523) (lf 1144021519816441908) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 113256140750876) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 122604942622732) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3375425) (lf 1071953475720282160) (lf 11476787339)) (node (lf 59926672416811) (lf 79171279880208) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 918828888426643500) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 1004417077924724784) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 97316511015049) (lf 3441009) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 100065759117336) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 7379517383576880857140) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856716849) (lf 9002947931467330224136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 105564055535644) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 918828887084204060) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 900822186498523194) (lf 1728663) (lf 1728663)) (node (lf 2039929) (lf 747685509006147604) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 7010555471708161441828) (lf 4765048839)) (node (lf 12148056197) (lf 927847087293972544) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 116558836432926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 122605479493652) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3359055) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 136349106503696) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 109963377180726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 6493884492663606050824) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7674638247921714299016) (lf 3539321) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12148056213) (lf 810731502253277208) (lf 12148056213) (lf 12148056213)) (node (lf 114912858284177) (lf 7527136372163099492404) (lf 114912858284177) (lf 114912858284177)) (node (lf 16174948529) (lf 1044923083876270092) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805780629) (lf 13087522846) (lf 10805780629) (lf 10805780629)) (node (lf 4362510365) (lf 837768490630152220) (lf 4362510365) (lf 4362510365)) (node (lf 5973286937) (lf 918839883542921280) (lf 5973286937) (lf 5973286937)) (node (lf 2040041) (lf 7674638249566820237332) (lf 2040041) (lf 2040041))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884494345342271550) (lf 855775199403425830) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 13087752250) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 864793387331960860) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827037) (lf 8855365009061525962828) (lf 1827037) (lf 1827037))) (node (node (lf 9740205143286557491204) (lf 3162407) (lf 8560081977201117233194) (lf 9740205143286557491204)) (node (lf 15637815463) (lf 1144026468625399884) (lf 15637815463) (lf 15637815463)) (node (lf 57729259986953) (lf 9371783745845017919518) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 130856850292846) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955787) (lf 3318163) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 8855364976076177129488) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 12885688384) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429720636300764741676) (lf 1098966279136378888) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801155093) (lf 1144021517400522768) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 864774697781821464) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 9150666023434607001652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 7674728317161321299980) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1089541) (lf 1974465) (lf 1071953479075741744) (lf 1089541)) (node (lf 8191210140627843072142) (lf 16644333688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575585) (lf 1144019866924613660) (lf 12953575585) (lf 12953575585)) (node (lf 6510321749) (lf 1004380791624548364) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490135177) (lf 3277107) (lf 8560145030894435418160) (lf 13490135177)) (node (lf 10994736873683535806474) (lf 684626314640162832) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668906181) (lf 113261241024556) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 950373881993625642) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3228009) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 86871619387416) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125265038) (lf 14227865684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 8560090965708674318344) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954862087250813060) (lf 86863767650332) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581209) (lf 864777994168942620) (lf 1581209) (lf 1581209)) (node (lf 778263) (lf 954863183003811894) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 87970460565518) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 1071964474192019524) (lf 11074117765)) (node (lf 1368227) (lf 918841538581725238) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 1117009263874179100) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517712) (lf 950352989393338382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3522881) (lf 1044939574403203134) (lf 1155085)) (node (lf 7315234859) (lf 6641539514444890226704) (lf 7315234859) (lf 7315234859)) (node (lf 13893214411) (lf 102266661453876) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 1004410481794383934) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 114910844559503) (lf 3178869) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412517) (lf 113259898847256) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 819754094670823476) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 8781289767206029213708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 112163272884252) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 12214255644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 9371900854828492554298) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583256) (lf 855771900063236116) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 792723701618835492) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 105564055797824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 139648580960286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 122606687879206) (lf 1876131) (lf 1876131))) (node (node (lf 774698310208405636) (lf 3490127) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 9150395787665754980368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114897932) (lf 12214599734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 6493893499862860808200) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 6863008534118911098904) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579089) (lf 8855301945472603127860) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986896947) (lf 6272631652368769122316) (lf 7986896947) (lf 7986896947))) (node (node (lf 14563942553) (lf 864777994168983582) (lf 14563942553) (lf 14563942553)) (node (lf 1423172670513840156) (lf 927840484519739420) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 14564368537) (lf 927847082797678656) (lf 14564368537) (lf 14564368537)) (node (lf 8523833451) (lf 801722104780570644) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1335429) (lf 17114816703) (lf 792727003643379754) (lf 1335429)) (node (lf 10551960982613777399822) (lf 13087801408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 954865381221548060) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 1117009263874277460) (lf 1810587) (lf 1810587))) (node (node (lf 9731907719) (lf 3326247) (lf 7674728333653995716650) (lf 9731907719)) (node (lf 1450149) (lf 1144030866671910996) (lf 1450149) (lf 1450149)) (node (lf 57730333810761) (lf 7822284265248361283614) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 950357388916310052) (lf 16443580645) (lf 16443580645))) (node (node (lf 927820697673220230) (lf 3473761) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12953460881) (lf 10200776728) (lf 12953460881) (lf 12953460881)) (node (lf 100949364644900102929432590) (lf 112163608428616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 7674584199774221926408) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980840616371454885892) (lf 10201096216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282405017) (lf 918817893310365720) (lf 12282405017) (lf 12282405017)) (node (lf 134704738771093) (lf 7527109351664846848054) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114389) (lf 8781587004781436207116) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1044932980823097394) (lf 4630585349)) (node (lf 106113677910161) (lf 819754092724666420) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953460897) (lf 109957605818396) (lf 12953460897) (lf 12953460897)) (node (lf 6241820701) (lf 1004393985764278284) (lf 6241820701) (lf 6241820701))) (node (node (lf 2885787659) (lf 3522871) (lf 8560172052492199690288) (lf 2885787659)) (node (lf 837764100167843978) (lf 9663905808) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035209) (lf 136350985551916) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 116009886122026) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750796) (lf 3195245) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 7084261376612771282968) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 16107044960) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788341966) (lf 855758703239348232) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1677910023) (lf 1335324) (lf 1677910023) (lf 1677910023)) (node (lf 1116998272919437464) (lf 86867861291036) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 103367511432038938879508502) (lf 7379562422871689527354) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130791) (lf 738668411462385678) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 1098992669026058320) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 1116999922186387510) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 139646433230876) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 122605076840462) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217707533) (lf 3260741) (lf 1044949470007853136) (lf 42334217707533)) (node (lf 7315267629) (lf 98965710602256) (lf 7315267629) (lf 7315267629)) (node (lf 13893197963) (lf 113261777895476) (lf 13893197963) (lf 13893197963)) (node (lf 16712016103) (lf 1071972723750453328) (lf 16712016103) (lf 16712016103))) (node (node (lf 97317584773261) (lf 3342709) (lf 97317584773261) (lf 97317584773261)) (node (lf 7852171285) (lf 136349643374616) (lf 7852171285) (lf 7852171285)) (node (lf 53331750363153) (lf 7084387492795500675124) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312604388730732592) (lf 738678309214519308) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573011789929414664) (lf 10939531292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 13690830876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 7527172407557188288576) (lf 1777753) (lf 1777753)) (node (lf 16712130793) (lf 1071944682177413140) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 9002812838871671652388) (lf 11208417415)) (node (lf 1324114368157466630) (lf 1116998271643877440) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 98531217785703672605851654) (lf 7379508364282998194206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 104464342736958) (lf 1892515) (lf 1892515))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 837748701971038224) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 105565599039546) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 8781316786604770230280) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9150404799263056248856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1080978823360118928) (lf 9150485879449511854132) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577880243) (lf 738667311950757900) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378251) (lf 954870333990141982) (lf 1946378251) (lf 1946378251)) (node (lf 35738356244535) (lf 1116991671687872540) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117012018828214424) (lf 954868680561950784) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 2056427) (lf 8781587009179482718228) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 1044928582776586282) (lf 1335431)) (node (lf 88521357615247) (lf 14228676692) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019871287689374) (lf 1144016568389681180) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1728715) (lf 116009215262728) (lf 1728715) (lf 1728715))) (node (node (lf 13490004103) (lf 3326251) (lf 936842188229836842) (lf 13490004103)) (node (lf 1908901) (lf 139651063988320) (lf 1908901) (lf 1908901)) (node (lf 99135754527527676485877768) (lf 954849988864278558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 950352991003951142) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 900803493189877784) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 116561923440716) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666995278) (lf 6494019600652427411464) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117108257235077) (lf 900827138058944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711688375) (lf 9371900836136794882072) (lf 16711688375) (lf 16711688375)) (node (lf 8117540287063797563540) (lf 9371783759039157452854) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 720657313769357326) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 882809991307231294) (lf 2483200005)) (node (lf 105563922088080) (lf 954870335466537012) (lf 105563922088080) (lf 105563922088080)) (node (lf 1614019) (lf 112156629106716) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 950363984375562252) (lf 1810637) (lf 1810637))) (node (node (lf 10403029131) (lf 3277117) (lf 936845486764720176) (lf 10403029131)) (node (lf 1053944578863022218) (lf 864770297587531792) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 9150404810258172526636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1098994318964588586) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417992845) (lf 3342701) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273753084066) (lf 6862963498122637312024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434569) (lf 139654083887216) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 9002893888271801679880) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 107214463729692) (lf 10268893331) (lf 10268893331)) (node (lf 3959840811) (lf 11543085084) (lf 3959840811) (lf 3959840811)) (node (lf 2023641) (lf 864793389479493690) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 7674701296663068655630) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 6494019616045590200356) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 900825489529700416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 98966650126366) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 950349691261059092) (lf 876647) (lf 876647))) (node (node (lf 81000834017453136398098436) (lf 3424585) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 112159850332176) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 136351522422836) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 130856849883244) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114909770817673) (lf 3424633) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443154611) (lf 7084360455804573614104) (lf 16443154611) (lf 16443154611)) (node (lf 114912858317001) (lf 837768493180338228) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194321) (lf 801728703997820940) (lf 16175194321) (lf 16175194321))) (node (node (lf 1261056275853246472) (lf 136350381572124) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 3959857197) (lf 16107044892) (lf 3959857197) (lf 3959857197)) (node (lf 6510288969) (lf 8855337980866691924032) (lf 6510288969) (lf 6510288969)) (node (lf 2040053) (lf 7674584206371291693076) (lf 2040053) (lf 2040053)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 936838889694953508) (lf 13745036271623)) (node (lf 15503646887) (lf 927851487487967304) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 9371756724247253647390) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 122608701145156) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3408215) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446929) (lf 864770299735310352) (lf 62126769446929) (lf 62126769446929)) (node (lf 990906280989769924) (lf 12483035194) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15772246187) (lf 792721504474628104) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 878288798419763216) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 837753100017549336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942163) (lf 927840485727911988) (lf 942163) (lf 942163)) (node (lf 66528306159701) (lf 765688909715030028) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3959676955) (lf 918828892922937388) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956087) (lf 900819985864507420) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 1080969471202164800) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 855774099891798052) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 155655) (lf 14093884496544902529118) (lf 1071946882005975076) (lf 155655)) (node (lf 12550627467) (lf 13087703092) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 1080963973643681820) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 954873078608461896) (lf 614427) (lf 614427))) (node (node (lf 40133852274697) (lf 3260709) (lf 7010555475006696325162) (lf 40133852274697)) (node (lf 11208532105) (lf 954875284275494988) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 9371765731446508404766) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 14161281132) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 3359067) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333661712) (lf 918813495263854608) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 990906280989720716) (lf 112163071557696) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429734148749317144652) (lf 1044923083607834632) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 15944596496389) (lf 900827137522073616) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819292327) (lf 7527136356769936703512) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 9371900851529957670964) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 792710507479302156) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335443) (lf 17114800321) (lf 936845490254381104) (lf 1335443)) (node (lf 8191075032088930599054) (lf 16107044899) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581247) (lf 105559559241756) (lf 1581247) (lf 1581247)) (node (lf 2056347) (lf 1004417075240370184) (lf 2056347) (lf 2056347))) (node (node (lf 10268844169) (lf 3162419) (lf 7674647272159237783600) (lf 10268844169)) (node (lf 1044931881714614408) (lf 6715299469142098378768) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 119311039013061) (lf 100067101294636) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 950363986388828202) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3342691) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319406406334308386) (lf 1080947480969052184) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297862) (lf 13825212494) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 7674638242969750470664) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087250813074) (lf 1116982327987077144) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482905) (lf 9372062965723380514840) (lf 1482905) (lf 1482905)) (node (lf 974937) (lf 864791190456238134) (lf 974937) (lf 974937)) (node (lf 8121147507) (lf 882793497424855054) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 936856485370658884) (lf 11074084997)) (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 55530505183301) (lf 1080977167783411740) (lf 55530505183301) (lf 55530505183301)) (node (lf 1827023) (lf 1071979316256817164) (lf 1827023) (lf 1827023))) (node (node (lf 13624270987) (lf 3408193) (lf 1098975073887158320) (lf 13624270987)) (node (lf 3020251173) (lf 1080943082922541072) (lf 3020251173) (lf 3020251173)) (node (lf 5167996939) (lf 1116987273641721900) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642313) (lf 116010288775216) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059465) (lf 3457393) (lf 114908697059465) (lf 114908697059465)) (node (lf 3557187621) (lf 102264782405656) (lf 3557187621) (lf 3557187621)) (node (lf 53331750395977) (lf 7527091336166825705524) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 720654015100207116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 107215269134364) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 954857684640038940) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 918836585008037946) (lf 1827015) (lf 1827015)) (node (lf 66528440393833) (lf 765699907515662356) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 7231916400593078714404) (lf 9597689991)) (node (lf 15369412773) (lf 954868679756480547) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 10603986974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 116009483894820) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 3408207) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 139647641436176) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 112162400469046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 7674476113383164837896) (lf 1925227) (lf 1925227))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16443154597) (lf 8855247886883911794712) (lf 16443154597) (lf 16443154597)) (node (lf 132505178595473) (lf 7600923348458071916596) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367650955440) (lf 87970326347788) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10268876937) (lf 878300893987373086) (lf 10268876937) (lf 10268876937)) (node (lf 4362444829) (lf 864790088797028380) (lf 4362444829) (lf 4362444829)) (node (lf 8120901657) (lf 8855355995265201438784) (lf 8120901657) (lf 8120901657)) (node (lf 2040025) (lf 792714905525813268) (lf 2040025) (lf 2040025))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 882796797167697958) (lf 1106053)) (node (lf 1302559) (lf 12885426211) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 900822184887795740) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 1080976068271931468) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143287027277830) (lf 3211559) (lf 792727000153718826) (lf 9740205143287027277830)) (node (lf 1368201) (lf 116561319559252) (lf 1368201) (lf 1368201)) (node (lf 57729796874309) (lf 7379562407478526738462) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 950352990869733412) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955783) (lf 3375457) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766673) (lf 1080943082923098128) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465414) (lf 131954281152576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148748914294828) (lf 6272631650169745866760) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 46732801187861) (lf 107212584484888) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 9150449835259330035736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 9372026952319524274228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 882782500026875916) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 872488965) (lf 16712081601) (lf 1098975076840013872) (lf 872488965)) (node (lf 8191210140077751713934) (lf 16644595832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953460897) (lf 918844280247222300) (lf 12953460897) (lf 12953460897)) (node (lf 6510321741) (lf 116009215295500) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 855780693471903792) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 8855121781696298680336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119310502109321) (lf 116559775957036) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 1004417077522071594) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398541) (lf 3309929) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945179827) (lf 6641539518842936737816) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 131955623329876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 9002812823478508863496) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237015) (lf 89620801110044) (lf 1237015) (lf 1237015)) (node (lf 2040001) (lf 918821190502694940) (lf 2040001) (lf 2040001)) (node (lf 974919) (lf 1080963973644025910) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 1071944681774759950) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 1044949473497514064) (lf 13221601413)) (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1144030862041055260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1004399483456716814) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 3547567) (lf 8781695118660283990078) (lf 42333143932939)) (node (lf 3288703013) (lf 7084261372214724771856) (lf 3288703013) (lf 3288703013)) (node (lf 15772262603) (lf 105565196386356) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1071979319612260414) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 88520417976457) (lf 3195253) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 116558433779736) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 8855256909476329340980) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 720657313635139596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6715326495144419672198) (lf 113260637044764) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004372998078618) (lf 12482723868) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 1080966172667281466) (lf 1630359) (lf 1630359)) (node (lf 1693419988264484952) (lf 936836693356052500) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 8781442902787499622436) (lf 10134610055)) (node (lf 1368103) (lf 107215269396544) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 6715425577628246376478) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 116009886548010) (lf 1925351) (lf 1925351))) (node (node (lf 918813498284261508) (lf 3539279) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96768634470540) (lf 6863008529720864587792) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082885) (lf 131953610063926) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 7674485120582419595272) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 9150449850652492824628) (lf 132505178546321) (lf 132505178546321)) (node (lf 8255332403) (lf 6493992581253686394892) (lf 8255332403) (lf 8255332403))) (node (node (lf 7969714099905612644488) (lf 878307491057238046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1423169371576303644) (lf 954862082686615580) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 16711885001) (lf 8855365002464456196160) (lf 16711885001) (lf 16711885001)) (node (lf 8523833403) (lf 9002812830075578630164) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597573) (lf 17114783983) (lf 801734202898137130) (lf 1597573)) (node (lf 10551960982613777367054) (lf 13423370312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864796144299327646) (lf 102261024309276) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827019) (lf 1144030862041153620) (lf 1827019) (lf 1827019))) (node (node (lf 110510650499207) (lf 3162411) (lf 8560172049193664806954) (lf 110510650499207)) (node (lf 11879620745) (lf 131954482479200) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874249) (lf 864777996316704798) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 1044951123033391140) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764490) (lf 3490145) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16174686353) (lf 819738698689249304) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 116561655005256) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 738665112927502344) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83418980840616371656237060) (lf 13087473688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711606453) (lf 8855355973274968883224) (lf 16711606453) (lf 16711606453)) (node (lf 121510330671253) (lf 7822257256844736544822) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114357) (lf 1044912086612508684) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 97867273175090) (lf 1409392645)) (node (lf 864779649745617040) (lf 837768497676632116) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1597507) (lf 1080973869248479260) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 950352989259120652) (lf 6241755165) (lf 6241755165))) (node (node (lf 5033271307) (lf 3178813) (lf 882802291236175920) (lf 5033271307)) (node (lf 1053944578930204834) (lf 810727101253779472) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769540) (lf 139649520484396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 122606955888682) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750792) (lf 3244397) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 9150296712871999160344) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 16643981408) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144045712696983758) (lf 8781505937789120135176) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691192343) (lf 548892) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 1080950779503951900) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 7527136375461634375738) (lf 1777875) (lf 1777875)) (node (lf 16712130743) (lf 765690009226657806) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 127554087125096) (lf 7231862348606289805445)) (node (lf 10773348927599370608674) (lf 1144021519950659638) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840344261) (lf 1144046255204073500) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1071979316391034894) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3293509) (lf 8781695128555888640080) (lf 42334217805837)) (node (lf 59926672416781) (lf 100065222246416) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634004080183119200394) (lf 116560312827956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 1071979320820219984) (lf 15638257865) (lf 15638257865))) (node (node (lf 114909770817677) (lf 3252619) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987297813) (lf 139648178307096) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843385361) (lf 7379535397975390371892) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194345) (lf 747685508469276684) (lf 16175194345) (lf 16175194345))) (node (node (lf 1261056275853262868) (lf 13087014940) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362559541) (lf 13825064988) (lf 4362559541) (lf 4362559541)) (node (lf 6510288981) (lf 7600959383852160712768) (lf 6510288981) (lf 6510288981)) (node (lf 2040055) (lf 1098966279941685268) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 855774096402137124) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 1144019869408149568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 7527082316872943042590) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 116011228725310) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 7379562399781945344016) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 109963645616186) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 738678308946083848) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 9371765728147973521432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1080978823360086160) (lf 9371846808334429126708) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16846315699) (lf 747674511205515276) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 107212987695134) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244511) (lf 1144013269854748700) (lf 35738356244511) (lf 35738356244511)) (node (lf 761939) (lf 8855392024062220468288) (lf 761939) (lf 761939)) (node (lf 2056379) (lf 765702107344224292) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1597575) (lf 2089209) (lf 93469226663978) (lf 1597575)) (node (lf 105014166282395) (lf 786467) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019871287656606) (lf 900825483422728220) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056403) (lf 122606285029384) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432581) (lf 3178801) (lf 1044928579286925354) (lf 84122371432581)) (node (lf 15637717129) (lf 1117024662070427760) (lf 15637717129) (lf 15637717129)) (node (lf 99135754527527676485861384) (lf 9150539910550412492830) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 1004399485067329574) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 918817891967795224) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 13690994764) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735787) (lf 7231889363602151653384) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136316053) (lf 918841536568459288) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499289) (lf 1080947480969609240) (lf 1499289) (lf 1499289)) (node (lf 9003002018649834406036) (lf 7379562420672666271798) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 738678309348737038) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 936853186835775550) (lf 4630683653)) (node (lf 864779649745617040) (lf 1080971125033140276) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630403) (lf 1080976068271767580) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 1004407179904008204) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3309885) (lf 8781587024572645507120) (lf 11476770955)) (node (lf 1417261) (lf 900799095143366672) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 837764095133827116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1004400585250062384) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 3162479) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 774702705234247704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 139654620758136) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946225) (lf 8560226073697495678984) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 100066497314844) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 810742494416699420) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 8855301948771138011194) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 8560226076996030562318) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4764803079) (lf 3522833) (lf 7674611236765148987428) (lf 4764803079)) (node (lf 12148121765) (lf 900827140743299136) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 100066161770526) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 950352989795991572) (lf 942187) (lf 942187))) (node (node (lf 95117487743115) (lf 3457353) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234829) (lf 116557896908816) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 139650057355316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081641) (lf 134155384815724) (lf 16712081641) (lf 16712081641))) (node (node (lf 114910844690577) (lf 3449251) (lf 114910844690577) (lf 114910844690577)) (node (lf 99517816152213) (lf 7527082313574408159256) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 8855274923874838855732) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194289) (lf 855771899526365196) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893333) (lf 136352529055772) (lf 10268893333) (lf 10268893333)) (node (lf 3959857181) (lf 16643981340) (lf 3959857181) (lf 3959857181)) (node (lf 8120967257) (lf 9150485886046581620800) (lf 8120967257) (lf 8120967257)) (node (lf 136905641238745) (lf 9002749779680795328532) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 40133852209159) (lf 3522847) (lf 8781587017975575740452) (lf 40133852209159)) (node (lf 15503515783) (lf 954873085252239432) (lf 15503515783) (lf 15503515783)) (node (lf 13893165191) (lf 6863008537417445982238) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 116012436684880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789794827) (lf 3424599) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369129474381414416) (lf 8855301925681393827856) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8117504253868195217548) (lf 131953878499386) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1126030764498567338) (lf 801728703729385480) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292339) (lf 8855274908481676066840) (lf 12819292339) (lf 12819292339)) (node (lf 1745107) (lf 9150512901047276126260) (lf 1745107) (lf 1745107)) (node (lf 66528306159669) (lf 6567833600744187363340) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10671579283) (lf 1080958476085649452) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 918834384642424860) (lf 69823350956063) (lf 69823350956063)) (node (lf 680011) (lf 1144019866924875840) (lf 680011) (lf 680011)) (node (lf 2056437) (lf 882795697656070180) (lf 2056437) (lf 2056437)))))))
set_option maxRecDepth 524288 in
private def p35602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c18f834f1de60144136869f1e823ce421c88991e421bbc139893d8cc6223c4b4891e91330d14871805106560c841db824b057602fc8c489fc8cc30cac190824b0cc23c8444c8f2b12430edc1a283bb1e620dfc19e833b0ee605e47a283551de522663308f2106560ef4190466184c20afc1958321052a3c9c1728f411dce1984795834906960c7c7798f45050a0a748c18f1b1e7e1aac13986830e9222543878891908a24f2330c32b06420f5c1db8345052a3c9c125889102f23bcc1aa8f450ee60a1414e833d1e363cfc1b7866091230cac19083d7076e0d1414a8f2704960cec1b78285053a3c6c79f86618d561d24448830087db259c446432b848a0a1478d432187da3cac1a282951e4e0a1414e8f1b1e7e1aac8c68ad304c222641728f4106920d2c34187491de63d14190832b001210e433082751e722234896883509b224cc38543218cbe0c841398389911a20d4499870886570a54793829d1e7e3d043a486831dce0a1478d86ab1c4a389c8aa8273111a223c41a8837113e24a4454891f06020c0c1cf832b0cc6108c090816d0dd23cc477781a91e860e241c58920a2ab0a1478d836f06e246047984929913e24a48c2489995a6463414e8f3f050a3c6c35583ed1e563c848aa917d0642226441b888f04ea00247a08683231d2b4e1f68f2b15a601441a48ef295a70fb47958345049609b434e834b1e8922464518273107320e444849fd849609b434f8f391e820a547938ee70a02138c4fe8ad2a31f2f0c377889d124f198c4228926a31b0a54793918b85aa3d028c4c2951e4e02fc77382d71e81461e385918389b2138c8968f38a303109c3ee9182a2f3079478249218b2a16642e984bb087e01cc29286b909050fb61a2824b07da3bcc028892104da19a486f8179068a22e25e1c6ef055524861f68ef302f201441a282951e4e092c15f8bc31e4245e4142829d22aa3c6c79f836f22fa1aac86f88971132226c33886770cfa1da43b987fb106a20dc41c8f45113e24a444789210d0a09d400480590cc600ac37982071e860f448c0918586021b2421087c523073c140f283b4a3031ce48bfc81b0e5d45f615f917ca2f32f0c1f68ef302f20d14125833b06de45568bf8f2097870fb4779817900a20d141258bc311720cea5e1cf41057e05e402882951e4e092c1df82b11e62108c5e1867d00560164142829d1e363cfc355874904ea0c04885c88d12ce227a5e1c17900a20d1412590df11730e7c0d143ed868a0a54793910b1e422f0c15f82e51e823b9c10583551e8a0a7479f874922aa0efc79884230602228441b88b907d945563b982951e4e092c19e837f07323cc42118c0ca2a700841588340978745541a2824b04da00440098bc3068219dc15d4bc384960d141369153009a3b9c14a8f27077e3cc4105835508463d148c083991785454e0268ee7052a0b4c793510ba2f20dbc885834522a64606125869d0ee609b4009833ea2170a5479382bf053a3cfc7a086ef0d061d241558897106a24cc885517f857e0a1414e8f1b1e7e1aac139888f106e22648bec2ab22f71bbc7a05179852a3c9c142829d1e363cfc3558273111e20dc44c8f410dde0b141555177911e25a444c517582de0c928b9c83d115945c621e80550d3e11a28b7c81b106145b621e80550d3e11aa431c88d04e521064208862a2d7259c44b5169911e141e4b488a88a03141c3088500a2cf13442815165803611ec0d491638be212fa49dc70d10b3036c49d890d10b145864ab88d2a2bf1dcc1a0515d926e456e4ab8884a2b31a3401e825ca2af1bf406582baa2ab1a748a9c3551e8927f606289fd04da199c15c515190722484331514f818a453637c82b8a297225c4b3893295a73b9c17a8eef02ca0484569514990b6451e4b7887682331a5c3724117822e006408c51458ee60d843d1514386ba0dfc1da4b699e2a0d447794aed95da2da40438d749e7b0174355827491bf10e40208453089e237c247858b1de5237e7a2848f1e7921260658628908f25844b188471092237c436849d03b316c40ec51419292237a89fc2fd16a5445e3239116a27b02fc17180ec895b12b425185d2a2771be43984e3d9c7a38fc2e951398df60ae289bc3d3226b1ff43fd867ea26744241179131840200aa897c47908f60a02260c6ab04ed12ee26085bb097544b621e85990d3611b2895c819106144a637b86f50c51449e26986290dea14ba892c91111ef25ac47a48738c6a163c10688f712be21ca891c631041a193c890c87112d6244288fc4c509cd447626a852ea2373d5414a8f5a902319242e988110c5123b642488ec8b5b16cc2d68808a233191c23b84cd0aba14a288bc4770a5944563fb8802a227133427e47358df20af2399c7350cde1cca888c87712de2192887c809221b21f448c8974879b1bf431443cb879a189c1e5510b8dde1c22884c1c503fe08ba883c6950dc944168828c1707b22f22882c3db07ce32fa881c2fd0aa2034c09a51018c8a07cc87b50ff840608a287ec31f06ed43ee05684bca1f3179c3e650f787f643c287ac0a703dd43ce31f85d70c5a1942878c1b9042543be317854f09cd43b67a18f410e7e3c9a875c63f0ab2178432a50e98c5e18fc2a790e78bc21932872c0bd018218a2871c67b0cce014413650e1848e0eec15550df82f20cfa86ec24304b1) (ReplayFast.packedGroup 6 0x1c3c24284d908c922a639d80d88583001c78a86910e721d7c16048378e76455232bc47b005510263b480071e2a090c348803d04ba221c4a089510f090b067a180d91e81095621c858b08a102ce79380b308120edc1c08251000e3c5441b825505020a4435d8f3f1e861a243a182c11e420efc79882cf0cad0b0612880071e2a090c16086f30556226c4ab888504ae09641a2803d21be3bca12ac38104a2006c19f834504aa2204442896712ae225c45d80071e2a0b3c8c38f40906f0edc1c082511c4a389c33883390eea1dcc19982811e8a003c03b807500e2174c77789551e420efc454883692ab001c78a869104860b0405c82a91136255c442825706ae3bcc0f481a2881302cc1c08f2704a2001c78a8243081223048ba82bd1e422554338877305023d1400d80710d220cec77783450172095c4408967112e45ec1564955881209441c088c1057a3c848ba833d0686006c140825505220e9435186bb11023cfc7a189670e861bcc49f86570e363cc440284189183094433786770502006c1a1483d8de6438232bc2550846220c191830088130e041b5c251003200841408671068502ce79380b312ce220412ac0071e2a090c16782251e8a0d747a0868d04ae09645b4802d008205e44aa8f38844b090c348835304ad02ce78d8f2704a2001c78a824306d608941a2835b06ba3bcc7a282cf081202cc790918d07763cc412a8f430d5a1bcc41e4255884e4602059c0071e2a090c79382cf007a09544428957126e1a4405986f90cad02ce0038f1504863c9c167803d04aa22144ab885711823b9c10580b31dde031415e48c1817e0af232bcf411e8643b406cc6e90e1102ce059812101b110260038f1504863c9c1678ef3007a0954442895711763c6c1db918d21c63c821b5c8c1112e223412880071e2a090c1b78f2b06fe09c435186570cba1ab47988001000a01847a18eef2316096415688831e4225a437c80c511420af41db84230602102439c88050e5d089678d8f2704a2001c78a836b06760cfc3b98f45059e001c78a83b70486463479083bf1e62108c1a98224a31b225c44682ab055219740028274a1c70edc8715187876e001c78a824317863c84871c3bf1e62196621183ea86d7225c7938251000e3c541218021002600a40bc8ef3007a19641b5833d0cd219dc3b487731e8a1a441ab825b110a221c4ab8941126e25448ba80071e2a0d5c3488f4121c61c328bac0071e2a0afc16082bb1e410dae0038f15059e0edc0038f1504860aac79083bf1e622da41b54659800e3c540bc8ef3007a225c4468f1b1e4e090c32c865d04ea00148ba83b7230e3c841df8f3116d20b3c211825b110a255c45d83eaa30f090c16082a8a2eb00841288f410dce1bbc896c2bd1e413cae0038f1504860dbc1c082731e3527fe2f485d293fb014c4aac599035524b6121825492531a2486e48ad80a644b2454c345049a001c78a8b69068e0d4c7958f4507021dcc86f4007850a001a422c84512a9229e4ab892c906b081c102802a800f46340038f211e360a5414e8f3f0d56229c41e883512663c9c7a087490d061c22453c00722f63c8241ec247111a225c13a8005055920ce4b789588cbf1fdc1e9465b906600321b8c3b707d5001e1258007076e197c37c82bd107a0b9432f86f90cb603141b8483d8cbe1be432d8007076e463412582bb002202fc4fe465f850a3c6c122829d1e7e463414a8f271e861d0c32f825f06ce0d647a28f2b0d0a1dac7a0876713fe455232dc00704be0edc12582b686431dcc7a24007800e3cac1ac865f000e3cac1ac83210cb60b941b8432186b20c8414a8f270496031439a83bf106f3cc41b5c423044b333c2198f04800f08941b5865b0cbe0b9400383708cbf0a54793829d1e7e3d043a483210ece336a1b8cee706420a547938eef02ca048456a4007850a3c6c00383711e620dbc213881b083e0884782465ba31a0c84652436b850a3c6c122832106ce0d947a28ef30ed605bc1944007844a0a7479f82851e361aac122918d06420a54793824b064e45d4192865b0cbe1dac77980071e8a01441b582770d3a09b444682e5106a3d0477389330e92461a112c29d1e7e0a1478d86ab048a22a441b888f044a3cc41b88272844b0a1478d829d1e7e1aac4548837111e0914112836f04e508961428f1b053a3cfc35588a9106e223c4538835113e0c74122918d06420a54793824b1c4a09d402c80611dde031441e8f4506ce33345038ca5078609840158f410e921a0c494830302fe04741128110907b0a1478d88a9106e223c122829d1e7e1aac13a80611dde031400488ad107a248c4538835126622dc44f918d06420a54793824b0d0a1dac33186e705720b947a08ee70e920fbc38780d30605464637d8628a31f255c49b5189929e25a449551858bd2167a8c1c967114d21be0ed884b909621ba8c0c81b083145f6311850292a71e1c0ca88419082254a871c78709b2438a8aac6e90d4a1c24331893312ce2472871c5870b1611b479c4ad3887a11b2490c0770ba5235646a889992822542330c4d901dd0cae3848301126a0c8e4b488a0864319841958321076e0d1412583230d3a09b4009805122be3bcc1a48f2a86471984195832104963d141918f2b12420d5479088991de50c8e14e8f3f0d0a0a1478d86ab0cc20cac19083450496)) (q (ReplayFast.packedGroup 6 0x45d68ba8876a347178431f81fd2316084a8d0c6490ff2104c40e519f821614a28cec57f0c72167a8cdc57f0b3d466622a859aa32f158426684fea32b130c28251938afe166a8c6c919122d462e88881d6a30f06cc77751818e221d4a8bfc5a90ca145ee19683caa2f30cb41e747938c861e4a8bac96f121d45560e582288f271944487896f10ee25b43c9512d8402040c11349518bb615ec4a848b5919e22d2876c9171232232a712c62d1c49438e48790e192de25b27a2c11f04193ce632187af07fa2022712c18d1c493cc6101864b21fe0f3c0e281cb067d389e0c78e269e57243c8794f278c861ebc20388089e37103c0e590fe9e2b17843284ef388ee12fa777c64507ee07f41094e278c6a38962bd85d70b222da689290f292a316440eb88f591ea25ac4334793842616cc404478b8f161e4c33f487d923221f2438c96b10e1237e3e688d7922e24644b148bd90ee226e4b788c4912f06fc87f425980820962446c63908aa1672442c5e703b51afe05f914c8d7b1afc35e85d290db1be439747698cee19ec0be83408de7012c07946cd8d1a1c2a330c963123221b21f8c0bf01d90c8e191888281eb032431440f181e2004407a40db84a2036a190c6f3016909e603785d282db250445e40db82f20d8c8af40b581720ab2059c221082d02c606282b8801302d41c08f1b06de02cc0038f15001202c406d888112ce22340038f1504860a8c33040db800e3c54779803d02d900260038f15048602d41b78f4105b61da44408967112e0e0478d837f1e6222341f88f2100120f24196833506423b9c01c8889121a235c442895710ae24dc346889b0d9a237c79c84e301b60014386865d04f1237e02981aa9137001c78a80391e821a342c384091e7216642cb88028ed3001c78a80b500120cd4196876900720c847734769800e3c5416d846d8d1a4372204c43909c6114a190c04b22f2068a05ac0071e2a3d0416d80071e2a10247738039016a2da47a2869100120edc128824306420974442888712ae250445d895107de082c3668ef30b0e0d6c86f87690f0d10267a080071e2a02d45b48f450d2200241db80b3048611b41718f21064210247a080b308da0b8c79086ef016a2da47a28321000e3c543488009076e090c00182af1136255c442825688db02d45b48251000e3c5446f802d008200f479c8ef3087a0d6c86f86690eee200c31e863b08d92f0e31490e51785237e05a832111bd2f0e27980f291bf001c78a80b516d23d1434880b304860974444890d11ae2f0c79080bf1e0a055489e80f10546013c02588de978722044b388971e82001c78a8009076e090c5e144098dde102412e4b6984a20d743b9833e91bf136479c88df1e7d255648688d68d9b082c7798f0506b607940d3432184a2001c78a834506a60c8419f44c187da22020b6c16d1c4910264408967112e0aaa0b6c00712523c5205ac0b502da3d02160c479097d05b60bc800716d23bcc009802100120edc0598f1504861a348ac888512ae24dc45d83ef04163c147738155227a03bc79084d90015002605984310166001c78a800904a21b3419e87731e8a0cec0bc8ef306ae02d420487c504861a4401e825d110e2504430817d02da13041da820b03a23b9c16081928d9b0e0478d836f016a00240598251000e3c544aa8f4522be05e47798b69007a38940038f1504861a2435586cd04b9255605989551c4b0a8c79f4955800e3c541c08f1b06de02d435582250d9b22044b386cc90c705e4380c04b03451b360038f150486218a330cf3f0d5609ca260c0b5001202cc12880071e2a090c19e833b0cd219f43b9801302da05e47a28ef30d2200f41ab825d1106221c4b48941125621840ca81910b0e162c0e88f39076a11ac3e282a30516121479f8f1b0d561b3205ac00701623c52004c0071e2a0024058c2db1e8100260038f1506ba3d14348835b1de600f41a280b304a2090c12e888112ce223444b80b5001202c41a1836f06fe0e047988f1b07e23c8417180bf05690fc61dd82ab0552197400282788163001c78a82430d220d1401e825d110a255c49b802100263c140aa913d01de02c479042c18052004c01080071e2a090c348803d04ba22144ab89371c4a389c2c3858b1e720b047908f411e0a1bbc0aa86610e190b0617183f122ae199c37d846d09f618a2058c4d91e82002e377870c80133b9c1ad8ef3041602d40038f1504860d747a28691068a00f412e888712822184442895710ae220c4b4892b1102259c48e80b304a20a8c14583931e7e3c6c1a186ab002600a40b681950b0e162c79c80090cce1b9c236846b09b2121406d86cd00161df433140098b163ce42c386ab0416001c78a82430d2200f412e888512ae215c4418969125602c406d84d908da119c33284851e821b34365877d0e72002205ac25101660d141ad8ef306ba3d1433486710cee19f43b4877705463cfc1458f1b05823d02058c0b1016a44b2160c0071e2a090c348803d04ba22144ab893705821aac443894112a2220c4b4892b1c4a389c3c385870b163ce44aa80091dce013c23684d909f61c3487286ef1e420fc617182ba8013001c78a8243007a09744428957126e22a47a186ab1176215c4408967123a223410583ef07e2130400480050cc61c0406d44c1800e3c5412184c107ea45fc79849558d96) (q (ReplayFast.packedGroup 6 0x469248bc63f122d211e2f28846929f003c8b249498c9644ca439c57b10e5250631f9122927f17c491949358bbe472a498c647224d249632391b8924718fc8da42598d26096248fc63f239922a634188a8816b091405a44098d16102248cc02322a519561219158842b191410a4271848a09c2194c63f0ca90c9e1248326864b092419442ad84920c9213ac24504e909ce1228272848f091c15642a9848e0aa2157c247055d0aae12382aa889f10e4227445188721142229c43908a5095e121825684bb090c12e45118c8214422c8c57b0b2116362bd858c8ca718fc32948098c86202210cc645043108463228210842f191410b480b8c86202a403c643100d203e321880e8a2b190428a450f8c82143a289c6410a25096e121825a91b7246446d485192ae2142481c969120524764b4894e91a325a4468488392d2220a486c969126921764a4885c91c3257c470490192be257247fc96b11fd238e4b588e2918725bc48044cb9186132a485c8c31261236646188d890a72434429486192822182483c967120d11d64b384748cb7259c32d490992ce24fa331c9230cc5241e48e8662920b24943314903923e198a305c90b0c152406483860a91ff242430545b5920216d247ec9050b69238647f85b491b7240c2da484391fa16d2265c8e1099511d646d8474801b210c006483b9076003292bc7a923f31fbc0fe91f8a4ab1aac13bc24504ed193631f864ca4a706e4109c645042549462f0864f8c7e193a927c3bf056e19dc15a8021068149361ae877302f60e0c19f51998bd218e48cc480d8c862032925c7ab21f143de32290f688b718ec22d52278be2489a44bc64b112d0c8612383208163093c05846bf849e1afa8a2c69d2289457e128915ea25f093489752498d7644ea89cc24f22714476323911c8e6b093c39a426d849609b2232c43d08c911ae21e846a8ef3160c3bc417f8b0a05fa140c24d05010ad612782b48b4715fc2d1459d8afe16722d0c57f0b41135e22084d688cf10f42334469887a11a2294c6470a51120e21f8482857b093c15e42b7849e0ada15dc24f05750ae612782b88a57191c29545278c8e149a296c6470a5914be323852e903b192440e434184a20d021a1c25106850cfe128833e8677094419d433d84a20cf286fc25121bd08b6325822c844f192c11350ff8c9643fa114c64b045108ae325822aa3ef103c8fb5157849e455a884c64b2211491e0de81ee845f192c117524588f2174a921c2110c0e1442920c4770aca12fa91fc4c509c9439e2f0863f03b646a4873523d899a140a437c86f1235468e0d991a2a47744b40155239a3b61f3222dc57f0f3a116a8c7c64708ee174a896c64b2259234e8c788d29e2b18fc78a52378206041c0155235837e471a328c63f0ca148ce2b780a903de173c25f52318c8a06cc109522f8aa61d4a44dc89b084948b60c0919aa4571fd43f9867ea4531854313880291bb257c46e48cfa352074a43ac8cf10e9489e0df8231015207ba912c3db1981488e1ed8ca8a4431f3c4ac896d92de190c4b688089157255c455521f8fde190c20187af1011487631887ef03ee10143c9c7930b52169c887521b81a63d8a8cad1950a1d467e32584770aca467a90cc7ab0f9d47162f691c4a42f039c015458f8af6163a90ac4c509d5484e0c486350f062542908c18b12a122f632288bca41f16cc3e7520d88e212728f9c63723e521de43b896f12b21f3a8bfc5eb22fd482e2228498907f0034486883ea41318c40f991b18c8a46c28e2c7a12389481e1e58207229b093c8a652058366075a2cfc57f0c76167a878c645080e43c2901c5cf03dd217e467885e91cb25bc47252018fee45e20eec04301d9074e0ee85a903a545fe2bf917ea3fb15ec2ec818f0f0618d42c851998afe4662446c57f1119251e4a489468b3718fc8fe445b88b6166a8c2c57f0c761e848c2514f8f7e453c8d0517f8f2a45fa8e8c5db23a147162bf863b238947fe2b19116a3fb475c8e651fb8c7a200a8a7c7f90822080c8a791f6a3f31014887c643221d47a62f391e8834347843e6419b8342066c01551f78c96072c101822ea3eb18ec40151f381a608328f8c4cd0c5147be3128504a3db1f341aa81d6a3d7177c879878311bd47a60eb86610f99479e8db87c8a21f443c10951e58c2618541e751e38d8e1d4a78dc64b1e3522f610988bd0849455630a860d22a9478647b895a8127027c049802aa3bf1e0c3e6483390660dda457c96f115d47764ad87cc906720cc45751dba1c2256247dc96f11f616d28ecc7b90f7a19fa8ebd0ed08493c9e3048f268b3f17b42cf51d58ef61f32466c8cf119923ae4a488eaa3a715b428151d18316075a8e7c7ab21f947362ef86310ca1472e31f87ab0fde100c40490e30ca1453e8a783d0a3930dd41bd81710651471e325841321fd47160cf859ea387178c8e0c6c70f9d19362ee85530c9946fe0859118a37b160c31451bba1ca00aa8dcc5670a5946de2d7849ca367192c8d951b58bba155432751b3881643fa8bfc63b0b3d3c563188f14922f2314465896f123221dc48b917f042546c678a81b31236084c43fc8cf10fd46be1bb88b192be22c28d6c6310bc23c548d5c1d72353244c434c95f10d11ec63da87b10cfd469e18e83cea34b2314465896f123221dc48b82130bfa194244dc89b12d9) (ReplayFast.packedGroup 6 0x2e6a9ecc777067d49ee0e4927a9fd30d1c7f453d78f561ea460553d584c200aa46dc8db0f9d16d68a085b4a42318d40db9210a39f06e48e753d390fa22ca9e8c3471f85473e20091cea79f04947d853cd8dc215bc25d53cba7960b3c16382d91ef14f2e9e58f6f059641729e5c2c305a63db29e4c175039d4f1e33887a2a78b1a7413653c3a786317c2028ce0a787100c2038c60a78302ac25d53bf9b5a1e0c6a64b998bbe2e628c5c1b3231648c29dec05315a54eee3d78b74a77317ec32853b7901a438c32753978fde4e5a5ccc5d90bce2e62252c4b3094a174a35ac6b50d66174a9dac62d0b2138565cd85e11c294e6e47184eaa0774e6c81d53b38f5e25b64b6864ea7370d2c9cd53b1836e473a9cec1b703ad40ee9ce903aa75f075c8d48650a75b11142c753ab8f9a4ea646b864ea74f1ea43d58b76a74b1ea43d58db2a747179c48088690f9e16cc0eb53a1879e44e41e5539f836632129cec34720114e6e1a98ffaa73317f42fd910ea72f46bc404430986120bca9cac2b30cfd22d645a8976a72706dc8f453918806473a9c7c5bf04514e3692591db243d46be8d78970a4731eac91c921e9e8f3d1c775812b1f414e2e23b8563097d4e262ac8652a70f18c40f982d304194e16448870aa70706240eb5381880e329a4b6c96d121d449689291fc835b18f427e41a7835a004c0d3537f8a9e034c4a04f458bde1b7425b4875802202ba24ec1b303e6176c0c58635093a164447988f9228e21d47a28210924f06244ae400d91b20032265c04d01d902de21c90e10c6a15ec0fb87ef041a230c403803b016e136c2654713818a00aa265c7150e26132a03ec1db124e01f4006537d83164dee0db895ca6f306cc9bbc18b12b94dd605f82b8a6e74b14487537186ee22bc432536f888218a29b6c62d0c9d4dae3938526a6d345d4879510da21a20329b3c6c30ea54d962668504a6c717441175361810e1b1c330535f880207f4487914724a54d7637e80cb05714d6e45988b110fa4d664b88f26a6af080c900535583fa10143f78792a6a7013413653518f521f329a7c6d70db619fa65ec1b719794d36196934b8ff20f3a97dc0fd25f6144a9a4c0fd04214d1e12e934591b2222a9a1c72b0e5219fa9a0c1f321e14cfe0f98212a67b120c2e9533b8b1a47843e448db91b6258a99cc8e112e145468a888baa66f1344282533590fe2592890d1210ca14cce4b1918d0ca14cc607e8fa8a65f02ec076532d8ff22072995c565265311dc2935327813207040f753258c0a13aa8e6c90111ba4732991d18d0ca54c862de85d103dd4c7e0278466a63b1894281531b809e4c6634d846aa62f03f410a531588e24652989c62d0bae151c222927ea50b4a142c8531180e20a02987d2e51005444e2af9112a61b14540928752a6170cdc3bc44cb8996003236cc6d90cfd460607b8125230214ba984c4cd0a5d4c1e34f8ad2a60b1eac8f5530391d62452980c71125ff14d48ca52fd880207f492952fb8c0e084297cc4770ae94bde388881ca5eb110c3bd9192a5e746a48b252f181a64b42977c1b723a14bb620a8228a5d7115489352e98c46200a973c44309cd06860d08590a4b716cc873449f8ac64a7a24ed25b0b21076624f849d0b160762955c5e50ef6168c22192ab09354b96311850484fb09f43e086c0a5c71efc20a881ca5c3019c05752d78f524b5a96fc01b03454b76475887aa5b748ac31452d983ae16cc3e652d78e2a201a96ac0f702654b4e027846aa5a318dc43888e3041a181c27352cf809603b2966d1fd0f060682965c4cf09f90cbe3dd832f0ef14b263028806a58f182440452c5a28e4384793cf2721e14b0e3c1818d23d14b063bd919aa57f19fc95ec4d30e42149a95dc203065a47dc1e783cb0ffa02c295cc6e90d061b2c38592b7921a24aa95ac6c30ecd4ace3d48806908715ec25f84bb08de110c42188f70b19198694d866124314ac6101822ea55f00840d152ad818a4532955c5b103b54aa62f5917f0f2a06048c981d508864a9e2d8849aa54b1fbc951c7a9101148b63bd922ca54344a429184d6a53f11dc294529d8fe220c294dc1b703b54a662388510a52f240c49552958092119a8f3c6c723cd4a4e267862892d307344b45291836607cc108528fa24a1632946c6310ca207cc945c90f228e0842943c0ab250d4a268718650a50f17bc3719240a50b23dc4888650a50718b43c19266a50303dc289527f8b1e23dc93ec9110c9d23b6476894aa4f707140155279845a49de1138203083149d62f08328a4e71a6c2344ff1888a3fc2938c0cd01ee058a937d1e10b1947762668526864716444a888f70b664772183d0dd06460c1a936c4c50a2149ae3038510a4d303dc10852678c9e44942c85265838a05fa931c6bb0501498647b858e920b20fc482525f8d2e11a292ec8691202179c90791d0a4b723d40ea5259828602844a451cda39a1f228d6c901235a472c221877b0b4546e68dc81daa487015434f826ca37321a48dc523391ae0ca28e6c5af0931472e36387d0a373244c19451b5a28e243c19451ad91ba240436391a5893216bc3e75195898a143a8b2c63124a145662668528a2a71b8c25d513383f248c2893c477096d448e02280490b3925be03685d292d7117c8c94969838e00aa4b3c6412329257e320924292bb18fc8d649578c7e)))) (q (q (ReplayFast.packedGroup 6 0x1f45218a4118f635d457685e9111a35e406981b50886117488f84271afe4ebc89881f5821e043401541b58c76167203ed4150bc23c544898869001a06dc0ed808708660c8c05b83a500fa178478a891310d206dc0ed808718ea18ec63b41b1809e020605d80ee80fb06dc78a89130c6218ec91685bf0bd246cc6ab8935104635da006d4151e2a244c43489011222238c31884330bc20c8c05b8587075e0e941cc8d51146628d463781b50362351c069800d0302060c0c38081088643bc27686ed098e01f43bd84270c76200c8cd8627271d02062c386311e2a24444898a33146a06c46a3800d0302240431d8080801b034c438800d25e106c678a891310d2237448086310bc206c20dac5310ab2153c2aa85431a9e351c6a292eb1a9106c631c81b101020604a0c81d30b66021c3e68d450ef646620d8c5e1088611546a28087254e439a040c5e10b3a168c2f4877b1a8a1f34043925a801b21a4a0c820d2746074c0d881b503ea1a1c0408087001901f63e887cd0d0616cc35387a700f94fde05f80eea1d317842aa8087065246a494d4c77836e17a49c9922d18ee244c874400d801a114294bd2970d954e662f08f150ca20ca455b862f0aaa2fac9c98be8a6e7093412582a69ce301442d14d858d8636126c6c5e90c7648b248ec05100aa1672455c6730cf21cc22bec6b10dca1326333873080bf208c02f44758ef6235a182c2810f7a1aec40e405f874a0e6466583af074a337418a94150bc202dc1d29373060a017c94d88691b190c160db895d1795017e08e8587179600c43d581b70bc218fc31888d71e2a060c49a890f1222244c45790e1120250843e78685060a238421d86a900be1234045884d109e11d432d891d03ea132447f87eb0f0d0c16a1084210c0215f44038e71060a228c455883927ed39c62198e70860b1d0c1825373874a337a8d3c4551ff543c60dc87ab0bbe101c9cc8f27a6e619426c6c9131e2a2f2a191c399074a0c8c6654d7b8a620ca2191d41d0862109c21994151b1a02dc1d287ab064648cca11941f25fa06e43d5863b104635ec6bb8d57080e4d6c87887f706ee07c48d34d7b8372177c2f49393245a25c44898f270ca218bc6bd54238f5648cc0dc85df2046101c4118d770bd24e4c31d8d7b0c5e1944489922d920221a491652338bbe154c91991c0a72717a48cc888d0ef606049c95421848a09241bc541f8bbe21e48a38901121e1f3c3a68328a7374e6c488541d874a20b466d541b8bd24e2a6c6c3a5075e33726bac5310a9e15642aa85431af236346ba8d7f25d71b842f492eaa833179c0eb53618bce4d82916c5e7245a492aa0bc6050a1d48b691681d6a7271eac9c95341a3264d048cd5415874a3362a09d19b232605e49a0c05303454436203910d268150462b7940f8dc212fa8edc7cd23b6201aa06c6bd0501502e2bb94070ae950262e781c90a52135401554078bd22232a02c235246d500e24588faa80319bc37253ff8096013c2ce5237a75e48da6bec5671af948de91b9131a75e08b411581c922614ff6050809500554fee05d8114a5e74bcc8e853f9a4860a9a9fbc3251e7a0de29fac5e10ca14fce0558168a7e31b2c9f7c90b11154fb62a0896ca7bb0a041534323875a0e945a140b7875a0c8c1d280b7168549f6222862d223e238c93e53db8fde25b29e8c62309f94e7e101822a9b0b16fc2e784bc816f0e9405b832319b102de19183af074a0e6405b8d51036e36149bb8bf4a6d34da492948d7a496235c78a40b7874a02dc1918cd6816f178431f8323074a0e64316939f14662f8c0c5937918de208c6a987a926ee3c540d781b1036a243c488887111ee163c219882d2366353c05b8d40a73f06dc19183a526ee2f2a6cbc47f021214a2651c0ab09710c8e9cf8d97075a2e649ed8ca30f0618b40c683229947365c9ed939f075a328c1cc9305162d4f3633b87a29ff702ac9e64fcb9f960d249e84fcb9f960d447fd5391a43e22d49c853db99462f629dfc6511226240443491eca73f328c1d78c4d1b2e328c1d783ad27b64e7a9d7c1ff038a08a29cfc3af075a2ca41cc8c090c5a175c9cf52858c5a4a129cfc1b7275d365e65183af1b2e314a961d345089d49962b7816aa39f07fc9324219880206e48e781fd116621f410c4dad838a46ca6cbcca3075a2c9465183991892365c0db8c049b2f4fb49614ca3a73e365c65183ad074a0e645cc8dad16a206e40c481d710ce23dc8fe8d2c9b5b2dcc6d693bf036606249ee539fa73e18c41d68d971732194448888f723fa2d3a9cfcca31b6306cc4934d9799460ebc1d6839927b6365c6d88b75036625726d8c3ad075e365c9ed937b27dd365e1d78d3699474fc41d683af1b2e4f6c1cc8db119464e7c4ae4db19b620ebc6cb83ad27b64fc49bd8d369b630e641d78d97075a4f6c9f88db107be366c21991b3035e25729f8cd9727df0eb41d78b549b2f0eb41cc8b990866365c1cc83ad169e2e643c18635031e068441193a69b2f06246cb87830c6a47f40d088f712223c549f6c8232749365e0c483df1a5a25740d781b7190646cc6cb492f8d96022c429892ea7d706dc49353e983fe18a29f3c51d0ae94f9602180eea7c714d49f0c4c50a254b362ec92cca7a7473c9e992fca7bf1fdc1e753dd8c6a25429cfc1b7273d4f6e9ed8c4d031a2ca29edc189031e) (ReplayFast.packedGroup 6 0x15da156c6470c921cca140c4230c96108432486cd0ed903660b8942b057e0d14323864b05020ab43b780d90ae2045c2b94571823a15c4181873f1c511db63258e791a56388a2b9c2bf285605c41408345055a1dbc06c864b0eda15c42b9895506021084258888107da0c9c71644b1848609644968257044a00f434484b09c5b3924695c1eb047d15c608e81530ae20c0a4aac2bf02e20d14a158281055a1dbc06c876d0c92192c2b9828f0602108421186cd1d411db6324864b1c521cfc18084210846388c366c393083d15ce32387390e7e1d0c2b88577096a3b6206cc345055a0afc323864b01b215c4181811d024a04c4a1645718e8a1cfc76940d9868a0afc019892d11162244444885312aa02fc1568571090a1d6c2b980d9023a0504181808b0e7e016c72a40d9868a00cc496888b1122191c2ba87390d9a1a3406c46cd8ec63b622b9c033057e191c32584d901d213dc2b9830301161cfc02c805b0d9915ce01986470c9604942b9823d047210840e88301011a1cfc02c86cd822639522b9ce891cfa1a342274571857e191c325857109b203a42bb87390602108411e8e890dd21b322b8c6470ae61db42b8476f82e20bd412f82ea8edb1ce408e83028eb71a243a186a527e2095a2e4c743085b1a943654311823a03ba156c243057e228c8ad875a850305c417a825f05e505c6a1583450b8e172432485cb0c9616e414081711cca22041f682ad05c638f41888e3508560dc61c3841e86431e5c418431185c6191c324864b064238b403083271c8e50dc3998e41062249541b7841e864f0184a1e432185c6191c324864b018a045c08d830f0626016420f873306de391c3568276855b0d14a1581711cca22048b58281057e191c32582ad1c7e3aa475d8ecf0642510c72842ad88560aae324864b1a56107a0b8c25f05d60a04a1582bf1d821924325817106de0aac20f41718c9605c41c98c5e82e319240b8839319e50aae2168e7282e30d14764868d04ae22048c18ec10c92192c1558421083a0edc1df8ebf064e0ab43b6876f02e207e488742ab868a3b243468257110e05b476086490c960aac1b8839108390aae76086490c960e9420f42818c361864324864b07e60a041e7832d055633cc62f83ff074a338a155c6490556101c1fd83a51a250aae324864b18da0ff41d28c628503097c155828105c6192471d8d031c9e38ec1ff830919e9393e71d864b18c138ee324864b1c76393c1fc830918c5393e3248e3b0c9631b271dc40507ee0c24689483d8802340a140c2ab28560afc1a28e3b1d921a3412b888107da02fc32482bd0e6a19bc33b8ecb107a3a7c140801b04f60d0c9e18ebf0772340a140c393050120f6323864b0d5a09d402c80610236393a155c25f05d650ac15f834505563994440888b22d6224475b883d057e0a8c4548eb29d6f0afc41e8eb69ccb090c15f875b84b224b412b8033007a1a2434884b18d1a3b647148e651dbe3b442cc84b0855750ac1a2875b1d760aaaa22c06104e93aee32386490ebe1cca155c2bf1d763b6c34483bb1dba095c37782aaa88704fc08b475ba8560afc1a2875b1d760eec76e86ef0d1a095c155c88122d60aaa3adc6470c921d6aa20c83904e91d6e3ad8732a87b1ab413a542b84be0e9ca1e4d2ba8561072573c6470c92192c6368d2b01fa2b9aa1ec64b074a50f29e1c64b278550fe05d8112a87b08ec734543b80c250e63558274a8531be4a1454378c8e192437c86b10e6d50d63ae8732a867031439a543183e618c4106542f921e4db2a15c61b0c3250aaa16c1171ca54db62eb936ca8570cb41e954298d761cdaa13c6cb12162252a12c6470c920df639c873286eb06e4203935b06f90dce1ba85b306e5508e01990dca83f01dc0388528807300e486e541d80c21aac885c303221609d2a0ac8d910a94eee238853b0a214ea63b9833e8103010c09d8080a73317ac31d879523254e3e392847d0a4d4e2e31c84cd0abe117c27e52db8c7a4b6a258c4b10d2e012423553118bba14ec32752f38bba0ca241bc683106d4bae2b383130ecd476e0388304a0b316942d8864f22ea084a206c1cb081a08d41164d7f8a821c5454f88070b4e16bc32793030a1d2a7e4b9897511d6463428785a50c9d027e2f6809f033a07ba54dc2b7057a02fc1794a9380921a5c25884689517416c816874920b12956172804d01e5277e3d491da935329544d48a9315162a7c4ef8d7f15354a9e4a38914a4fb18ec31e8ad2a4cf1214372525b8a8e49f283bc69d06ce1e8a832c01301dd36366c682cb05b241826c6cf7d058e3dd26bfc54d036e4bca6bcc011004206926bbc5df0a9a4eaa6bac01d003e47626abcd57059e0b5483b4d57a0ca0b6c8574d518bae499a6a4c85f12353516119822898f7034c09c4c77a7521f3a63acbf518360c7c6044b97804206aa576d0e527fe03b255bc04b03552abe35d931095571acc3e14a43900a4e9c9dd4a419482153c2ac8b9694832abc2a68aaa911b12dc15284b88f4f177c32846ed874a00361d6800d16851a9e28983238bf2193a02fc6e1271500360069415016e0ebc1d2839900be2adc5fa8be321d206dc9cc8be91b1a244a0dac62f0c9d01f6317854d0c9d003602f83a515aa505478a891310d22444471805f0c6210cc2f08323016e0ebc1d683a5001a06dc4ae81db0302)) (q (ReplayFast.packedGroup 6 0x4a3aa44cd93010e2bba134c26905e5521e2ef86511226240443492d8a5f312f497c84baa90b11dc65654838f561f32947c547088a4a3c32754818a5614bc23b8578a8ff19243fc884907a14f3633393cca8fb1e0c2c848098d9a2022a3dc62f27e936768d493f49a571dec4014c8d87f60fdc6ce4c879a56321c64651ed83661ea48f69477a28e4384a3b547983fa0fdc45e53258bf64c928f6c5e712b221948f6547787fe4a8c3049230a8eb0fe444d944aa2230fdc0d98eb722222212a39d14721c2085430492a2a8e3179c3e7546fa0da0b1c8474fb78f561ea46d54fb59f6a0b1c7db546d8576199c136546b887e16042e954698e0a1d42a33c6490afe18ec3f890e4a8cb037c072802aa48f17b40cc92469b0b17646c254639f16162c7a85461a0ce0b6c85b545f838201e2901c5bb2405517623d8078990f0fdc643545b897e12e48efc69715a52c2e2f880ad03dd274e2ec91de93a315442a68537161526fe4e889d3005502464e089bf0055023e047800101211f2e3e585a70fa149be31985d90d8e11146c2d26f0fa127ae2218d8493d327a44f5802aa8b3070404d81eea53f159494f545787f20fd460553f38ade4fcaa2ac64321c223ec30092a2a75b18cc9d64c8787ea0fe464354538c623c9a9c1c1b7270547062ee91c08cc3179c33052838bbe4a0a8e5c5dd23951dbe1fe876e9aa318b46a84e15973238529a6c411269951462f39218a537179c94d53c38c924f0a36cc69b0db135160df8d4494ab02fc52a5357818a0ad2976c1cb25d9096620793568487090c12c440980761022a27c7750cee19c43988777103951362eb862d24fd510e0df944288b717a422d544b8fde0fe495154498e2a505c40554478c9a154c48a89470ea9510e11991b293ff15fc4ff54378a7611c428752a18c52031c950542d8406192c3fb863d0c5150ae1018226a84b13149dd53c38b0210fc2f987b30ba535fe3f78d7e994710f421f85e919454e6e84e82c321794e062b58e72a6d702b487d50d7a1aa42ec39f90d6a62f1cbc297525b81ee01ec0b051b1945645e638a8a309aef18bc6bb510b8ade39ca87dc43d087e17c425e4f45880a3cf64048ed38b66084a767c56d03593b2612982db1b193aee1e186289d5f2a6c1754ea18dc243ea74fc6490b0210fc716c7bf1c593a6e2029316950b157c0d64a7d8a6239140d68a850a6a151c53e4a85950a14ec53d41ad887a11040d64e938c5e14d4262939b26d939ce21e843f015217c425c4e47888210fc9b54e45887a10fc7a24e358bd61672718c5f30b0210fc3db8e2d8386174a715ca63088a29aa694ca8d1506111454a4cb38f5247aa656c10509aa14a2573c563224d1b662cc846a8dab1b5436c4ae39e2a438c90f4ad18372084241ec65322ea0852366c5fb0c1246c221ac3a501b10aae15582cf05b63b22155ce9305aa3a6a06cc64b1c5603643068cab055639cc16a8e88863337ec6fa8c951b4a43c46fc43158c9220c2155c61b0c3210d415583f307a2391c1c8883c85570c6421a86cd055610a4323864b1c920c5408b46cd8c8e192c7288117029239e218cc319086a3aec3668ad10a162b9c38a8ae30eca3b4c1668eae95cf18343248d13062a2b9a571c60d15c60c546874ad18c1a191c684842b1a511b3621a8ecf055610a474643198c1a0364655842b01b2183465586470c92192c6568c5b196e03f456883191d763a7c65944359c5a10d43668e791d1238d476f82df1c62013418a913c9c6b0364324864b18b632dc9c084051c6a32a271ec35f079d38b63668e2d0c1a38f473c4e339d4238cc16d8e448d9b1924325842b0d993b7e74482db1cd13b76128824f07a50dd63d783749caf1bfc33f460d8c32183440186490842192c1c98e570c3618641ae8ebe9d971ab4030910a848b091479e417f866205fa1b8c61b0c3219243258371079d395e21086490c96107476584211cad3b6e2eb8f269db3055411e4ed7817e0ad2768c3ab10613b2e2108e2c9d831dac1924ebf883e0f3a422c845111509c626082709d6f07f49184eb38bc6496a750c2d91d413aa6045885311113a8616f8e9a9d3f1c547674c8f992a11146474e7d81fa3922732c2ff193538ee2028d908edb38ec3b64e579c8e39e2727c359079d391e71d8e3d8c92192c689876d1c6a38f2694c4351cf12b8e323864b15c631a407e8d289c83318c68480fd15b538fe374870a9c7b38f463183fd18bd38f61ff840719c538ee324864b1c76340c1ff8c609c77192432583f707f231b241ec6490c964f0c636883d19e538d630d861922f103661d280d89c5b192c715c3a7047538a62ee8dd89c471a443b587849a570ffc1fe83f918fd2556325823c81b3097c06c80cd07521924418830d05e51dbe203840319111db6324864b0ae733d463184051a2515c602e943c85ff10046e14281890a11a411fc667057905c6324864b0839036615f817101b20a041a2942b006624b444188a1047d09de02e8276847f1864324860d047e0bfc18184210e7220c425ac797100508fe323864b023a049409881170c92192c72b8e491ca650941808421047e0eac3ae88308963047408b428181b205c417a942b04be0afc1a282f30962220c45082bf0502047418194251c56053c7464281857e191c14083010e7250947158edd0e921d2c76d8ed7096a) (q (ReplayFast.packedGroup 6 0xafc1a294bf023a083c055825f0726105c3ad54798f1e4c2a5e3cbf107c62f22419c83323464d640f98c54955f2abc1eb83db17e12abe6ae83e5182d1d6e7fe8f01006624b444488530116017402d900d1f4a0a4455790410eb6411245ed479117a07cc60b4bbf977e2f1ca84cb4307ca2c525b3c3e516cd2f1ea848bbf19ee1f145e3890f2ab6538caae9543106155768a39473042a07cc59552b58f5220343e7871125692cee1f38b3aaab72f1c48791471042556caae8b4522022c52aaec32d082248043df83cb03e218949968213042a06bc07b838f253e4922aadc39307f62d12a84cbbf2a1155661858168aaaf177c1fd9507069621f2a84d509168d550e07b93f3862e4fcaa84c3db162953d640d903ea5ef09eca2e4bc78bbe247c8798651164618bc3d09199163d2efe67b9503177e2f1c97b8be128f706cc4938cdea5ef177c41092f727ea51ec48f90f3065217f45ec85311946116c3fb83b717ba26d45ea91a30a8246645e68bd70f1e1efc208934310394bde0d985df122621a490292f72602249c9bb8cd6a6032f2c0c68bd8a5ef177c0d9891310d2076c03d92050302240448788e50fee18ec2f4922d280e466c3bd87cd0f961e942d786c324824bdc493920907e62074669930119a94bde48788e5179a2f545eb841125ee4bfa888c251049e0f2a5e3ccf7178e2efa777c91328f52f1e5e3947b123e43cc5ec954317a92f1e1a283b70366177c4898869240a06048c294f5072633ac9bb8bcc977f06cc5e3950907ae44441ec83db1dde51e403d8bbf228e0bd468c890f28f62faaa84cbc703662f3c4938ccca34743dc43c8833906653d25e3c1b32a120fdc88883d907b63bbca3c91a300f6451c17a8181121e4614a3d90f3187634645e35509aa1251ec48f90f31822550c60a55098366177c4898869240a06048c28bcf26ee33ea68cc56b2a11345e3d091f499ef34645a58cf703662f4c4938cd099ef2d2c0d98cf726ee2f4a67bccf72806345aaaac63b222933de0d98cf721e64ddc48791471dde303a67bd50319ee0f6c6198c392aa71e8431d95518fe2200aaa7c18d17d1500e31d87a122294cee07b8168890f121ca80940312b1121e2ec857b0f924cec4ac896311f64634243864eaa9b0c4c1794d85a406361425c554b8f7e1044996838f24920f5224dc4710a66126aaa4d247005523be477887f0421481e208934d065a481c996554784be0c2c17955458bce1eac46d5543a80e0da48cc51598ac24562973c4c525cd55065c293791bb154fe3d59232aa7b058406b830b195554ee3e695398f56338aa9ac0a72a6954de3d59500aa6b0c5c0b5427980e609e2a99c1b31b6e495c6f4553180ce00aaa97c56d02d554b63638b1caa574ee495154b18bbe52c2a94c4f7263d549e1fd81b911795496483894ca3131e1c8c486caaa4715846565149a2920852a90c56d0a0145a60fc80610d560c948b48274a9eb06cca7a551f88be168aa8ec56d02cd546e26685610a055466344825caa2f06049d14d8588863612a8ac71129d1544e1fd8bccaa2322c443c550f80e2044222ed3ff01dd015e22e912327fe247402b53158a664c52a81c5df07fe1ea40d994770d9a243ca81910eaa1b1704314550b81d21402a84c0e902d5541623889669167108c3a9487d8f5606e41bb88b3231a21f4a825507a90625644b19147231a541687b95038bfa1942a80c5df275553ce2bd87ab037253ca476c75311da145228cc5190ba553fe1f283d7179d53f689f8aa4a9f71b1c2f189010fa216bc8e154f99796062c5a154f787fe337aa7ac7ab07f622c2936c53524d938ee2038e3aa9e711c446d54d9898a5362319c5d90c661632a78c1c113fd53be056805ea9db1f0492254eb85fa34d2a74c7bf08224cb2a73c4770aca516aa72c79f0f2219fa99dc5d9267551a617c9468a9c70ffc5ab54e18dfa135aa6fc539223d537689a8628a9b7237424c54d98a721442a6bc6c728a10e0e1c185d28caf10fc32b52f5891a238242dc85b02691f4648088dd0fa24bd424c48c991921092a6ac70509d545268a48134a9a725a43df89fea9a31b843b354cd919222c64808869116251449259419110a0ddc1bd876b02de5332a67c3ff07f636caa66c32522d209129b8c3ff1a71141e4478507064920ce1fd87ab036620cc1aa834b26e25062419c7ab0366492c41994a0a99702ac0b254c98f3a200a0ebc7ab0bce231446488af120221a41bb924b069e075aa63c565222d531636385490ea54f062b293c0a987495c6ff54c1815612fa6e9d4c11b7a0ffc6e954c187ee10146ff54bf9a1a0fdc67e54bd8ce619f43e1946aa97719ac33986e4a62f19cc21f867908824c5aa5cc5d9034152de297875d0a5152d605d94b490670d2441954b580ce0442932c0a924c952ce870880ca60f015498354b18f521fbc2029220a95f02ec08854ad82f20d02a55c70505f603547c354a981960af24ffc47b13fd13b6125824f05d113a627485f909d9529ea538405080236caa53cdd3080e366292fc4a924bd52960bc835b067d528e23d809d097952860d991e8a93f03f4288549d809e2b4aa4dc5b90c5152662ec85e31c0d2a7e54f880ca92f11ec25f54958bd2017a0dac5350369524e15883d0a6b321e49ac549188fe14baa47c64708ee27faa46c6250a51522e2ef862f0f06) (ReplayFast.packedGroup 6 0x21a448888710bce01fc59f84c705ff06048c240cf8bce06cc0a381f300fe033c17f84511bca37d40c58445275a21cc47988f9019a035c8a3884b195608440ea830b24b5114603f8d4c85ff179c0d9807f08a2379417f8d6b03124814435884b231645044b2807b104237f43638549236e470a17fd40300fe11446f2884f0bce07cc17f484f8f4218ec2f381f30302168c22194bf246221e448088dd104237f436385492349196e0c081fa88a301fc22844c78366075403d8dae88a33c5448981b312ba06040fd88211a1d033e2f381b3028e01fc6d980cf1bca376c6fa80ab0316468a067c5e70366051c0f9807f023a3c544879147042203dcaa093f31e2a244c434891111c618c49bb895d03b6378c6fb8a6714d2061c0c1805b0a9a022c426884f0cb6234406784c709ce13ac34584509b67179c0d9807f1b6637946ed80ab240e49966b581892345481e05585e7036646140c091a3a40a462e31b81f310ca219c8a388710422083407b918a9b6701fc6828db31ba5462e066953c9ba706cc4938cce9b6706cc8c2818112b936bea1880cd02c20c2c65583e101ae36da6c7d4c31b7935f60d981f312ba374c8c54d4f83164c4a6a6c1b31a334ddc6854cb987be36f2603c0ab061634625d1c63d0ad602ac8cc84550f1e12ec965934e96cb466c2d185e922e12cfe6f092571b6928d6316818d0f06521a519d04f11fb0844151933a8eb7154c2a68dd48db314ec6f742ffa97e462a109ce3b05fe36aa0a3cbd100ff1d6c03f81470db223f410987392af1084eabd83e50fe20e7c1098d4c934717b4993859d08c200aa47ec6d9028e01fc3ad83e507ce0e7c4d188fd1b12353c8788d8e91fb07cc2f18645062e28cc6a69265299e4e940dc910126b2443c43f89010c0225dc47e92b508e235f2519c1f30bc618c448f890f1222451c87088e32202354c5198a3519721ea41ff94730f26203406680e90fd6351c2a39325106e4cca4d1c39f07ca20846c495431a9d26860bc88b380a206aa36cc3a7028f1b643e2814708771ce4418414791661b6403f81f30eb6178c08e8c0708764e9c6d78b73173e26844d18ba3037244049ad9527062e4d6488783e507ce21fc1bd89010fd62d9459f897704de1f3c12f880d0d86507495a8837054e051c7d64daf923e20ce487914722022d1221dd20908760f6c4198db2980f0fecab548bf8d1a095a459c6d900fe1d6c459937116a207cc2f1843b231606241c98d8a916722cc90483932a1122cea7183ff072651ea36cc8b30eb61b643f8807f04260f6c45f957b16e522fe0f991a319d9084e91987a5042522ce3ad807f0fe21b643df8213072622f2109c6c703e6178c48f8553122a084c4a383f3103a1c4445946d980fe07cc45f86d907b620846d791a3173d22fe03f891f121e451c88086d9104233ba36cc07f10420f941c98cda80ff2f6c03f95610eb6178c36c9557180e1b1c91985532b0a16bc4898901117e472c3c18bd8980f0e7c60346d980fe1d6c36c92330f562f341ca8bca917f178c31d85ed0fa11b6603f9561074e2fca330c0530db1180e13d8078887706cc2f186450f520ffca3b92f512b22194301860926721f3a03fd5610eb601fc58a8bdb17ba1b1c2a992f312264e8c0c0930103f7154c2f1863b235907e62a9957e810b1efc903407faac21d6c1a29587266a0edc1c98c0503721eac1fd8c510d8e470c4ac8965228e22bc4669421084a0be41f788bf162a06e4322866100fe0214918860303f607e4aa2843b107d4cd6ac383932ada2c9c58c8b1725fa1eac99a556daada31443638c0528a225648a38eb7182d561e1c98bdd24661eac5e655858aa60ca2abec63d222951ce05383172a6a058429880f725e651cc48755698c761ea43fb945512b2559e69587ccaac32f6cab087f72afa1d6c2f18821073e0e9cab395690f5243c45f191eb180618ec401877b2b071f3428fc9590a3e258aab0d57d074e560cab08c16ab0755f41d380a70eb6178c10788212b06323420d8f012ad243c4999849725e6243c870944b17f1560e1cf957ca6732214951848d267156068788b16aafb2084abe8bdaaaff243c979557d97c2540c58a557b8f56440499ad335238555e63e28830a45f1b1c91755778b3a49cc8cd557588e24bcc48788e525fd483e1f28cde8427243c48991471202483c109557387b6340a999c7a924421f3c2fd9332a4431ea4910557187ca336aab6c3f707f62fe297ac1b30bc619143d4947707fe443c4ac8865246218043e7888525ea21e2932c3e51b153a7e05486e126e617c405493f3062e4994a0880bb0cad1d6e74f875b2ada55be1d388bcaadb3a7c5ed556b87fe33caab4cbf72aae302aab3c3fb07fe302a74fc75b073e3a7c1d3891f121e451c880956587ca332a74fc75b073e0e9c74f552b8be2067402b4e9f9796555c5e6451fa1c24634a95448383861efc2089563265a19243fb857f0c7617b474f85d3106a1ae4241851f0c51558e128824d071d55861eb8bf0aabf05840b580f70a6214426aec3e51ab955761ed83d71795556e1fd8ce0aa8744048ba891e991b0ffc6464bbfa54e1d4a3adcbbf0eb62d42557c6e110611d6e5df875b155d33de0f9818923152abe5ed88bd87ca33623adc75b177e0edc5ed81f323460e4c676475b977e2d445df94bf19ee06cc55788bd220a))))) (q (q (q (ReplayFast.packedGroup 6 0x86404292470c66191447e8181033a268c2f6863d0c62193c48994fb1a1d1f462f1864517f630a461181b90f561b1c23887d111b6244c2fb864c934714c42a98487185229cc53884cd098e365c066802b12b704140b148fda48e17b431e920321ea46742ce81af0ef610f447e8a470c6227144ad95231345291e2f195010c9e1eac48981fb1b51256e2f18bfb1852308c3d586c708e24eac2fb88da91fb17b42ce843d0a62154c2438a71195a268a36ccd6d13d637da243c5530db1086647981a10bc6017c042807f0ada0c5ca9a816901d203dc655839f043207cc3188651121e451c10881b907d2350a10cc08511e60e7c0d085e300fe19145fd8be703721eac10c8c250af618b43c1848713a5086603f805f010a15b418b816901ee23cc1cf8bfb17ce086460681b9138a54d407380e1035a06842f19247104200ac6168109080e308c2389568898f18c489094308343021402f807f148e131c054856b11e618cc47e8d6b1b4e37d43c185d92906256c47b91fd034123f631988f300be131c2b580850152291c03f85df034207cc3188c070ca232ac4878911228e21c447e818128620fa40668d4302c606e493448fd8be202a45859203035e23f425f48438a82375a0d0c5f10c8a2f9c5fd8c25184e1e0c0dc87ab0bb218b40d0884303021b0c6c24a47810a017c03f85ed14d218cc26380a9270215ac8cc84550ef612e45d1847714da29c45238a65138a177c3d585410c624eaa534c05f234e01fc31988211bb637846cf85df15a1253e3c1926e927f17140e091ba80bf017c109414788fa174a02fc07f127e18cc0a3805f1b424c146f1405f828e24fc02f807f129d27ae89290f2929f522c685493f80be177c03f8633127e36843d58c212466379c41094531bd124fe319805f0bbe01fc2a3862f0c9e244c480893f129e01fc53487f71f6e177c8ea91f4929f177c6168f2717f524fe2ef862f00be151c327807f0c66244c48088211a1e1b1ca9c87ce828f01fc4798cce80bf01fc686814700fe177c6958633167e18cc6be85df11e601fc317805f1b1e1944488891311ee24048fe893f28a6369202fc62f041e02144798d7d0c66017c03f8fb70bbe30a42a6864f122624044f5493f9f6e274c6fd405f8be202a42b793f30dc2017ca9a80bb127e253c08d4b3f967e37a26bec7c51afa20c26c7cd7128a6350a49ed43d0d5a24f26bec0850c7654ac0549247062e3a7a695c5df00fe37843198d9f15a3514c60f4633873e02120a3c21300fe02140a380a91a09051e0a3807f1a0d051e2ef88f3010a01fc3178821073e051c6958d7d03e619444878911228e21c431981812862033406b8cab061605ac0b0853101ee2b446d746338c5e177c32889131202021403f8b0b0c661eac66789d31a1535f6479807f185215346c781811afa30926d7cd43250636926c7c5df0c5e153432789131202021403f8b0b0c661eac4f5cbe713a63092319c9131202244447b8d431b4a1e0c31989eb0f9534ae6b18d9f1bba37643d587831aed051e03f808510420e7c31785df0fe234ac6c78181028e07cc328890f1222451c47288712862033406b8cab061605ac0b0856501ee08442d881b91b461314aaf4d8f810a18ec2f6862f0bbe01fc8cd877b0ca2244c480953a9a5718ec6cf8ddd0f5634ac6bb4d7da5062f9a6a6cccf19470f7c67a4b3f9b42514c6104a698bbe18c4328890f228e29a4a2992fd1b8529a66d5921d1b2123ce1d3808488a30f84655421380fe3432067c715184502162288147036601fc53488f300fe343453480cf0c7a051c03f8213010a2cfc78a891111ee18c42f388d70b223692042c0850f8a328c418459183161642651c14724120fcc19683cb049e4804103862503e606cc78a890f228e084407b8a69019e18f42b681ad0a06445427e80e70f3e20d44b4846b012e4bda534c085028e179c067863d00fe29a46e98d6b1bfe06243d494a11afa2cfe3bd911494d302140d980cf00fe29a46c78213810a051c03f92090726084a534c7a12af902160d9814700fe2cfc04288f394d223cc9bb8d6a91e706cc909408580fe343403f80cf028e23cc59f8085194632ac3188f151222244c438890110d220846a686c728a236940c59431270e0b7ca234d4d9b524bbc6fb408591e6051c067807f0f7e328c655808514ce1fc478a9209122a0fcc4a3881d0e2220846a686c70aa61d3c16a87529a9b0f846df4b3f967e01fc0a38dd31a192cfe59f80ce994703a4aa34b3f8f4223e63f891fa91e7033c0a3807f11e634142b580ab00fe2cfc47c8f151a192cfe03f8d0a94d337d44938d6894cf0f846de48f9831618d40d981f3121e24448a38871042249c410648f3819e01fc682856b280e466465187a11746196e00a80270345131e03f8d0488a301fc5a440cf80fe2d240a3807f019e114468681b3028e01fc68c445180fe34340d9807f124e333c31d87a1222a1e840f981b31e2a243c8a3821101ee244c434891110e2114431d85e700fe54cc263865b0302168c22188f911e601ec0ed48f99c0648746df48f38a8e3c5448888e30c6201fc18b816102d203342b3911f19ea48746f944518bce06cc03f84511bca37fc6ed9257015636f4a01926488a306cc03f8927199e18ec3d0911508a1213e87280f288a307cc0d98f15121e451c10880f71226) (ReplayFast.packedGroup 6 0x142c2ad4fef8d2e527232ac2db0ca93f7e1dc83bd20313f6637782ae859349dc20f40b5859202d27b6cf6d06a20d4c1a38fee9edb3db41a4835520e93db67ec834b1fbd02d6346825d110245ac37780b49b1b363416f82cd1ed94d6639f8e3e913b1dc43ba836c848f225444e8275000a091a99dc1b1010212e204dc5f10cae00ac04d84b8a673019c9fd484183fe089a3c3c1c10462041c113400b8592002a0c9c16f0b161dac0c988410f0d4cd699a92f90af10d8e1b190dea66b17bc2bc53238036008408a530d82ee0822985c7150a294c16316862f0c6230ea945c1f32516194a980c2eb100644543fa82bc98ef177c63b52fb8c6250c443889110ca545de2ef928c907b07cc41e4d49a4b604d66a4813485531fe452384cd0b86140c28e932c811f1a1c249808f282a113a139c2a922ee09ca97ac5850afe06aa96ec77306794b6602d802f023e022a95ac6830d56125c3a386ca91a31a1c122844f11a2223a7bac0c505793dbe7ba8f6ea553080c3fc91a1255a0f428edc30523b6072411740578bd2015a8f8c805106106561058194996b32c46538cb523e2316a938c6fb057549be93590e3289549ae2ef83288a2b23948708514a4d3149c295847f02213dd616782db05b23e1a7b7cf7505aa0b7c7b74f75a0da0b4c7ba437b8f5e0dea932c6fb056d449e2ae9126a4b718bc2a7865291ff05dc0d145118aaa14422d5c42100bd14362d5850d11fd495e3df881c8a2b145428985af2591484e19a83810056098415351ab921e4384a2589130f5206dc1fe88b091df150c43d890f235623ba903c493089d480e1df8734a3eb047443c8ddb0aae37f28f8d0f1104632da8f3c631126924963188650842f0ffc8709147042d21ee4729147124918ce43d863311d6169428a48ef8ca60ca42fc88ee842b43d44878214a36b01bc9e4496b8f3217ac4b54eb7a36a3ada646c0b70769321e6468c86a3c3175c9da458d8bae16328eec7bb261547562ef9498918317c4a2c438d8dfa52a21b5c38d077e0dac46082bca3a717849df51cd8c764aa20ecc5e503b146f62a2930ca303049c8c04aed8afe2bb28ddc5e725b141660e294089e63178c8e64e9ba2223cc2191c40503fa03f42a18e9b20b20c8a8dcc4cf0dfd46de3ca91989e8b07f487091470fde3d128d6c3ff0e2a255a36cc4cd0fee3b7436c4e9f8d7621b236cc55f1d3e444c401869b0db146160dc9184842b03f42a1895f065217f42fc85a5042a4b74a4f48ef8b5223ba8d5c5fd0ca523be07e88ef0a2523f607e854312be194c1f9890f103a451c472871111f9469696291a48b5b150c87a4217842a085c30485aca34f1554979495f8a86194c87a890e9247150c07e85dd124611c4487832311ca257a769d1ab0651255e8a390e1101620343048ed291970ffc46288cb12ae43848c693b90b5946964878652a34745d4329519da35207528c5d3c52a3e09b27dcc441087a14127a5cf4b02563ee28c4c5850b060cfa887d5250f09377640685af2891210e2669490890f210c2438ddc9087154c42146cd8bc206cc20387af1e4e1b342fe910ea30b1ebc88751698bd64672892d32312e936a62eb8da89d3f1ff43908e9ea243007c012843f022214a287ac8e5228e03f410b82150b6249aa7dbc1b3042d3a7e32384cd0abe54348ee4d7d8bbe35f228fc5df0a3d03fe07f87191209378e35b87c289171594a424061aaae01842454dd98a06133ca54830d05dd370e40187911b85374e56f85591a5d370e33f879f100536ce2c0936e9b5f15641944da98ef64ed26d2d4b3121d363e57b85431bad21e643c8af70ab237726c2c6b90e6121f6363874e8cfb155429d8afa8cd719ac33e87a290f315542a98afe90ef15a427e46a98b061e8a322c4cd0a5517de3c1948280c3177c0dc83fb12ae10943d582f900c2194419485fd0e9a21dc87b40618f5606e44878913228e22bc48092fd042e0dec3e783ef00c21aaca2088ba8917177ca8383fb10fa1dac0dc87ab0c8a361432890f3065217f42fb90f710f2240447087cf09161a1435491889b0b0fec3d581b9121e244c8a388af12024bf487b821706f645a43e74d7d8c5a51f26a1c5010a0616649744d2b836650622c6c62d0b1932b61fb955a967f16142c1834295a31334a86852e94d313342af850291b715fc32384cd0abe4e3c46d4a478c8e47c2519c4610b3927162aa80872371268e2ef86c72b0a154c4899517235923f647e89a292571b2c22788d11255268e2a192fa924b03f4492495b810e479a492d2fb11fb16c428a48f3899a15749944511810e04da191c87b228e23ac48783230a211b66323938f0db1236e9c594dc8fa3157c266938f0c8e11dc95e86d908ae444a36cc67f226a46f2353c21125f617f4472890f24a118ce43d914711d6243c353421988fa249202fc085014e017a109c78323fa47843e541a18c7a474a02fc2130fa218cc10c88f30342178c02f807f0db21b1c46d85530ac223f40f986310c9e48cc48785b3228e28ca47ecc2517f62f9c31687832a6d236e36388db11fa27ac91987ab1b4923f62f18645184a2feca798c228db31b6461448db8bc619146a18d6729e635a23e8c633043206842f1805f0c7a021403f86450bda491c47e8181033a268c46d89c7138a1f442b084cd1b2e00ac070895a91b701fc02f81a10bc6)) (q (ReplayFast.packedGroup 6 0x289443f8401100a08cc50d80170cf200a4339882f0e5a257c4c0897d12f6262c0e5958b0c96150438a95910bde2b7c0d2857703163fd24afc9e51412192c0e5840d1456564407b85410e2a25cc50e450d90fe1004512897f1372286c3f785e10f5e100c4eb93ed12be06dc32081f714fa4944487891121c2203c28688fb0af62a3c11a84271ce9257e57189da90ff1004512880b880a07f42f09231228e21fc48789771436202c879832914fa568a200c997046735fca4e8401084e08ca200c9d71cfa35fc50d8ec913ee39f476484011afe275c50d895f131225ec90e898c92bf4bf443f8977243e257c54e49f793ee25f44fd854322493b26413949c9b1b3b246c644018802100c4fd549dab32286c73e8d7f130a56944f781bf293a29bc2a189d7224b449490f55a594de150c20082149cfb35fc2f995991436009400f83b1130a2924718958b13de044c11e8e7ca1f702b437190fa8467009400f8233037e04541164a8f887a4e644fa49d7ab4a275c31a8a8e9aff286cacc83b11afd4d5621e939914fd35fe21e8a6f273229ac316935514be4e048858a6314e613146bf942f903e29e29aaca6f087a4e64535862d285e451c87095ab26aa27baad5c5f32b1606fc524921f293950be537853b285e29aa9aad2fd26aa29240e1949cab530fe440555a7a622194c4ce85310a8239144d255a58c6218b4acd53c3837e4f0aad1c43d27322a42ad0c56f1c89202e3f787151015567e21e939915292a3e21e8a8eab3b1c547ea4a8fa7322a3aacdc43d002e00a4012801f273226faaccc3db1371565e3cd81a2ab2b1dec8dd55938fee36caac8c5eb0f6e51aa2d0c5eb0f361682ac7c7b323422094455558d8bda16726d9c64b040636caaa1c8ab29d15506aa09542ab171edc32581cb28d5562630f86190ba5561e09a864eaaff18ec8c9557b82ae03c2abcc7b70f7e20c2aacc0ab2ab155de2ef85d91a5946f68de920c9df70f7c66d412182423b8a1decefb077a3bfa2dac4710b6a126a439c18b10e546a60db941923521e9a871c7ef2546438c3d34cdf9a060f7c66f53a1a7420ae433b833ea89f513c19f556d8c7a291aab5c5410e2a25ca45ac4030f5e22d490f52218d8e4882139c6ab04e551d604385e51192076a0ebc1b70f560ff4a3a81d70849505e238853d0e2a505c9595499831218d4a4c52a981ee440a197c791065d443e2c8858f0d1e443a795c62509f922d645a8f2aa1fb4c1c1534f2b836e43f24abc9571e554a5e95492b0a23706dc2f08329121e244c457886906ee0d249ce4ddda1c2239438a85451bb913067ad911b05460a2c1508f651eae3b8c12284c128451e063c0877d252d55a648e93c4a7d316149f4507581ce41d21e6c3cd07a9558631e911286c71dcc1b1555f8f720cf2903c035240d073e00f8029039e51aa108c211121e16a4327555b8ad6140aaabc5e12705236e31c88da83d307a40ef85d2a4d306346be40c38446030c93481169787013c5e1554787da09120c9c68b032554e62f691929fef0b34aa08ff7052a54e2aa2c6391ce154e616a90149d830064076470791a61c1a46cc16f1d81215646c885501193d66a9c8f59059a3d9aaa1cff7059a4012aa0c2db058e407a13bc6ab04ed30ee61d80d515bd54f682b8493209554e616f82cb203d533615f80f0a297121405749538b1600fc0b7876b069e254a0ebc1d729990abe157868d2296002aa9ac0cd05e5075e0db81d6a45b06dc916495787fe255a9a2d345048539c602a8e70aa674bb431392e2aa57090411e81bf25614a2693d85d292e74a249b648eb8bbe14eca9593bb11ca23ac48789730c9e17ec951552b8bbe1ea430285f912d90cbe3f9832ea5934b24a1b458f8316163a042c23b0109549e1ff92089b4b369478a45918c6a1642a92c78f0fee437c1e75523808602bc00c80eeaa3f18d40c5820ca97f1b8ca5f54df8c6e034ca6f52aba55606040e9419b8336466aa8bc63b0c514cfe8a3933eaa1b080c0df8231045154260df823128550c86190957caa0f18f456854f3826a194aa6ec6f709ad232643488c8a99f17bc8c754c38b9a12e2987c63d261d52fe2f784bea96713dc0d852078d0e481aa54c2030ff2104c1e850958f522032790d09509263c82a4fc63908aa13f2a4ed3c314f1233e4678650a9331e0ca5c5493823e0752a48c1f32a4d521605e80eea8fb00740118114a8f7094412783d48bff11c42ff5477854207baa39c58306815166272873b093117fe32087ab0372520c4ac88e511f617fca4f544785fa2b92063c0c7022942c67ad811f1df932b66568c5f07ea3182856d0ad21621cec8574e2d8c9238b2a20ccf518c610046714d858ba644a46c2493f837a24fa4e9c7a913a550f63b2831aa82b155c36390baa81317949ce53f3821610329a3c201044d113e0209347089d4f2667e83e117b54efe015883529254ee63909328a76b08c491a53ad83da07842e953ab806609dc26090dc80731a3416e8038a71715343295387808a06aa9b8c3f325454dbe87b81f300c14b1e949867ea513145448749178bbe4a24a2548cb918a232c48b90e10b4e4b1a9b1d3631039448e8919576a6b7038c075802a88a30f6c228527790361cca72bc5810b06187430f8e5684ab1a3c12a50758d2e11aa46ac4dd0922113a12ac58b04aa23543c4455b8e7a) (q (ReplayFast.packedGroup 6 0x177c0da891b10be244c434890f11ca14d441087f91b6618ec2208581285a03dca1293e10e22468497185bd0ba2471c1918a5f14fe27245408a4b25de440c4ce93b5130d0c8e21e843f0646052c0a184b8864715d48de8240839f3fdc8154113944a28bc19181130466563c5184113846628bc0e781130646286450d85350c5e1314413880b0f5e2a7c3d788270a6a18bc320871510fe17840db864f12da243c30088fb08e214ea43fc82f0bba14d4317864f121e2394a1280f72a12265a417c9971456442c50b480b8a6a202c50448278a6a202c1f9882f14120ff4413482f8a6a18bc9cf8897132e03dc2f0864f121e239428a94250e2a14ee29d8a16904f08d450a480b8c9610f400b80291e36562c1cb91f71c62052c2f585ef140e068c4cb89b9143a285c0c48ff08faf14d431785a70b5e193c98191948c6703dc28a4323839e28645178323103e28ac50d89e5105614d43178653121e28548d68a308b5b01ec361920c83ab177498a88e510fd044e0e78a2f143625fc0ea81130b5a209451845ad8a86279410a83ff105e2852089ca1b12fe150c21e843f0aea20ac08980fd13e627e44f78a8f103e0bf454e936d13f627c448a87150bde12dc4a39366822720ac2ba801f004a044c50d897f0a8619e43398633103e1cb47e0871513f616b4546463393f22a242d6c23d1fe90756517882b142a28bc0e7881f0466286c4bf8543087a005c33c80250ce64e6498280ef03aa0c8c2ba872d0b5a194c4878633151229341fe8ddc8c67150c4dc80d323623e522d6c017004a03bc2a18a8d1542278c06991791f290c8e4148a2e847317bc25e41d58c963c6c7188240839f28bc0ea81cf12fd08460d28322839f286c51781d5039e16b431987d7101608f411c89e3042220bc764423983aa18cc2d6880b047a20bc50d823911dd202e2d689e48faf209c11e45a18f5e1682319c5ad14361f5c0d786330a8627944eb928b13711f5e50d85ad0c66007c0ea8025022639242f987d728d518ce07e89e48b5b21ec11941cf932e28bc119887b039d08e638a8a2a839f08cc0ea8a1b002e00a4012801f0226275c9188239034a22ac2f7880b0b5a26c44fa818b13d2396c3d99543039d16b62f0854313ae193c4879147087a005c0148025003e03f431981b30b5a4d247d38f9d0e220fcc0f989bf13b6162c38a8fb113c61f4c99648ab8bc2150c327890f228e005c01481a50472007c05788ab03664d2449181f3139122ae4f889b113ea1a9e04386a6901715a472246a783163bc22d0c715259107560ea8233846628321cec3fd289107564ab83a310f607541ce823a8a77568451541d5802e22ac0149231034a286c33c867303aa15b439689b9146228ac191c7151faa0c8c4cb41d5802e22ac0149231034a14ec4eb8a1b0cf219cc767872d10161a9c488891310e221a40ea85411f9e414c38a85a1135507564d281d51521202e40589e313b61c5482941d58bae07cc0d9951f03164a340ea80cd01ee01ec0b1453b90f622ac4ab8a1b002e00a44d889e7073e264491889f5034a062c4f495a10ada27c429d8fce93d327ec50d86790ce61cb4ace89f893cf21ec4ab89e7073b0e744ab49e7936227bc11d8e310c1a0f944f349579156005c0148025003e27a44ab89e30122275c76d959a92af27a44558a1b149e3b3c4ab4a4f83e6295cacf936907f620ac53c495793ae10f49288cef10561c549cc8a4912ae293a928c1f3080e514c96286cd26d2177448795a727024d524f4c8ab10f6286c00b8029004a007c4fd89e924a220ac4f7525193ae0ff4928938113e211c429d9311121e23948708ecf289227e2455c87b11562792928c9b1132248c40db937713e948c621e8017005217ac31c91932b2e38d631c8e34915720944eb8827143622aca7491a3942a26e45048a2b206344042a091a290f711042c0942c8d4f3c54ad345a1831216845224633836603f42a186330d4d084631881f30a8603f4319887b042108ce1198a2f137228944c086311436177c81885410c9e243c8709165104628c28dec5f1087a10fc05684b8a2cb1fbc96b5031a06228aa892c5e91aff18ec21e8017005235fc2ce5031905a26027fac53926613b268bc8aa09cfb0bf42124e758a8615044c54e2b8d864daa6bfca7d23252a762a0936d1226237448888e30c5a177423884c5088a5164aba4a7d8f42068a4fbc8e3223d2636517805f13c9262622294de9303566450a497d8ada542a4b9c581087e17b4716477f8d861b1c9b58a5e8a1b15142f186c708e246f2200c77f106d08ceacc8a15104e20ac119432383162872119ca25046656644cd85e10802286c2a18973087a4e64535862d26da0c8c48789ef21c2487c524958b0bde297c28689c692f7175c94749779fbe40c24b9c9ab153a150c4f185e1087a07dc8b283df1222291443885a123e6250454680cd12bf1e5c9874401905610022d0c43d0302062c2d08a94901714ec2a089c92b42276a200c4012b3250ba286c43d0a764e6440544018466566450d843d0fde1004537899b130a178428689ef12be29243d78403138e275c9f68a7314fa56849cc880b14bd257e3258a6f0396562cac885ef14be14ec40589c690ff243c0da480b94d6178421e81f703162504a268d51019a38ac3bd930e8a1b08ccacc84011336202c53744018a1a) (ReplayFast.packedGroup 6 0x28ac512897f0ab228542978a2f24d6244c43489b90982285c335899707ca281c8928a1d25de0e4c50444c1945628944bf85590a5e28bc9358915128e26045068a3900fe110421f86c70ea61c4426085268cd714bc4c08a0d098246f2297c66b0a5e2872335c5870cd6285c4bf80170052007c4dc8703132e02bc0d282410d4d1c0e33986791456289450a866b142e267448791471302283403f86470882160421f8e31141244044f293c30e5e149ca1685788cd743ec512852f143a43cc4dc891310d2175c4cb818b273a0e84504452f887a4e62260ca2f145614c4512897f142a49ac48d885f08821604012801f137213044f480f70222440ca168a1889831fdc5158531144a49ac48a8947147201fc220843f004a007c2608db3090604442ae852f142e1c448f144c180fe26e45158531144a25fc50a926b122a251c48d885f122621a448888f71472110421f86150c7618f450e8a190af247f48818c7b140e46049a686c314124dac9778996890728945158a190a9a18bc4dc8823142a194c48a8947121e451c3fb8017004a36cc4f283e722022824a74881f0e2228bc3a78703222a21f4241897f01de28e411e80d30981120e40f882300fe005c00f898d0aca08ec24183950cd521f64c7898d073e08ea3a7ca2b00fe10f43a7875110fa1b0c51993c1142d28e650a8a3394560bf44bf4a1b8d061a9445492b70d9527ee3b093e691970ffc4654255807e09520caccad288100de01b819491a300d4468408f806a023a4fcc63125151b6631e86d8938b177c99945e58bca2712455c041115513962eb84e493eb179c9ce49538d1e254a2c7c5db0b1d235634588d493e70d34711400b8d1a002a4bdc62f12f5114e349845291b30d3c46c49f1828252ca4f7c13b296916462ed85908cab0d4432a499f89a64ee24c7c441133d1fee3fd898e931707344c549e9a62e01fa065c0cb29c125ae31c896a93cf391c03f49e3950a01fa07fc71701fd276e31e8dc292b7178c4ad49d78bca47324e6c63b1a851b6654286d893931fe4aa549c78f5251524e0c639231526c63238ad09357081ca3f49a581d2553243bc63d10ed267e890807e933b1774ac2499b8bc248124c8c0ab2821263e3dd94789317027497b498787fe38ea229c04108a525e62a78d4892e706fc04f923692af1fec8ee49238d1200f49f8892c91a71a1c27184090e92234c38748ab8d264b0c121487f884e1062138c005000609c486e487b8c7228ca41ec5351619209e5208aad173e15445ca477f849e004401280c522611df658f83df16f11cb634694228e0f1a2c38384528a772a2c29d873f0e86415a29dd02b0e7640a2191c201056908ce0288233075a23fa119c051275e35140d14215a086411439e903e842318c441e4113a38e17448d040918816042c9cf407f80fe02444168a14812308cc0898323012228941088113064628c4a81853b072a265a108ca25042229141f289e284230ffc28f87a90bbe1fdc00b8029004a007c108863b140e0f948f589be84231ea4ab34091904201fe11987f70646044c50d80910422208c3968a9714e6276c03f8631131639d447e82150f7e0fec677472d8466084441180910646044c50d805f0e5a29bc4e389850bbe23bc07e928d0e2206e4a748a488e5b08cc108882306460244089867900be286c339897f0a8a1cc4a748a25042a0fec50442119456286c0898323012219e4339872d137228c451280170052177c492890f11ca4384a0b853b142e0e7c8928210812328942198323041e044c3e28a1b0bbe08ec418877d0a820ca448888f70122271c318882714921eac3bf8c76904f0e544b98a3923fa29aa048c1130bbe286c19182330866083c11d87c510621df42a08329121e451c00b8029004a007c9b788272a860242413c113064610cc50d87c5106218c48d1954304651df653989db123e243c8a3936f14a20e541f28a3e8a7728248788a30864728944f2853b064517de0d185a28a7708cc21b80b689cb062c942432393ca08cc19184378c76564a191d593142a11042c0942d0a7618ac1918113143610dc50c81130f52177c50d80170052009400f81b5121e23942728a0923ee03dca1285f710fe26fa2fbc2590bee265c50e9499140d17de2f88a1689cb26e450d81130bbe06d41f291ab132e17c450b84e5074e28f2272d31304163aca21bc4410b0250b42ef843712f22a5454689e3098a14d40da890f1222244c47288e311ee240443491fd148a096452b87ab29064bbc3e7877d135617c46948a8309ce139498a80d7106d14ee19181130bbe192c3e28a1b10f614ec54a8a8d036a244448988f710d2278c8fe8a4504b252f452b81bf25de26aa29dc87b0646044c50d87a90bbe192c3e280170052009400f88270a7627344df81b51226240443f94bd138206fc2fb91ab131d21fe12c91eb137914ee50e891f122223dc8fe891310d214ec12c8a068a77192c3e294bd035e06fc29d8996904f177c32587c514c6271c53581b51222244c47b886923fa28e412c94bd035e06fc29d899a901754ac9cf4601921e193a191c7f91b66044c2ef84410b0250b431d8821064627345438a89123e244448988f7120221a48fe8a3b04b229343d592ef23821f3c4cf8e2b14f50c8e41087f90826080c33c867306461cc49b1453b83165062191ca1b0226)))) (q (q (ReplayFast.packedGroup 6 0xa8404642ed811a00f4150808d00820bb424ac28f1d3911460a2813b05d10bb61ab8eb10d560234024888b121622041f6803704a615fc75194451c9a0bb42358485095610bc3a68eac85db19b42c082ec885f1a2435586ca808b02340228672811b02341abc35705463a8a046ce21006e094c75886051d62388401980411116242c344842f1d5a023475c86a50d961cec75a442f9c4200cc020888b12160d5c7518eb5256a1142046ceb1092a047471080330082222442983571d461974726805b011a39bc0e8842f048119761ab8ea30ec23ac424a811d006e094c9f3825705e11256710803306ae3a8c020888910a600dc12984950c0b05bc178449581160174228435785ea00dc12982ea84af00dc15f84d909ee22ac7554041806e0afc86e892d0d221a241a28ebd00823ac20b7c57f0d4d00de01b869104ae1814710803305463ac424a835704b6222c485865d04ae0a2c74e82a31d62181471080370d2200cc1ab825b1112214c02e816f0636047404584970e9d197639c87028c0b0a8412b44958d5611461458e9c8323124c468416f84ae10bc73740378c0a00da020c5830afe1a543f087a2806f3ad475e825700820da472f803d0caa221c43082f5086232ac1a28ebd06d20d74752861f0c420f4c01b8e5f02de12541a2819108a20e9c59e449583a239bc0aa8240806f397c0b78e37041600dc5e083b9220a475c87940418fba3ad434685830afe1e8c34a869b1d560104758825721ba0a8414588811c42551c74e425784ae3a8a1abc57f068a0d341ab8ea51cbe46241cf81a684af160c2bf8585059e1ecc7588689016e32ac2118ea7100e095c4438899092a1f141d087dd07520cfc75e89f31d49125630f860f10060b3c2bf87b31d6202dc65584231d4e20bc75c881b0d12201c12b888b121622443bd8eb90afe02dc75a88310e921c24387875d0cba1bac75686cb0d9212542a389df199120be3d98eb10d120b3c2bf80b71956108c753880704ae222c44888a91d69201e2c28345068e0d4c7528ebd06fe4ea23d9c2cf0b0615fc3f282911d3a0a9405b8e21195600cc2118ea70f663ae42b8888f110624b486e8225068a1a043d18ebc8f671d5c8b740b3a88a02ca3a7cead02be39ba381c6cb0eca125c75646a7890a124c24b8eab2a523ab2215c42b10360b22059c0b31c9919e630e857f0c1e140c23346738ce639ba2c0c0430b02161405d95308ce715fc2c281e3034919ae3028e99059a3a3a302c2db058e3ad22c8c5b7293507e609381f88ab74cfc48741f989ba07e2293c52705be0b347bc45279f0e0b2c847442988520524110823c878b0f1489540c38a4e030c290452f8cca199c39745218c8e170429086288a23006c010811089831a349d5448391221c321e2c7b70f66107a1d8c3c51d7507e646a849122c223c42ad41d990621f6440141ada9d62b82014d4631f01007e101934a802f005c00f88211461007e03f8017035a157c50c856712fe26e40698563142e28940fc8a2f005228548d3891111c6243c870801f0a6249bc5068437143a522c2228a0721de09643028f391411007e03f8017035a159c220843f004a007c08894b6835b289400b83b1035a28bc7228a170a8e07620d6c3b10052285400b89e71462110403f843f0a52289439c81ad1432153c2a3897f105e042ca8189e48763005c4f38a31144a00a450a807f087e110429387110a5203dc0d68a190c5e07e451785df0f52193c48790e1042e4254a25880713ca0ff450686090216282421b825912fe26e450e8a07031e4dfa0fcc829002d07664f18a18805320b400bca2b00fe110433c843f0ce6289400b8029142a076439789e91462149c07b810b0aca279450b821703f10766512801700fe0ec407b810b13ca076403f80170762042c4f280f7144a00a451589b9103e28bc4c6891f22ee052c48985b3237a24048e18a16876326e424189971456005c0148a15144a0ec44f2844100fe10fc94f8a17133a243c8a386470b0244045048e311c5a07b44c644839456005c0148a15144a0ec44f2807f08824a7c50b899d121e451c21f85290ac206cc8c38a0d090626e431d937714390ec6512807f08824a7c50b843f0a52158450c89b90762265c1ed8a0d086e353c50e43b1a76a0f6c506413389263d02014c017144a01fc220802913ca04cc2b2929f1ce603dc0ecc9970bc206cc94689b8826700a44f280170ce619e45158a2500fe110421f8a170aa61774411872f13d228c429380f70ac228643178f27141226e44fc839b0366265a014c01700fe042c297401780fe110433c843f0ce6130409980170af219ac293401789821a9c3398679145628940998a17133a244c480852f01ee1c0c3978a31002e28bc3d491c2802f28944bf8a17133a246c42f89b9122621a446e891111ee243c8708559002e00a400f83b10a22265c0579231010e28740d2818b0b223bd43a181d88a2301fc3238e312886282490f8a0c876314441d889968e07208c26046a78982009400f81110a5d04ce515897f098228942ac86a7026603dc29746a78ca618c44dc4133898204cc1d78a2e8267130409985e9016d04ce51286a7143218bc48d885f145625fc2608559087a10fc4dc80d3026601ec25e86c3104628c43d48c768d4f1304339867900fe23cc335c8230e5d14be41189e88983) (q (ReplayFast.packedGroup 6 0xc8468e823b14a212d478a890f228e20c4a748411269a44448bd81f10df231940d98d31002e017c4ed8adf0e564d2469244b58c7a208488a877b1e2a244c4808a45096a549c69944b5993e12d46504a45948a37ea528c391169e293c5284a5787ca31e2528cd691b623252524c321169e0e445244a4f87ca335a524ca49149b0964525ccd707ca342a524c397103e29146fd83e51b0d2916685952718c914562a0851487232d3c1908d1d072233ec12c882b19ae3c5448988691202062469889f3237528fe8a282ea87230e446328db119ad28f607092168a0f393c153447589ee0bca048c23501210c8668e80b7147a2f64190847519d512d63d490f888eb3c5431e85071b7612d46e687f1103e11d440144b5921e43841a291ab1e72372c3f484b488eb11d46e5450783b634c44f988d683b71e5cabe41839e7236940ed837b03060ddc3f585070ae10c865918b7116f618c41908b9d103e18145cd865112262404a4189f38ef655f2190cb8b13e6201419049f38c7a20a441091150c0a2e6c5ce877b07fa27ca51ecbd9169e33ac78a891310d2555c66b4a3b9b5e43b473e455b87b65442030c3fb037201842ad891e9137226c79c4a3994720b6c16f8f7294733e5c16c90808a433b5c7b740c780e617043148521018d114e9a2845284331c9410c4a338fba1e8a518c54725e528be4dc831727fa05a2467c5e1119d28ae3d58c76944b17b40f39122943b1dc43e14a19801e0064079492f80ba1aac4974a17a7fa0a9a50ac5bb0b7a1b024dcc441137128365068a1505860b548304a15a0da0b3482e4a0d859e0b6ca374a0994120f7c1ee8bc8941332fc1f48c16940f1be439b49f98fee499244ecbaf21e231023bcc7f706661e4444e8778937310fc4dc807e93e7147c9a845278a4e0b0c16a82d31ef9279e010801301e527962bf951693bf32a465283df177926e62b38528932f17b4496498f8a921114274498d9fee407a4c0d4f919ad25fe064822692ef13349c7492d8c76236692188d891e318ec2d148d9aad2464a422c17d04111e26422878891ab008400980ec91a318ec02b48b380222e5a44cc69d26a50aee19e833b0cee008415d488d85ea04c40928f4a826b156409a90ea91133f4c7ea873b1fa1220e010906490fb043488e427387964f641e8427184e209ca42bc5df290520fe4bb8fdf0776405a41dc6390bd6464a02dc7ab11ae51440c1929b00b620ec41f9173112623641228378905f0f9466e480787be33523f0c42110611ece1fe93b28ec30f94666474f8d8e155c3a9470f8e1e0f941eb8c1a8e1f2fd41ed8d608e071cf43a2902a856f0ae49ae82b7040e18a2375c2b713560ae235ed2a1045d007e209801e8d4f1cec71f46818e764ae233cc0c502291386270812902623baa270cefd024e3e8226fd0271e0a04ac7b140dd8ba61a9c2e980dd0c1e04fc0a6861d0a0503760a485d3029a037473f84e11d0d0b76592854d164d03760a485d309be15fc98380dd1cce0b7474340dd829204fc0a681450cf2014c016811d0d02215c06e820b1cb11a0635e8149027e05340a28679005a15fc08e915b10a2387434084650cce0c2c05846818afe4c1c25f828d1cd61a0473346798afe516c33c46bd827e1af2340c05d01164374242868108c91af62bf930708860bc46628cc3178a4c142eb86511222082c93044df829205342e98e7f0ba61a9c09f814d0c3a183c27f81450972052470e8e7b0922137c68a46a7827e052471746918c7a140a339c13f27f512b634b84ad0ba61b942f5846a8cdb18e4523465d8bd6174a302ce151732175c2ed8ba08b934cbc00793fa8b03003c96f449581d2140a228c011255d10be3c3923a86af1af41c742ed88f24eb2174c1e51ed909d6916891284bb1a5c34a919284af2b5417e8cda8127024c0f742538b0a51ca0b7c221029608f2059c58b17b102363169500808b001413a40418a3a1d7493b403d8d22097201bc221047500be01b8e8f005e187c3078367100500be2c285830c3e188401783d3067e0dfc1e8402f807a3a8c2c1858506823a940178ea708460ee402080b31c4200dc747857f053a3ac40f5816f016e36d2020c585006e3a3c2bf88b31c6e160c2c283411d4a00bc75383b91cbe082c1a48be4805f01141b7808d070e3a7471b803d1d4600dc747829d05363ac4710812b005e0102046c0b31c4200dc7478eb506de00f4751829d070e3ac474e87490d0605bc02e86ab284e4952022c5830b0a0d0475280371d1e15fc0228e37009a094c1a4834b1cbe023475e42538b06011471b80b31c4200dc7478eb5007a3a8c30f857f0c1e0a7475881eb0e9205bc6b9882920ee200a0f5c57f0b8216dc25e84bf09ee4c1a059c03705363a3a022c0371d1e011414d8e20808b00dc7478045050a3a72022c02f007a3a8c09580cd008902360d483b320ed011601e80371d1e15fc02280b7011a0bbc921408d9d621aac02e8eab0926022c4268e6f07da02ca022c037053a3a3a020c05d006e3a3c2bf92551126214c0458485092645b4755403d806e0a547474037806e011472f4037811a00dc726803d06ae3ac4020888107da50ec24a4037807a0d5c7588689011a00dc12985c10b6e11441768e6f03d6181475180411116242c17480430b024b841268485111a3a742e48257085e3ae439c93e68c0b) (ReplayFast.packedGroup 6 0x18d41f283331e711c3e1fe88c925dd173e1fc8cfc88c70ff45a243338fda443a086c3e5021905fe31e846309f90436086881f19b90436086839502fd06b639391fe82ff207c0bf86351a6e175c328890f228e33c48808c6a82ff06b40bf810d037e207c9da8413256203dc41083330bae18d4328891b10be244447b8ae51a76156488194f31a42082c6d4957c8667511c69d417f903e34da086c821021a207c5aa8c6b26f234da086c17f021a207c1c9870e82ff043440f8a2c821b1084086882708420434529881f076a108440f841304060434a54801f06661fe4a3d817f0b0e1be41ac835d0b9e09041fd90ff0efe55f40d781c9022a26a49a186a108862d5447ac63523a223d42c745cf861602c495881af07ce2a52086c20308261fe4a3d817f0842043478d81cb23ee0904081810b020e050c03f89c92426453a086c81f08420ed410184130ff205fc8ed810d0536141a086c41304061fe40bf91db0a0e04344d3811302860a22086c17f0826080c3fc881f23b6141ca54947b0b0e043404a80a10b9e01fc91b9259038a2a72086c42107f604340338678953b161c04a80a10b9e01fc9fe9237056249640d78b3c8b9f042c958939f0b9e057453989a920b1209e78d882723ed05fe0bf881f0e1e10840bf881f153a0c8c1da4a9d8406104c21087f10d622a7478d91f70482042c89d83d0953b10840bf881f07692a66884833e94a7044c1448827829209020bfc2a3084205fc120881f104e097c54e811307f64ab4a54482782fe209c4d34a2d87b6366c5c0937d1ba1269e2108241022606b2413c17f134e04340d6c81f16e1043639484210482207c31a91c71e360feca5481af0b8a03dc0868523057250b400f8333294a0bcc06681ad17422ac489f882729e506b60c59377035a3f224d3c6b122762a7a191c7bf082a2a5a144cae9234105fe40f8a2d134e05fc08594c729760a2440f89a702fe28b408594c729760c8c54f49a78b0e181454c89a7031643cc489839310d24e745294a978fe220720bfc07f169e2b440838103152e097c1329357227249ec0158413040638f40bf4a97945a207c54b8a2d103e0bcc09e811316e12a5e9ab811329d204f47b78a97197a2d02568cb4f00fe28b4191828984be0a24132829f15a10c8e516881f0fe20c8c17980e5017e2c342098b7187b63402586d27b103a44244a485cd27fa0a4403c4323903e28b458687f126c6080c1914b4f853a2a7a568c81f0fe22b44586c41315392b4640e85d10b9a01e44a44a2d903e28b440f86b115a2042c5868a9f0e52207c40d810b2212161c54d939f256216fc0d785cf039229cc59e82f301ca51940a794e729752cf635f8a96961b099c12f8265053e1b942b29119091603cc0b24ae9882617449584a9f903e52a454f43d58826080c1ea4ad1903e1ac489d94a9053a2a7a550c1c928b92a7e50682eb24492a761ed83e719812a5e7b782f3152b331c9bb8b4092ff1cd4a19897e952313c427c8628951f006c0de933c9497161c5254a8da25e43f2543c671150d2a2e1ed83e515d1002e8ae800a95130f6c5be4a878cee1cc2542c3db168d29ce085915894a30f6c67e4a4b831e260231bcb4526d22d422adcd31169e18dc540855b1a6631948f6832d19ae0e4c675455b9a622d3c2ad86379042075a2adca81150a02dc6998d2d1496247c48788e50ab633ac78d91f704b203dc66b89270b6249b4120810b1a49156e48988690bce4e0c8d541d79502075c1d38a4e87f7104c405432d83e61eac0db83e521ee0fec2ad41d79a5e2d3c698832d150202dc528863715be090417e936101a61544a4881d7150629cc51d813507e603dc4058c6494e72b7c26c8e07193a385c1018113238e104c11585bf0b9e4f9c99d921a8c6f0cb43d58a81036e0dbc528863715060edc3fb8d2d1e2a153449390e718ee018448991ab116201ec36183f307ce31941018d33195e335c8ed830b0a0d0cbe1ed8dc8865b2d3c6988a81150a02dc5288d2d14e620c46758adf07ca335c2a694e90e2228ec1f9863722220cbc19691e5222a1dec3cf95010fae005c9a18d2494e734b45288a85150e33ac8fb80f702162a2438894e914e52a2678a890f11ca4f8c6924a87816e08ec54080b700be320c1c98a56950b2a04541c3db19f52a0605b8d0a8dff134c37f4a3f947e445253fd3f705d529ee00b923694f31d248274a739a66349438a8d2e8ceb19d433d873092f3034c4bc4a6fa90215d2535c6230c4a0f3a531c0d729a929466968a4b86422f6251dc5df147516a69af8dae8b4f3d144878daf0b52169c8fc49f384be54d24edc63127110e6e33d802a86430c841cd83df074a335a1cdc3db1a150c861908bd8872308c478d432199f60c8468e839113b60e6a134c0eb04d10e6e1cd8a4b04b231921cdc631073629444188c6519d634c49da87ab1ba627cca804a518736342c31e8821222a1dec6758d331a62292428f8856949b0f946a54a4987fa33aa4edc3910642276c68e4a4587ca360a4edc9db1a160e5452749db8736342c6759101228e243c48f8d308737076c52541a18c7a15b40d0907509f90e4668e8321073620ac1c888231a650e46a21839118c912d62b494d0872320b467586310f5e3c9c878910d0bba386438887151c1223cc708432197b233ec1c88321149a1fdc5248391169e))) (q (ReplayFast.packedGroup 6 0x7264a8810d0842072411d85ab12e220cc391497196e627245564951965a072639c8421003e52a415881c91e3647dca748241020e042c0a4814300fe44ec3588a4c839352a415887f904063b7400f84130e7204348ed880f06622d443918913120207245a285df0f561f3c00b86c304be148e1858a16839352a4158801f084209041fd94fd0226471c2e281c9022a1474291942d1482409c1718f6306b6082c7e748b191622d4a47ac02b04c2492435882a6916320845ab4865862603a4a97470f87262d0a2ecc3e515a9122608687a925de06dc43288f5115e10e4a1084888b6718d44a8810c891304340c586350b660f6c2ec87a907fa1c3c97781b71162219442589c711ea25c44b28f39212a1f3c3f687430d4a12243c04951831616ce4a885b32971294e9158d16949f4e541e84a1b8e76286a514c0e114511a9e34186a693f718f428241f9806a07e20a6c14d13f5166e2cd810c87ab1fe41ea4929806624a22c7c6350b1d267e05b8c2490f717b443d47278ac6267a391c91f02190cbe3e2832e8e3f1c8c38f872700fe19fa526d373242522c60db88b081ff040407f423386ca08ca4adc7a12a4924fe2ab895a91a7172c49f42d785ae234a2e7c5cf1a711f0632395068d031a9434041219e8e42c409281208f771f043dd4a458cae12fa22ed0e508b928dea7b8c5c8f7717343dd92be86af0f343e08356945b03dca6c44838906222a086c32f021a34c419783db07ca3404a018cdc813715a404d949e945315b48b34a238e420acc37f41478c8e1f040a3451b8a36174a04dc4d1280e11542b48199013514ce2628532812706fc118912d0125275ea01855a918f1e7488a43cda26a0f3433f47938156454a197c82907420cba378c3e719490cbe197810d07521bc44eb881f22fe4e6402983b30f25226eabe8cd28f2718c40c0863b0afe23fc51181f307b6231c1ff95270f262d9c3f4889b16da1fdca93889b07ca2d6244dd5270c620f948d2889b0a9a291c5af48c7918e36c49bd8d529447288c1f28c6e94470f949bd8b2e93af207c8bf939900a61e542f583b30c76504c47f860b0fee108475f46f187521bc4318832114ae29142a68653121e451c8808a4c93930bf4a4849a78ada1252299c5332531231e1f28b6a90f7067443d489b8c622d848188b588de30f946c0465b8aa24bc221ed32322110cbe21e810d1392288c197865b15060f6c56c83a3238a1bc48bf818107b64e6422187950c620f944148d5f0ab24e24487891121c24bc479c89a71ab1196e197864b0842090444d857f0bd618ec3ca917f273235fc02983db118e504c9a084510cb623fc00d8175044e275c3db85d3022a031c23e87f524560af44b5869f01de40ec6c682f11975275e8bf818113ae0f6c51b49d787b60f949bd8b5a918f45fc0c083db2732110c3ca8397118e28a45b68f151222244c46e8869105233bc2ac92f11b2a46dc6c9948913ad28a61ed863126f620a45bf85592712243c48890e125e23ce45bc89a78fd247ea463caef26f62aa244dc32f134e0f6c5bd834503060e84675432f8c160cbc1cb83db1b310cbe516832f07b628a40db917f03020ff452782fd28ea226c2128dc50c12231c8db887123e6371a527c8291b9d28b61ed8af4833717ac3cd819a9447272421e810d0666288c1f283ab19ad288e1998a230842090478d8cea94470ccc1db8d2d07ca060c1d48b628a4b01cc2928678943f44d496349a98f6a1ec489a929292e714d44d493e2887b27240868a1f14460ccc516843d07b625cc1d18a3787ca35024b9c3db06662d1a21eca2d273210f4199880508420dbc1ed83e516b628dc118841912e528b619983db238a2d1a514d1c51511288e4e48a2307b60f945288183199a0e5c67041839e2a244c434890f21c222bc2f087af07fa06dc0c1937a944f36241ef8dce944704341998a1e934f0f6c4d34a1f8752293a4e4c10d103e2724699439b837e08c4896864b04061fdc31b87870c520e6c26b49c9aae60cce31d833293534c0c32949a787ca356a417c52900fd0cce3ca911482e716fc113410d905e0e9c1a2810d07260ccc678410d821a0ccc0b98b5492bb029c18b89911ff61b84546482f866620ba4a6c563133e4e3ca72417387b605ca47dc5f129dd0436199810d1a7d23262a3920a8d1f035c56e460f8c1e187428246438c4208ba1bdc017005505ce32185db0af648440db92ef0f5e0ff447a886510ce21a447d84390d1e22bc87088f706f650840b98376866720a4199463782165422199c6371a6a55c40868d3d0bae18d41998c6926f23c9c5a983a319dd0cce19983ab16a50cce5138a29021a34f419983db19de096467f4637876618da3c2c61125d118de31b880f0c6e1e1445e93790d5f0f9462e46378f0a1abc0868b2d03e6538c1cb86368d5f1e1408688c90d5e25349bc83a118bd25361cb8cec919334e49bc8c6c8f0b0ea43c2882787b61d823c2c3a90f0a203e1f28b428f0b04341d4920f0d5e1e14210956523ee3c6c07b824102160f94ab58cd48f0b0e8467646f187b63382357c18b036e25745118a1f066505ce35781728c170f6c6ae43258c7a465a0b9c76b0bb6190c31a857b221e1e143f6894d101e460c378832502e6182a199c6430af606dc2ed87af25de219447d83fd115e0dec357921106ee1dac43388f721c2) (q (ReplayFast.packedGroup 6 0x27e5a48057865e027c0e88057021a0f941f381352a4e4de42ad8cb70fe2345c652410d821a015c0e4410d821a04d41f3818300ae488a0c1c3e704061c8c48988690c1a015c04f81d1065e060c3fc8393194e4bbc2ad94a926ba27920c1c3b7068a015c04f8cb703060964653432d8b8a170c94b413587ce015c658410d80ae0f94378405780ae0e4c1964057813e07442108135047604341f2805700be317202bc3e5117a1c8c4898869121e451c19684890f7e027c08681d1065e141c0f983db03664de4904899b199a22142ad83f30302005c56a8a03010e15fc31d934919a226ac02b8cd512d2523a283c3e5026a3172244c10d0842027c0e881350476122402f86ae89130f9445e8135057e027c51b9209159a20dc63e4135865a0e4c09a42578c961af209ac32d0912182c19181350b36209a09ac32d0912108430584150a0e1c8c4898869120204340e5809f03a2090478d92ed045a03dc1f2825719b62a2c09a820b2b2a48a2305c4890fc1141e244832f084247c469c832d0912141c191860b0b37072c20a87bf2ac61fc410191f71e360f3ca54810b0206050c0838149066a0acc03f88f50e61141e196809f03a210841208f1b0c15122619681cb013e043428382590cc61c8c4898489120248a437287a928e21b0c2cd83130f020fcc114822f0296040c09e87670e6a0bba3c0c09f021a1c8c48989010f5251c436185e726a20f6c48888f7121e4384318873903a20cbc95190950fd21fb438886a51a2e1d9c2ad856f0316163c46784390926296c3c0459b813e043433187230dca141c2449229122221c448790e1065a072c0e8832f0842090411483f30b364a8c17a86090fd2345c2ad876193e6547a372c3db0a0e0cb412c88211a05198e196850704b22942283c32d013e07442108507104d16ce13d82a68a0f20843fb840f040647dc78d9111079e0f441208337066a246418988b1027a041c9ea82f2865b0f6c1964489813e0744197877b0f4213942ad432d813e04340e8832f0842198c24487f1065a18c439189130b663384aa9855b26ee4de40c5925d035e317c46786c3082601ec28345b38e46244c43487f1013e074419792ef0a47345c2ad432d802e198c24488210fe2027c08685e703a20cbc67e8ced144234d41968c67082652a4101801f2aa60ac48ed83310ab64bbc2d9886b10961dec42e89652afa097c90c8d1f0d86148c2108ae125520fea283c203238e4ac48ed82410292141a244c663065e108424486e519c220c4086809f0e46244c48085e719e64d443bd88330f5251c4361950318be1fdc48888f7121e239431881d1065e108468b855b26ee062c2c79313035e16c4467844319ca01ec25d856f0ac6090456b8ce921fe28b416446e58e46244c4348345013e0744086832f0306235c97786e51a0512261a2809f03a20cbc69c8cfd19da12244eb4663813e074408683e519b2332c666937b11ae198c4c041c987ce316a04fc09f074e072204fc1c9073e0f944078723121e451c04f91011995027e1f2809f18b90aa631e84cd2ac229a488a894d25a5027e0e482a9013e203a2ecc63d2ac223cc534931b1005027e1d3809e80cb019403189c6813f043431889170ec2027c8fb839101ee0f9456a85d905ee108c41b45d9821a1c8c48989010bbe4d443bd957d12f2334a04fc10d0c62245c3b0809f07ce176204fc10d0e46244c48085df26a21ea43e782031236233448790e1100a06fc118912d0c6e5434a8488b10f0e029c1f980f707ca109484a92a30e861fa43f68edd013e335435288eb140a28043c08cd68bb317644818837821a1c8c48989010bbe4d443bd87a90f9e1b0c48d88cd1222238c48790e107ca109484a92a305ea095c38887e90fd6281450091fb106e1d9c669853101a64c92481c3fd2ac922c603f810b137227a20c9c0a7013d00fe01f8192813f027caa4489b81e218e457642a983920aa41d38826911f1e9454b42a983920e7c40781c9111e20841d382a8906755f467342a988424ed41fd87231226240448888f7021a177c19782a91066075c8fe8ad490671fe49da8203037e192c2bf85ed0c76031c2e9801f0f4a1ee43e690df25810aa621093b507f603dc391891b10be244c480810d0bbe0aa4a41877b07ca336c881889a855310841fd80f70826080c391891b10be043431885df19de0bf42ac910307ca561c6a380cd0c7a55f41548833003d223e0e483a7241d20ce21e93a8901f55bc0e447e1865e1f82387c8211a7116ae2b6876688772d2c2f4941283932cec0e485ab065e2014210843a8a2b1c5428a45ab8b561c3c08681c90c62245c5a3470f951216ae5a887231226240408685df0b5620cc407870e906707245a88723121e2cb49628b448b57080c0868b510bbe1c8c48989010b56103c40792011685203e08681c90f520cbc4e987cd0dcb156c331c77b2aa916ae2d58b510e46244c480890f21c222bc08685df076e07243d4846307ca4a8c84a87ed0fd61c445a98b451326265418994830f9e1b0c35286850ece4bac33189030ade2d348b9888f169623aca1d91c88b572d4439189131202243c870810d0bbe07243d482bf0842090478d846307ca4a8c84a87ed0fd62d0c5a28993132a520c3e786a50d0a20dc12f8907200a220411244a5894a1b920e4ca8511622d5c0e48393101d) (ReplayFast.packedGroup 6 0xf3c41587732afa032c4f28c8c89b7154c3638c76881b08d41158f1b081a4fcc07b84db0b1e180677d8cfe8b1f337c78a890f0a2a148e4038cf889b72d4c20680f710564fcc3188b57169a2d542a085150bbe1802199cccb15c6333209ac22b02690cb69d0827284570e941158b0f04b20cb440f8522865b08ac12c8b0f1e2a244c43483a5066620a4196433384562c3c1d2883104b2015c1998b61036e3462196d4031742156a115c3a500ae08ac67a42ff84be0db2115c22b07520e941c98b0f1766554c2ad422b87260ea41d284190b1e0bfc12084db275e156c3d08d1724521fcc3fa822b06863dd441f42ff865a0e941d483930b1e1d8478a891310d2240402b8b091c0636ac70294d725de27d46f082ff0ab5163e1d483a5072618c402b8b8f16de24d45c844db9e2a244447b8871121e07dc318863f00ae15ec272818b2a3e163c3bd80cd08864c3c26d8b031a451d8618987610ab6345c3fa825f1d5d1d861898f15122221c40fb876089b71fbc46184db1a0d2c0e8f98b02970f050c1204b85a2e20bca584c05715c6338a4c2c8b113090cb61968b09074a2e1458785238fee2ecc2914b85881e4aea196c829074a072458487f704b2080c1d48057074a32ac32586311782104ca5489e326ba09044f281d721e62444489887111c621a4196942d170a2e1c2a6870501ae13ac303951e970f015c9778da0970b015c5c3854d0e0a035c2748e93088a2e248cf8b84865b104c1964bc1874a20c25d9cf15122621a45d0c05725de338a587c3a5013d2c2602b83a519560f8467a426b8cce09ac75749e382262c24a5448d78e722c3a420c58710810d3e18b88d68137278c04d403f869e00fa5cfc057178d288e21f905892e3015ca89442d8d0610b2168c2d112e1180e0e686028ffb1ff45114af3816e2bca4cbd1c5132d016e02d89f48737564c1cd49a98b8626a24aec39f12b914ae04a92588187030c2954233884e08ca04dc87b01352a3e2c28a8e92e718bc4b940c78b8e031a5cec5e924592e6e2eb85e11645223e388888e97332e642a98db4973315042a68db9237e36da5cbc1c91a26342cab58d088ac313342b0951b1b2e28f2462c3ff11892e56074856d149d2dfe6d3805718092dee5dd805719352dc690f92a516e12de62018b4496e7325c02b8bb4919718548f748c5918a232c8a390e10bfa17ec79e4b71990a487460442dd85ba2c7a5b5cfe7216e162c8634a598bae38a21eac251049e0f5452c46d5802e1b525b3c5550a9e3752042c20f010924fe2ab80871202237443492ab127d2d8e3d592cc96c3015c6714b5f8cca4f1a5adc3ad15452d663c1899e953347dc54c4b4f80ae341a5a5c05715b52d0e0fe8c0c8edf321c3b740cf819e30a25a0c057179d298602b8bca9397298402b89ca95e7325402b8bb2959f2bcc02b8aba95672b3c02b8ab2957f2bdc02b8abe967b28f42804b3b83e63222202cc59183610145dc4b2f8cce5002587c3e71a252c368118f5f02563c023b7c76f1cca36aa4c3cb0115be1e0c575476f930e1dba423c5570d8e021c42391c296134ab49cf476f8ede3202576d4e923ee1c4494043f980ae0fe2574c54521e92b9602b8bd495c3015c5ee4add9dfa4094249902895b3015c5d44ad7a0aa40bc0988f0c95a304a40978ee0959b04b47a44ab580ae2f7a558c3ff17512ab602b8bcc9553015c5e94a9f953e3d340968fc0953f049c08f8f9494db153457c4a4b8366178494649d580ae30da4c0c83d161d20be41789d4827704ec99c48419302292c0c68b14867705ec19d482f80ae29b2220c1c5108110fe21f8441105d21d600c8874917b003c76042b9857e0ae23acc7591179264e3378992953b053c9f2411988aa04624e0c04d11aa068c4e04a95817e0b9426540458d560112546c72d27de4ad2545c2e709952a262428578917b1ac445e4a8595b6015c55a41c983922f724b7cac700ae2bfa034c06912dd03b615f80ec950718547954a5b8bd617bc8b64a578c2645f2528c61325c9293e30a931c948306fc1174a379a1a28b602b8bda944308f4aa04a1782aa550242cc4cd283d1a9e42c86a6940b19943d141a982ea077c0d44a018b7a530a32ec57f0cb927ce358886c906720cc5ee49e9a86605824ebc64b2511272633283a926a5271e93d822e93730f243bb83429357203c5d44995809a015428249938c8e145c1d88f7492f3153c69a49718d1a4d624a8c48508d1253608e8110920f0b8c9ba490385ca1afa123c6ef270a091a33cc0710cf120f641e8b0891eb1aac365890b048d10b639d842c91af02ac7fd86e127f122f628e913a89831a8c260486b9bca37d42228dda819f033c616484b9096515c60e83fd17f1212e6068c2d08062fea1facbd1179e0fd45e6483797a20fe65e783f917c120ce5e882fd1569209e37d8f74901f2ad407e8bd68fd354b459447e18ed218a23c0c38d23211c8e7a78f610b163daa378cdc100be3222372cc8f19211af615f9115100649c4506431b857e0c6a357c2351e35198e0bc8ab68c1b35942228d628c17015c06880d715f1166e1a783768a0f0c4c074951c880f101c8c2445d8afe1172244c0571a1110868d98dad0b7e49349a043e79a1e1c5468443e5a26a293a1edc17526810cbe02b8d0a8393015c687418380ae333a09acb4307be2d1a086c0571a25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c2ef867f2906051c6cf44898afe1334a16443b88761c5c0488357074e015c6858d07199e063c989443b900e01fc10186d9100e20141cdc3572afa0e463ee883080ff201c101829106ae047402b867d0fee192c1cd89e5098601fc31886531226240448788e50722341441485dd2776555468880f70ef647dca9d439187360a4408e880706ae015c33e807f0c62194c48989011bae17744149555072237c21cdc35700ae29643188291023a19f4329891111c6342c1cd848900ae34144c48d06873701fc1488357023a015c33e86310ca6244c480880710523444abe83918ef64d4203fc80705220d5c08e80570cfa1fdc3188653121e239410188050c9615dc1c889e5098601fc5328a5d14e2235ca1b407f900e080c3fb864b13ca18ec3188653122201fc4028091037e0d5c02b873307ce414c418939922fe110c0c080530332078c9788f431a0e13444b584f3005626a454f80730cb90e461ab8805012220c41d1835700ae29644038091037e18c41c880f719c64ac43d783f3118d0e4602b8805172d0a46403880501220d5c02b8391073618dc4c2829110522c043d4863106ae015c048863715ee080c4c188db15f2151c4148b012aaa1deca80439b86ae015c508880700fe20141ab809100ae064c1484391900e0d5c04880571162201c402809106ae18c402b84870722299452e898314e24c44a8488d70c66243a1c8c34f0c76201c048857f06ae2014418939922fe0e440298199073618021c8c34f012221ec03f8807040645fc0cc842f0c010d3e402829083771c640dd432f8bda167cabf818108864b42148c0910a46230c403832f0c6e0a42197c35700ae2b7c57589871c4d0a46048832f0be20d5c148895d10610a463258091037e0e4405482030f0e489c2f883570522542407b823100ae301c1a78b96865f0d5c02b832f16022b7c575867d08750cbe1ab809100ae5424a86839101ee0fcc1978d110ec223ac6b18b631b3d230e1ab809100ae201c45888c2919f20a468748c386ae015c56d880701220d5ca8480f71185231e24383e7276d230e02b8829172d10be0df8231085d202e2eb956b0e2a150407b93b707e6202a0c9cadb040606fc118912d0f0e064a197c357065d12261ab8488916318dc56d410d86ae0432403c05706ae13a467a467d8cfa363a3b0c0571ace2d8c6d1466d80ae19b2274c05706ae148c274471780ae0d5c682466da3fa333a300c3571695163e2ac8a6c8a470e9c04845158a8637ba274c3df199d10f653f82f285230a44897940d097a014c97a443b831e4a0a1abc3ad0121083639d90be826b0e34314409f8f6a4912048c057026a083404f8f15012217841ab4091812204d41208f1b041a015c651409f826a027a106c58f026b208c09a86ed041a102c1018927035e10cc114420d873204d42f080910c623c544888913120221a4106818907be4e0c577882b1b3646ec05b88cf0ef652248cc85e91b2a55fc221854f25e10836416820c845710dc31d88c70cfd083621d8135105608ac66f8601087a277c2748f15122221c448790e1122617843188ccd19ba07dc3f79165041a4dfc9598523019a334c388863d11e61334282830919a224fc8b644e9887a156478a891111c6243c87089130bc2060405b863b1202333466e87ef0f5224fc9598cd10bd2501c2ce919b19a6110c3bd80d309d2286c3e4443d87c2333221dc09104562b52206c57f0cd909ce21e944e826b208c09a840b040608ac41587f7079e0e641398b77174e177c9d3891f016e244c31d890129061deca09882d0bd22e949198b9284e709cc1cc882b026a102c10187f7079e08ac206882d16a5103652189db122624045aa80b70c76177c5a2948324661dec21d41bb8e2e24140dd847311c109ce552809184e608ac04885150769024613980910fe2192c02b81cb082a1efc97195630ec2080c8fb8103021601fc28a809f1e2a243c472840d1042279431d84c329ba2e8c2438aed1be237bc4d18dd6881b09cc20680570a2a027c78a891111ee06242ad8d7d1a211d8604887f125c61c443df81cb081a09cc02b85150ec2062478a83df121e24444898dc111ca23dc4808869124e49a48dd85b11b761dec410857f0c7636fc5cc89a31b6a46642f4918f1b6e46546dc476184e6027a28ac81f01211036115818304e7208c048c09104e6015c3b0840d0bc23c541abc91310d21452048c1cb04e60244115864b0c62015c2068f15121e244447288f7100e080c8fb840f116203dc085818303121fdc41483571be638144939269290e16c46fd877b24da27946f484c323324eec6f043578fee3c544898901121e23942f088c3126a156c4f284c3277618ec3fd857f0fee51ec0c4863100ae3444682948708b617a43bd941306ad24d602b8cb31a21230e02b8df126a2274c3bd95551bd5201e139805719461d86139858f8456060a206c057169209ce4168091881a09cc78a891310d21784048822b00ae333c28ad38319c5144e31e8a730b82291a206c091039202441398f15121e239402b840d23ee3c6c07b814b02161ccc46b84890a824f8428a85131daa37a4261942c881b08ac048833380ae3532139c05716920246139822b081a024466f8f15122621a42f0833307be4e0c67042738456103409a8091846a192c101840b0fee02446d682731d36) (ReplayFast.packedGroup 6 0xc3c9fa442197ee02446c544079582024458343e5923a4ffc17943d59572024457843399592024458843218bf6101a18fc7a90f5633ca187d1751f6d0c263c082bc85bb29ac27e4275813a525a015d135106a00ac1e7833907c9027e2f7809e83130c8462841478c3e48ac35c89d681f718bca8040d38c5e438a04dc82d075a1bb41d28399075e026c07d80d301220f7c67e40d381a60f7c6458dd116fa179c67b8823294d034e1ef81471046034a07dc0fb075a1bb41cc83af0136208c13a8b250312305a13acbcf04ea302459488b518b109d62ef93d704ea0b746778bff181618bc2a6839b27b50b762ef88b518ae310403e839b121e22bc9d84275a7ae177c16e8b1f165618bc5bc93da81f703ec13a830908662192184c0fb01d20a6c1844275886602dc31c882301f60c3c07484ed1f722e8c18f827506120a741d686ed074a0e641d7809b08420f7c06981470a76289a0a3cdb1028d034e5be8b811666177c069431f81f603a41848261016e18e47dc823501d20c3c276831e84eb0ebc05b83ad0dda0e941cc809b07aa10dc2028c0504ea2ed2202c44b080a3022225c43b19de268c5fe443ba7a622d45dd4437964a2ca459387e9165652c458943d58732026c60b83d517f1108607d830f01360c24177829b13d10c7e213923684eb026c60b8bf1063e315420187af04e9101663a8bb918b210140dc87af235e2dc21eac09b1756307436683ad163109d60dc939683130f5460240fb905a026c07d83990dda06245e6827507be366213ac3df100e36c463f41898dda02dc1d780fb013609d49f583df031218ec6e78af51ba2179c9c188670f5606dc42391e91b8a1dec2f493932326371c221865a84eb1bb407d809b04ea305c41183d5916a315213ac0fb075e0f9c05b863b0dda0e6404d842107aa09d445a882318b109d631d88b521d2208c62b8c3921d617a413a43d583a20f544118aca8843306c55d8c191b5e268c4898b9d181d03ee04d8421075e0e6437683ad0876201c21b8aa716622dd42ef882301f510de21b83df170110ee1ef8b7c886f201c5a391e727a6208c59c442196b60e641d780b70dda0eb45948b2516322c9c58b85df0f5615644118b2b080648e43f7896d24421dec3178b1d23321df21f3c5e10bce314a1eac3d515710e6e1cd8bcc87ab22d4551439b979e100c5f0435786ca2d921a7c775294908ae6ce899a804b009400c8011004208aa190cc47176e23bc56342918a821564561409b816e026c101840b0c761fdc190409b81360eb41cc83af10460a4404d8bdb01362ea405b863b105a208c04d83ad07320d3c5e686cd18ae268c61c85e9272648b4777889c869f5604595429198b22ee45948c090d9a314a04dc29101360d3c2058c66869f026c05b863b0fee0a44633820306430f3c21983ad074a108405b42919046026c3768399075e0c840c482910ef634dc9d294a08643026c1d68b5081370eb43768399075e026c148877b01220c8448f8f15166d0c860488631122621a459685e103124e0ca438c848523555405b409b816e18ec41183ad0dda0e641d791150ef6026c2ef85e116a9026e4928913013624046d8935116ad08ae88893be837717840d9886f27e9064e03c837a830b17840d9919d27e9034e0698b82828f02445998c7127d631fa07dc0d301f504365df865081f72e0c5d285a916ed034e318921d1e4e2db2065c91310d22444438890f228e07cc0c581b32522524ca8f409b9a7e514c67840918122208403f40918122026c2f6835700fe201c9da83fb037e13a402b83d50ff2080c32589e50c7615fc06394a90ba61bf43de87b90455026e0c2835700ae075c04d8e010a4627ac6b6409b8a46015c1ab809b0ab206140eb85d70c62193c48888f70cda344204dc09100fe201c9da860080ff04344028091037e0d5c325863100ae201c101807f0be203ec0dd81930fee10dc31d845b13ca130c04d814724b6153c069890f1222555443888e30f2a1e3c27384430b3a06048f986091dba032ca47856315ce1eec55540cba1c2032c688937107a1051e0488807040601fc07d81bb028e026e3fb8edd0135064e07d8091100e0d5c02b84371422064a07dc09100fe03ec47d81bb900a0d5c4188185876602420a3c357169d03ee1ab80571a160a44190834f21e6244447b88e3121e438448985d70af6051c03f8807012206fc1ab863f00ae34246838a0f14263444a6f87a923fa112c2268ccf04b2338c1cd80f701f64ac41f992a3101a18243f5937f030a06ea1cdc35700ae341c48888e31a12537c221890f11ca02442f894d908de3a82190c8290523051c1a7811d100e0d5c31880571a12341c1f38d0f0fae202a0a3c07f100e20140a3863d2b26080c1ab805714221f441cd414789b20c84879891111ee02441ab8057028e34448fe83a7199d051e1ab80571a121364190834f023a201c4028631028e338c3d7880b119d051e1ab805723ee20a407b8b9680ff201c148807f0876122402b835716ce18cc2ee8146865f103c88841478c62194c4898901122202442f6857f040606fc1ab864b00ae284400b8d0701a60cbc3fb877b0f3a1e543c789e51a22134ca41867f028e338a319c63100ae0d5c5b386531226240448880910bda15fc10181bf0c96297c52e8dd501a60cbc3fb877b0f3a1e543c789e51bbe)) (q (ReplayFast.packedGroup 6 0x13fe32593e904960dec4c3805509fd2a961bd836506b2473a495c687091e1a944954aa396d2163254fd3cd057129fe3da89f9926a200a376cbdd0392026c1f486ec857f1ea42ef958284670afc119489d857e22723e8c2bf13f11e063e88780889b11343c04521857e1482274c2bf09d1125624a878087cb0f943c0466d8cda1e021f8c2bf07e100ae0158780935f26bc3c0426984d21e024d3c9a70f0110f621e878088eb11d43c04025804a1e0204dc09b0f010bfe17f878094e72e143c0426b84d61e02196c2bf0659278e15f89e294e32e543c041dd857e077245ec2bf1179265e15f899694db0afc96749c9857e272244dc2bf11351ff63fe87808a0f141c3c0486590ca1e0251fca3f0f01213e15f884e93cf0afc4f34a19857e286244cc2bf1131132e15f84ca856f0afc15b48d5857e235215dc2bf05751bae15f86ea94cb0afc76b45c9857e172252fd5590f01296615f957a92fb25f43c04a53857e2f0a526c2bf2485290e15f9352947b0afca1e4a27857e49924bac9750f01287e9808780941b0afc9ae49a5934a1e02505c2bf278928266ec87809407301c3c049f5857e2e7a4b6c96d0f0127a615f946c93c30afc95649df857e45324eec2bf265d276e15f935693b30afc92749d7857e453a058c2bf01611bce15f86f28d7f0afc35f491992321e024e8c2bf22ad270615f913884c309843c0426d857e09b2172c2e50f010b9e173878081d703ac3c042e185c21e02171c2e30f010ace1598780925b0afc88240e381c61e0212fc25f0f010ad615f82b486270c4c3c0430d861a1e02079c2bf01e50bce179878084c7098c3c0430b86161e0206fc0df0f010396072878085630ac43c04489839653b21eecc4b00ae37da074c0e90f010eb61d68c69012234d21d6cae1075a30a21d7d34706f50e6635e80bf05d508ce0a881dc80fb0a5414e83a5075a0ebc05b86ed07320afc21983dd07d2306c5048b19105a208c4968c19091201f42f48c0f04661b1c4e089c785a60b547cb49c1857e490c416892d11e217a444c88d9181e1b1c60c49bd9eb60b547b349bb859a421a357c9bb0d5e43024ddc2c305aa427a014c02905a60b547c78f9b0b163d4a014cb6b05be00a2357c2cd2119096e0198ea904b5102e04d86af0406102a3c3c6f90cfd005e00b87868cdb005c336402b802e00aa0a3c017028d10be00b842e935f005c9ad41f5802e07d22b0c0170ac126a600b89d69337005c4e342a9802e0aa24c6c017143d0f3600b83cc9313005c5294093802e024a0cdc0170335261e00b8a3c8a57005c29547b1802e1ec24c2c01727f9260e00b94e49303005c93d48d3802e234a4bac017149925b600b946492d3005c4b4496b802e4b6a41ac0171069257600b91309293005c9a7493f802e4d0a49ac01724551e2e00b878a924f005c8ec4925802e2522482c017226d19fe00b867e91d70b7c7c8486f90de0b6c16f8f7091c314140ac84fc91b7236c16782db2181236e84082d520d5236686082df1f09235e00b8b3c919f206c29748c7859a4222461d39b059a0b5484548b18346069c029957e913b4534178487b9922015c5d74487890e376c6f6853d1bf921e643c91f515f91f8612987e090df41f416c8f92891330742448baa907b21bc41e887b0a72150c707487b930221be4e8886f0a821514583486f93a22c142ac8e0a907b384c41e854f1c19219e00b809f0f15211e7fb90508e27093c12887129057015c4d7480b80ae2772403c7bf049a094420a81cb071d139e27387ef80ae26d2273c4e714211c4e101865e8a4f015c4f044ed849e092c27693cb0f010bae1758a0d0f01139e21384e7049e09441e58a0a89cf149c50144c98cca132221dc61327a1101600b824f0e25060e0c18bca81e3036ca568777100501f603e839910fd01f603e83a507322fe43e2809b132e18ec5f180f126a62264921882d08b6139c2028235275d01f60db843b0d9a0e94416809b132e18ec1cc80f11132490c46c807d09ce23c42df939102ee2eac11a82288877005c026809b132e092c60e83a517ee03c4a02843a8a4f026c1ee878083a73ca424990b6831b06340e942ef8a4e0bbc3c047e9a60a194a3e8c2e507950bc61788d8d0f011eee6308d0307fe33d23c3c64929a5102e205832c8f032ef402b8cab10562ef43c08bbd0f0e015c65a8caa8f0f2ef402b839919551e060488cb08efb1eac8e045f785ea17dc2fd47759bca015c61e47618a82153468d4745904620840e4425d8c761e7412e845f0d411c666e0805718351c5e31d94c88d1f29c402b89d88cfb0e2c1c283ca8cdb093c9ca465b87a20dfc32f463f946e02445e5463780ae024465c8d6a8c670fa41ee83e31819182607084d10d2118060488a36841b083485d90c10e7a430a106c20d0e8e1d04862420d841a42f22fdd0d70e8a1d2c86d45f78e861d3486c45e7859a3eca2d4c5a905b60b647b345a99eaa0b7c80241cf839e0b0c4c6443f82ba050c21f93fc8af710c421985238a460b3c16d902a8a473fe416a900481e327040784521818a4d7489c862881a3034434743f19ede0fc450644e98a422832273ce710bed09c6344827089132c643668bf880fb177c5fb8be517c626f45f989bb0fde487c201922112ea2fa45d1918d00fa2faa226c2070562197a225d23317a510de31c9538861f) (q (ReplayFast.packedGroup 6 0x219605b8d6883f307e480241838a6a48fa006c00d0305214e209939e905b18bc9c54825a3ee2e1c78d48078bba23220e2c6670389196e3fb865a8f6b04744d547938dea2f423c3ca9b05d50c4e18985aa8edb201c4eb4633849e18ca320c2b901350d3e1c2834e8b6b09443b9867e858b19042da4247858a091a35ec6bd143d0bce7b782f2805f00bc16182cd1d8d1c562ad8c148d7703ac35d44cb85de132c17544e1a1ca132a100c2011d220b5474c4201859e0b6c763412389c2409c7d481251e09022e10080070116048c77646f580ae2ac45f046bb84c20bca26ed02720561374812453d8d7642f2100c2010a791b2e36582d505b63c42365cf29059e3c5a35dc2db20d11ac6368827c8cbb3e4c16a8f828c9b00d449543d3906a0f4a045c64d111a001a02ec245112a242c44988530d560174343849303221b2ca55808a8c9b223456846338d621e1a2fdc41313c517e6319826507c20f645f345f79b4e02445fd45a19ec60b64800458f8eda39e219dc1cb0675078e0f182408913192c244458d8766069a091c12902463b92100c127040114f67a581311599146632385188a4316e42e581ee8a2b1efc1c744c383ca08ea217c495085e21e224ac49515fa154469a44958a9e153457f442f885e1254479858f1bcd1256213851515fd10be69a8de511e6109e2138ded0a8a2bf2213c5590a822bea210c48700ae14820fcd0071ffe3e7c77b81f92001102e2dc85cb28ed0fbe0cc837a87d7015c595439d949a1412192c5e11d6d04d62098815026909965f280571aa908d61f7805707d508064468f4b023e3e0a0cdcdbd00ae305a0c6c18d215e0b0c849418d85aa26ea067d0cb21561d2c3a490c8812702445e7407f925a299c613407d8cbe0f4420793a8808f011c1d28427046a026c1258a7b275e01f4008840a808f066c023807f00ae098413283e91ad5011e015819b0dda011c02a8201009a0c942908093085e309c6168c23183e4db4ab58471121e03dc47290e10b4251245fd91f7106d024e049802b0336015410080471062033c02a804d064a00ac3768261076609940c683e317dd0636290818d073a1c541f18bec873b0f8c210418da6da244c434891111ee243c472863d0a0a294426188030ef647842c6818d2a9e2c720c6d43709262c840c68bec819f066c130826513e9024e015819b00aa01341928201008e0144376839d0a42004c1258093019e125461340cf80aa0134192802b0dda14f4290863d092a10bc60f80cf26da11c498189668a7b308c24ac2f904c1024e31e86ed106208041928753092a2944401877b0f2e1f6c049853d0e2a2fb45908e25188514f62108b2b1c4a313a1cec52112862394870853d184e31546228c352b5211c4985839d182e03dc8fb8b7e8a7b252c8c6894311ca4db46278c4318661c5432685f9286d14862908c450a7a30d2290c5530a8230c227fc755254e0ca2023c02b03360154023856b09761b8c418449598aa1c54622419b8056066c2b58831092a0ea45268792892b15ac31e824b0c9603a424a860914ae1874267898110ce47ea0cdc19b005618f441884ff01d229443ee880289ff00ac0cd883104961484505863d09fd148631e879709ff200c914843b14a205040ab80e1087f2604113442f933e01fc6fa4201a73220c20cdc02b049645b4418879514b645a40cd8021040210bc21f825f1161066e015916d1062066c21f84fe8a0f120408144ff94b61e5431c801b04be0ecc9a0443f875229320cdc24b22da00ac41886390afe1a7c325819b06f629340ff830b038a10fa106c20d0bee1d242fd443f90621e54abe80e9057a0bba0e2c66f099e25aa081c7b10cb900ae0818a71049600ac2b683130a4218244cd80e902ca141c4be843f01560a7c8b681c50b5507c65fd8c2d16362f9c45a8c0c838b27341779203239d040e015856d062e07140b2952114ae293468b8102838b0c5c125856d0c1200ac290882d0d76293441081c50c4e1fdc4cd81eb872610620e2c6bb149a20842b6802b062e148441484f30886092c30481c5029e0334118863d105a13fc68b8803003618148b6877b13161b8452281eb0b2250b40f886f500ae02442ad887317191bd637a86f787b22f3a37acbfb185a2c6c615938d18191aee2b6863d0876200c295c36711310716015824b0ada059c07081c48a4301340238164838b11045174103815645b2015c63d0206041c2b6824b00560dec02a88d68057092c18b856d038a1d9c36886990a420a7c0818107002609b40748865044200aa290c1070206097c132824b06f607fc32585850a420c5c12f82ef027a073a0e2c103020e092c4c3856d0dea1ed418b8103020e092c37b861d0c4a071404d826101d226041bd88250da21ae435d86b71352269c9d7852b04620ed41c789751411269e4be86f70c460884501916d0b26200a412c56d0dea1bdc31281c504c60984125856d0dea042c39b8103020e03a440d802b805628220e2c10b020e15b41258a4d0a02235c521813d038a1994114881b0e6d1ed618b810b020615b436f8767104a272437a87370cca1ae43da86f70c3a269c5268a430a01269e125897d04c2296c4d446f78ada269c52684fc8deb040c08386f70dea13fa4e4c10b0206041c125864b04be09944f0837b05de16140ff912913921cda4c3c2651549) (ReplayFast.packedGroup 6 0x6fc325866b11aa1ddc02784fb01da277405e90e5045e223449583c1057522361d289788eef02c4a66843b016247eca6643c9847a148a1a6c0b1299a02fc1a0c9c123f50cb611d8522857724ac3bb8aa7068102c61788a0d1c660e9405882bb065a0ad44ed8a27019227946bc8a4114b50cb61d282bb016228bc52d81e5112d0aee17983a505e20aec15a83bf054628e415082b90cce27040588e33145e25e41d3800d153247ec4de93bd0eca29ec25d834d092e2afa15dc021002202c41d28e3305e226f451783a7035502c617983a5054624ac1788a0d1c6628bc52d81bf074e0e7c00689d9057646241e483c721fe4ac431481ed018a02c41968667002629ec93e83e307d22b6c4468c2696031afc3b3457b8af628ba482c9050796080c20f4aff8bda4ffc469497983ca0902470c4cf11c11ca628881170412291a37fc7290dfd15462a8897895f713644a84af78a6a1f5ca804af5a60628c2578c9812855272602180bb139127a63b887a28ed303243b449d193a229344ca8505017e27a21cec63d07392bbe11d804704812bb63388669156324d48fd496fa85a08da219c021141a03d44e082050c510e9621983a4909730ac1f48d6e8bef075c558896f15e63124030899e85970b2c16f82cd1ef5100e3b7884b00ae02442fb8dff0806066a56fc1e503ce2c3222dc2df08b52ae63c7879d0cfd26f62bf863b10e526861698ee892b70b5416f8ee4925f0b34845483b85aa0b347f0464190761902496c2c31e49237e7f182c31fcd190632090c690770b5416190a28c830b3484844319c6a20ec3cd8700874b24bc49680bf0862026c1d2864111be148a497c09b086222ca496c431039e026a459c8b320560b4c7b348b385be26f21afc35f134115ee2bd809a886f114421b88b2880f42b420387490e7e433a203c4072199237e3338a42806300c4497451b8c8e146a138cfc31f8a3f441388fc6911f1784769434d925a04b477f8ef7069a3c32431cf931f221cec7ca48419f563ebc39d8fac8f73098415340c7902a031a09bc137146d063e0c781d68e8302444cf45fd90822f622e7c8290635145e2e78d0c88b71cec7c4444b8ece1bb202ec01b27f6110201ac03500b9101e3a190d0879b529419cc39f10c50c8619087470e82420a190d07d0e7641fa139d1a50bfa0c8212bc5df11be469a09bc057041e0eb409b833915721eac12b9233157d095e10783ad106204dc19c83150be2095c02b8ab90f560f5c8f58acf15be104c1018406826f0d1441887f109ce015c10783ad037e0bf42ac8137181228ec93583f3122a0f5c1f1894717f2080c00f94a904e64624159956d17fe0f345fe85f1231e1e9449391eb08b6300a1e6d233111e531209bc20f075a04dc1eb83cc826f015c10783ad026e2ad43d5844a826f20c41fd820f075a015c18a85f1026e2f7a203c63b2afe256cac6413781ee080c209855905fa0d143f880570bbe49ac3d58913123647ac480885f003e486409b8bd904e61b0c03d89e50a2e3bca1e6c0570e320fd451d425780ae2ae43d583450fe2139c0df83d723d62b3c56f8413040615fc31d845b08aa095c203881d1aee1ee43de877b079a437c2cf4ae7963602445c646a98afe1aa2571cd0d07df02445e841f787de07dc59d43ef96862eb20cec19d07dd2b5605393e495a31bd468547698ed20af2566cbfb181a4f4c5d64acb8c5e28aa564c177156d2b16493881c95832dcc2a6887a957715dcab68578955f1b8c557493b9856307c4cf894f1841138e40e92572abd00ee01d868b09c624ea383c6e90e0d2ac662680571bf125be0eb8c02831334d44b7818900ae37bc4778c98884f109c7f5835120e5109e1a483471fb90a461488057084d2aae44c82ee940b28743b88a048a2b25a428a4849819221223ccc969071d1e363cd84e70f1a1e6408184810cfd2a9e1c98342954b0fcc92b819495370d2c8524a9995323c641a58f1295330d1c1a98f2e94e33cdc50d8f3481e3445407849d58496093c175453d8a7a0b54167907c890f121c210849113a922362aa854f0a86307c61091271845182e3058a7090f321e416682db20c50b1e44682db058e3c9253dc76510dd29c655e80d51841299e240945e94b708f42d44a2f848216a2046c7a901190cee1178a990675287e2188a3c941302fc0794a0382b253324fac9f51cc20d4474a49f586920d1c72e49e38f0e275e37c82ea901f390402b880e9393019c1bd49bb82aa0c6a4d5c89905cd259e4b3857f0b061f7483b496792ce15fc983861f23f5269e218831a930f17042db856b298125f64be8e4305aa38e24bec2d305be3b1a4b3c5c10b6e0a6c14e84bc816f02dc5c580571645252e5308b5c928715342ac8ac0925b3dac7aa834d1eb90d6e1ad94ac92570db47b6800c91ef3a1c16d8e6691934ebc0fa895c85b31d1c3a082d890ab124c903803510a9193673f8e1d1d0639ec74587410c990a4646482910a8a311246bcd350e0a347a1ceca0d07391dfe87f877f130123261488ac48323411c8088191209d22d680d82c7200122c680082db20a1064e2e285c10b0a064a2f3cfb505b6179a449c893059a0b6c82f4893a13a0b1c83e488d9e1e0b3478b45e78bce3ed2165cf930596427243cd0a1058e420a16ccf9905b2420a439ca0d076203d65068a2701ea0ad2433ca6117cd)))) (q (q (ReplayFast.packedGroup 6 0xfcc05782f50c7a0d748e780b5099a23cc0618531018e06944d740c7905e1a3c300813724d502d603382f101d2026c03a82eb04a2009c1d380af0fe247ec1ae91cf05160a84151881b2372345c40c881f01d6038c31e80b5018e2a844d7882f012226d2063c11528fa11ec3608982816b090440d881909b215dc98c85f51506193405a80c728fa26a205ac227130202d4347406780ea017404d81ea804f18f404d805d00ea0bc407180e901fa10743f8881b0dfe08f48fd879f004e52bc033950f0e52007420b8e571cce3a1c7358e1d06de1302013c63d261226c423e8209004e260a07ec09b00ba01d412882eb05e203a407e841d013607dc03e83f305ea03a406687f1085e345c08181db15fa2af4720821083b70fcc720914882070bd404d8ab3175a2dcc57986351c8253ca07ec2eb05e2033456c805707e60bd404d86ed01fa2a1417a809b101e07f4148914881fb2b3c609854501fa2ba442d407584a2017405782eb05e2026c03a8ed901d2040c04d88310fe247ec0068fcb06fe4b72081c09b103e08f437681db14c22bac1328c731ae2169c6b5407580ba02bc17880e9013601d431f81e70482139c3ee83a302063db20f3c09b0c7e076e2738fcb0fba0dfc081caed067901d6128805d015e026c03a81031061063e8af8fca8207026c3f884150c7e47ec96e8fca80eb192c107825100ba02bc17880e905d6026c214821f00ea1fc420a881b0c7e09048fd92dd0f820eb44fa82911522109a03ac251013620c202ed57d00ba0d7403a805d05e203a404d865f0c4218941d3896e80eb01741d3809b05d601740ed957d06ba0f2c088865f04060bc410287a100ea16ec2df85f511e60c3404d83cb022203a4150828b0546045c03c8103135d04463af916e80eb55f402e87a103b618143fb91b900ba55f41ae865f04060bc4074809b07960fcc0ed84350ef60bac17a80eb061a0a84151912b00ea20bc34781110c02040c2ae8d7b026f244c48d8901119a472c2128a5c80eb197c31087f707a601d44c14103822e1a3c3cc88408017002c32a40758902174c03a86c080fb1d7c93b405d8fee55f405782eb05e203ac074863d09ce01f400d8585040a0f4c1e88a47066a05ec081813700ba52bc21582f105d61614075809b05462c2c18682a10816491c5489319001a07e40e48351111104de081807d0fee139c17880eb00360f4c19a957d0ee618f42c28205148e0f4405780e905d6026c4aa8a910c5213ccac687dd03da0a8c15087a30976199454788191409040e3fb807d040a0f4427382f101d6006c1e9957d01361f748a1407d89ce55f405782f101d20bac4d7807d020604dc04d82370ef60edc15187dd191a079c1b7830d04f609c40c785fc83cf219c4a58a6115d6156c24e8c72826f0e7cabe807d05e202bc9d480e9013608f409b4103aafa01f417884e7135e02bc17580e90136040c9d481e70bda026c76c932683cf08dc09bcfcb0019040e178957d0f1e1e74057917f00fa0bac1cf836f09ce0edc074809b046e003414582a3061a09c441894e9127e1c44a05818905220d44800407d8fee080c03e40af85e20abc05781030e02079c09b957d040610620f3c4e7135e03ac0d5879504ba47ea09bc2eb061a040c04d80af05e20abc31f870101d2079c1cf813683cf026c1f7809b0c6e309a081c25106d2040a0d2c10f127e210a081c09b23f61fc405cc3a9106102be15782f101d603a404d823d015e26bc12880b923f655f430c86230fea1fc4376883104ba0eac0d281e708be262427b8481020607348da8529042909763fa861903561c042f6825d0382141c49a40b984a20bc415780af135e03ac175880b06d206ac4fe878f0bda03ac97a809b01d208f407183cd01320e7c14582a3294602e42bb864708fe07a4a2f8431078a0f2a05cc43b1506103405c448782da08d2218c63d0ffe1ca205cc65f090d02be17882af05d602bc05c853109ee1d9404d882f09ce00740c080eb01c6079c0cf84310ef61e5c6a887ba8863139c04d91fb0fe23b420f3c0eb0136202c0d291fb08624a72057c01d05e203a415780eb03ce202c0d29199015d1eee0eb89be84a30c3417540b989ce094400e82f101d2038c26c8111104202e41b4957c8223007404d82f101d208f4071868f022202d641780b50aa60a442ac9119157d02d62738345049a414480d90011f523c1405a90108f333904407882a8833197c1cf8362816b00cc05a421588361dbc3998214855f05dc0bc865f0b0a009c00d82f101d6038c07482eb013618f426c82af0c9220843f891fb2ada2a4431484f3083208f4a1f82a105460a2c1b484bb090e1efc3cc839f1036069c0fc858708a6412c82490471e062a348074487832a105c780903f090e40f2182c4170609106600d809b022a25e422042af85d6026c157830d10610abe0bb84d905e203a4071801b02f2197c05c809b12f205e40bb865f01364ebc1d084188173026c11e8111083a20fc3dd90191ffa410c7d286ef01720aba405ca7d034918064058a7487eb18041fa49299252551c4404223818a088c1d883088cc3121433049bd8d2a16d246ac057185d14de69385371a3d1dde8348347214d0f0615d8a950782090414a81ce87830aec1e083a714990f06a66843b23f50aee1a682eb0eca5504058c0b1299a0e941a68a210482) (ReplayFast.packedGroup 6 0xb6c1f0825c85b70e9412e8a4d01b20f5402a869f00561d7c17786f924fa0ada12ec02b05e2283434883a500560bcc18b8a3c8057009c27b831700561a7c34b8b0105d500ae013831709f628a412e802b13820baa015c3a5004e0c5c27d8a2904ba13dc01582db0ece204c3fb89c1083a030c0c642db93aa0b6a013c3a509ee009c526836707810f8614a876685b71b4449a42bb874a3422013c04f07e20e94027913d004d097627984f7009e13ec2c8825d0b8216142bf83d50cd60b6c12780bf05760dec98d809d281d0b6e12e82db07ab15fc4b3916c85b708040aa88f684bb0e9427984fb148e18a406c8a4d055609741d280d9149a0034325811707c6390472a82db1c950f361e6900906aa3f0a1e6c35306a23f5a1e2c3471e59050e1d2827102860ba21cec3a524f102a605482e88723175c93f433589760ba20d6c0ad05d100260d6800886472ad41ae431b899a4ca4174405f874a017a059ceeb1f4e124c7d54009858e0e9451b8335063600241db82e907b20f5c53083910aa602cc9b68913122a24044a3839d06461c4491782f504be278a1cec6c70bc6486455640b38166015c05b839f2a7e300a059c5530d8e02ca1c8c82115c102ce2f18057246626742d78913120223749d191cb0166126219ac3a50e8a18ec18d800905d20f5c53091c5146e015c4d18b14828721ac222874080130e9451b882107220e7420982c706361f14174814300123c6c9cf811301ee042c388857d0dda1b1c02b9233208216bc3d5842311da3002004c00902870e442099111058e015c17480930a8e154c0bf8c3e80130e941c8839d276a0b1c18d801f29521f1417492f312262404004814323ee1db441283350216041c0a484050afa49243dc414380ae1bb43be8bcc80134bcc4898901121e2394209801f0ff2178c02b932d05121e9407b810b0296050c3e692330f9e311c004877b091a49b48fd8c3e873b0e94163831b07220ba42f1805710420e7456386c70aa64bcc4198913122a24044a392190ea654541ea439d85d20b1c18d83a500ae20cc8d38915128e244c48085e315c21b1c3a792190e220c8c5e6439196820b1a1aec3a51a210cfe1d28b4119e90cee52c8522864b0e94542417f874a104c10187f90a2655b426683fb0b8616142c18a9703ea24fc28e817e8637015c40f8bde860b0fdc19242e995520e946824241874a0902163c3a515c50ad672d83511cd10abe1d28ce285230ffc46284248387070c0de833e84e30e9461080910ee90996165876505dd084e15c867704a2099415d89df056a270400682f3040209c430a8523027a055c3b386c30dbe084c33182e9034d084e0068f6d077e355c19d8821074a2b443c986f50426212a138ca0d086618a455b83c71ed9099615d8e33055609760aa8ede84a320a49e6424d8382248211bc3a50eb615342a988d481270e940494233874a28da114c3a500ae08a41f1886684530e941d38084842b0e9441841eb85e60d9c0f5421183fa0b547cc87431f2d07f646c845b1f0d07e61d28bd083d70e7417741e7874a092c127802683b72a6c85941c9874a105a0d2d13b05e1066e7cd82d51f150646106844a831f2d7c533819c81fb15d407e418985be0b4c8624137826e24b47944137859a0b5478e41279076237a081c95b1e5103f641e80c7818e0b7c32e40c7a17a0b4c7c940af874a009a049c4210391009e03f82eb05e2009c4dd809280ff01fc01382eb00ce1d7c43c80af112619ac1788829086a18f43fb8d1721ca176411982c7018e015c68880fd0b922b6c09385e681fb039c09f815500be318c3898af0818f0bc41758233058e2f7c06380e7027e055402f85e70a16273c5788bb0818f0bc42e485e7024e142c561407f804e01fc02b86f680ff009c03f8829018e0f845e840c785d60bc4606809114423b64378409b8bde1b4c160406780ce009c1788a1705d5019e1d280271442139c063809b05d61d7c01382bb0ffe46e407e83a500ce224a07ec4cd271e2ae42ec40c7813602be3b282ea81370e9404d80271062173c175409b90460bac0498821004e0c6c0aa82f081275504013405d87c62982013c09b05e20bac07480af00ba009c00587f123f6024c76c8241074e0e7c05cc09b0c7e4b741fa80b4812702e41c982f100ba009c0058821103e1fc48fd80b90f421e4404d80e901d6031c00d809301c603f43f8809b0609031e3bd80eb01c603a404d80fd049a26bc13d8343107e2b3c0cd80c70e3103f63bd835d107e2b3c0cd8719018e0e5428a8715133213944e140c7979e015c3188dbf1b221564a9b409386ba024a05cc00b0fe247ec013805d015e026c05c93af031e18fa05cc00b0fe22084324802700ba02bc17880e301d20bac04d863d09b200347e5828b05460a84129884509c62a4452386290e2213cc0c4829103223c12005c0c723f61fcc013805d015e0bc4074809b09b203f405c82370186002a05cc2f101d202bc02e8027018e0bac18680eb01c6026c05c922923f61fcc07e809b09ce2604120822881fb0e9c0068f6d073e0cf2063c2eb061a026c1c840c387f215ca049c83f0126066a05ac0b51fb60d2483840b586a23fa2005d0431f9a3ff4005901880eb1ba42414067946e2a14048854317ad009e03a80670fe247ec3c8879f0ef6026c17880e905d60944013881b103e)) (q (ReplayFast.packedGroup 6 0x3c349e7902e85b7299444c82ea85270c3412f8786843317c4174406d85b6015c589406b804e0bcc07482eb017e2a740a9806b0dda086419d806b05e6009c074808105d602fc54e89d500da0a4a19dd05120a61cfc813421980d61bb4179802701d202040a982eb017e2a7407289d504320a4c82890270e920a96152904e85270bac17980bf004e03a454e806b0dda0f24191829320561d343f2905685271d1c3a587e5205101ae0358757093e0c8c01382f301d201ac5498739067602040a982eb017e2a7408e89d5010a297c4c2829305d2110430085e709ba151c8298fa91d96404224fc6df00d70bcc01380e90102054c17580bf153a03944ea876704320ea4035421993022bc44bf406b85e6054c19d8323010a1d9c39c802701d2020417580bf153a047410c8fa9209e409ca0e901100d60e4c93142198bce009c17980e90c02275c17580bf13aa151c29a82e90856086424f861113061af21e4c6ed00be19aa19dc2eb05e602fc01380e915a9009e17982eb004e1b2c05f882303b9050617582f30d7e0832076c2eb05e602fca668a6d0c72202a04bc2030791009e10082eb05e602fc21a89c11a2e13a4013833b05d2025c16784930922236c29e80ed0f3e1e443cb91070c661acc3bc40ed85d60bcc05f89c1040248a48fd8abb0de629640a0836d077e4e7c0764097812e4c6c8fd433b89d20bac17980bf04020cec02780f309e650b40764779842a17ee54b880110e50cee03d84e9004e209419d84bb05d60bcc05f86f30ef253344ea87e5042a03b42fd813d0512275c4a440ed874e03b219dc33b05e520961798201104a13c42b5942d07912096175863d0e31009e1758825004e0b3c41582e9141a21da415c4930922236c3b1853c904b0bcc19d82f305d602fc079804f059e533429e84911ff60ba2411c14f0a450b3ea3082d528c20b3c83c42c389261d6c16182d5213104ce09990d2859b125c2478f3b059a3c7a11cc23905d1204e01389a483a7074c8604525903a1f7410a42218442149440e480f97ae015c15d476182be16a225ec4bd05d114de3b085368843108402b8c4485f70bec376480bab1a090429142db8c6e0b6a04bc04f22e2025a3ddcb2f057115a62b482e88713554410a42458dd21a0c1c482448f730904459435786ce0d5a3ccc29505e11bae43986ea8f270a5412989f4870f0d1c81b437f86de408c1bf83872042402c1a38ff9053a0b9414d9029202a40ac77e86ef0d060e2413b477d9ff20d4c1a88347205e3f241b190208a27144c432416182c2048419247758de21dbe2a38232844f006405d83ae812f2824175406d8882037c0a9804312da260404b806d044e5234049475b918e42da3a1c56f05d11d06368867e875f11041d7403d86a600f2394ca711e651c6650684fc8e27124c174467984be0ed204ec09d05d112568eb927488fb11dc174445fa99e0ba222dc49508be116c2ac847c862750a41898678885710ac02b8bb08e0306d429a89f7122100c61bc868500611bfe40f83228def30fc02b847c8de32b941f746e5876e1e1a34bc30d0ecd0fd63b389e105dd0e961d283f48d1f0e944824111874a04420b8c3a502e1030e1d280c280ff0e9403f4403874a100a1e4c3a5079118fe1d2863e8cd70e94560465d874a24ea28bc3a50a2d19561d28aae8c9b0e9456641f7874a07da2c7c3a50b1d18de1d28ae68bef0e942fb4319874a0c6231ac3a515490cce1d283328c170e943054627874a296a306c3a5104918161d2886683c70e940f145f9874a17e2261c3a5098507c61d281f08c030e9443d45e7874a2dca1eec3a507b912561d284948bb30e9441745cf874a1dd22e4c3a512a9169e1d287928b230e945bf457d874a2dea042c3a5010915ce1d2876e8ab70e944e54037874a00da2a9c3a5106d150e1d2886a8a2b0e943724513874a1832285c3a522dd06561d2819482df0e940b741d9874a0762283c3a52af10c561d2831485930e941644371874a0dc227dc3a5228513961d2912a847b0e9411e44e3874a284a260c3a5141d12d61d289ec893b0e94508423b874a08ea1dac3a5076912661d28daa891b0e946f44483874a368223ec3a51bcd117e1d28de488b70e9457c4431874a308a217c3a51acd10ae1d28c9288530e946d14421874a37b220fc3a51be910761d28b6e88370e945c84419874a364220bc3a5184d104e1d28bfa88170e9461043ff874a2c6a1fdc3a518590fe61d28d6a87ef0e9453b43f1874a10721f7c3a51a0d0f861d28d0c87830e945a443b1874a2eb2196c3a518c50b6e1d28b34850f0e9420f4265874a344a12ec13d01dd06861c9800c80570a1c360402781b200ac3138027149e0bcc2b483c1149903b61d2832c804f0e940158625004e036405e82eb1042186c31086150342097411886bf01da0ec41cf841a81db0e9406c80bd1aae009c0d0802b1042189412e82310c4e13dc076800d07d21e4a12ec3a505d6186c31086150476080c07a41a1817a036429140bd874a293401584f7009e036441086270c4a02f40768903039e0e9c57740ed8ece12d468b81a0817b02f407640d98056097405e804f01b109761d2802b149e15b451e40d9862e03b2015c3a50056097452683d501b20b6c27a84ef0c5214c43e8826485b700ac52b825d149a0b6c37083c19a2e45b216dc02b14ae) (q (ReplayFast.packedGroup 6 0x1f4415b40b1864a116c2a880570b9e250c37b4035862e1bb429880070a6e122c23b80350292056c94f91170c46189426989df297e044410a83d10e5617e49e4854d0ab6260c4014035862e00d43768537253e1894311861d08ee191c29880ab250e058c1918a53079205cc25c4035862e1bb429b810b07924a1c19140078c2218f40038531016200d418b86ed0a6e00a494f919f08ee05240a283c9297e0c8a01ac63b0c7a00d4983800701a2075c0f182e903fa123c06b41fd938e23620f1c63d000e00d431d930701a2054405580b083af18f400380350c764c1c0688151016229540a781ce82a314c425d82e90286295416686ae81a318f400380d10eea0ba20a1c0d70922040e081895b1341035e0a182d305be42da068c035053e02c431d863d260e001c29886111ff6454c37683230a6e4ca494f919f13c21acc1e440b18c7618f401a9307000e14c43098325299a00fc174808f0f720bbc2f880b1053e022c50088b3097208f4110865481630c9401f82e9299a14c4983808f0f7202b425d408f852e0a6425d403f8aaa152c2e74035807e001c298863d100200d419294cd0c4e15ec058845b0aa2083c1d680571286173a01ac03f000e18ec31e8611006a0bcc4ea802705d6279c50c813d029e02fc1bd86cb009e0b3c24882e9253e14dc10986ec807f148c003863d0c2200d4a6682f110020d344d340358a620c5c376853700524ca494f848b027e2272014c2e9046e15242e74007806a0334003802905e61d8450f4029852a18ec31e9307006a001c0148801007e057406688b2805300d406688010c7618f4983808f005222ca047c2d305be431c85b8fe704160d544a9860506b242a2014c1510c26185431e863b006a001c066880100521bb408e930705be0b4c85b810301a2015c06b82710b9e347411d85d703a2023c27f40d1806a200416982df218e18ec1af90a906960d943024029819a0b4c08182df260e0c94068860b1876035408f83e307b200a45f58c1120563eec0b78e3c82a300d406688010c7618f498380070ec60a6c16982df03a60ba42b780d1187600a4446902a807f03340688c3b0052078c4594007806a0334063886f052e18ec31e8035019a21bc983800705be434c01f84bb0e26435201fc035019a21bc14c80c6806b18f401a94cd007e05440a980b6807f18f401a803f299a07f40eb80b702aa0be20ebc63d299a18ec0ab8a03039e280c98f82e914aa1b2c01382cf1056124c28986ed11b60fa43f2865c807f18f401a94cd007e02dc0ab81cf0337295429140b78a7a2954461403f8c7a18eca66815102b2055401f84bb053222c201fd4cd02b24c1c0278a09112500d601a803f016e08f450f8f62816f07f4163403f806a0bd40fe863b0c7a18ac30883170dda00fc4cf840b082e4db43828911122a238c4a384eb131e1d4426282e90e224cac218403f806a0bd41148035062e1bb431d863d11ae1c1468e8035062e1bb431d863d0c56175c17b8801030202dc39193070b5100d60fe863b0c7a0bcc40093070336050c01f86ed006a3e1c46b870504e218042058d1d0b164bea01ac0350c7618f406381fd0c560b540eb899f0816105c1c8936d05d224442b288e3242a10c20ebc035083e075c459441f8c7a18ec0fe82f3260e050c01f86ed1002066c31585890b160f8417bc09126da131c4a089110c02181c4718a6282873e0416a8f8e807f20a4191863b006a031c2b791d505d207f431e862b0286150c28a864f00be244405b81d710e206041c89431081500d60fe863b0c7a0bcc06387b9260e074401a85790be202b414e92f8806b18ec31e82f3260e20040cd88290ec60c8c01f8f8f1f2e0a6c1428ee9006a3dda01fc2f305aa3e0401f800d0f060fa44cf41fd8c7618f402b81fd064a533417b841f07c6200430282f31f0e1ee47c5930703a23e0401fc35906ca3dfc01f8f50883f18f40fe94cd083e287c437441f83fa18f4a66863b260e0a5c14c8a1f07bb3e347738f9104b312ec38941fd8c7a07f412c815502b20be64588a55108d09660fe8057083e0f7437682f90c7a295412c863f925e4e6a1eec31700ae18f41ee8a55083f009c1f1860487bb0c5c461831704b3055c0e741fd83fa28b412c8f63062e015c31d863d0ade0ba45728bd907234c4c4bd81810ef61b7a12cc62b00ae07f4516863d016e075c0c0839108863fec174931317a907f631e86ed05f207f446b82299ece3e1c0af8f9283fb1bb431d863d03fa34740eb87051ecd07f62eb81fd00ae18ec31e880107c616a4302930706ca1c8a0fec05703fa18f45ea41d78c7602dc0c081d70c762f620ebc057083e024497d8af2816f18ec3a681d7016e015c048841e816f075c118863b0c7a1d3468e8c49133e2e6c0fe83dd10520c8c315863b1892194c4cf8231016e2084627891707c61c5431f91ab04b2300a0fec62b0ca624544a3870505f251a40fe84fe83af18ec31e874d1a3a18ac11d8af303ae31244cf8653122a251c11486ed0e0a0be4a34875503fb1c44361886302be07f2114c63b133e20a4114832283af18ec02b83e910ca0eac0eb83950c76208418c474d90021b7c0af829510dd1b7e31d863d05e64c1c01446b3827a0bba2f2c07b02c106ce0d981d1010a1794192466b952e085231cc47b1316517c1da44dd9ff23bdc0928f9e893f) (ReplayFast.packedGroup 6 0xa6c024800701560c2c234927314e619a488a814f001a40ec1ad83cc807f0a6c0248007086a00fc2349273252a1c5c914857f0c761fdc02e830b00d50176a91887506120bc2023c385070500fe14d8049000e00d60558029854210f2013c3db16c9001e01a8007004e0bca003c03f017e001c01481dc807f001c01a829b05d5009e14d8007807e1fdc0138029006a001c10082eb0556011c37e80970c51011e013803505d60aac100803f000e1fdc15b403f804e00d4274402f9dfa137c0968f5a804f011c01f802f0496009c0148035000e07ac10a805d10061ee43fa8a5114ae265c0df85f30d3e45b425087b12b1101760178035005208f44594047807e00bc01a80070fe207ac401403f805e009c0148325006a0bbc081803f13c2011c063812d02623e1c7c4873d0dd9011e0238007005e00d4177803f018a27044018027005208540ec8797149a4cd2023c02f006a0bbc01f80c5103e030a01fc02f004e00a41928035000e022c01f86990d3e1a7499a8388807f00bc0148035004e0c9404582ef007e189406489df14dd00fe0178029064a00d404580270af203f423b864712fa0bbc00389310dd600bc0148325006a022c01381210af2092c0038215008e4cd452683ab048100be01494cd007e10d406e8029006a001c017805d0ffe138202ec02700520c9417d800710061fc401a80dd0c8200fc1a2802700ba0ba48cc807f0eb608543e2825506ca049a03fc7f1009a092c013869f00fe24d404d821480bb037401a8137004e00a41928485010e01748b684f7132e18fc2ab8b5280bb001c40187f30fe21fd406e8035026e092c013875b09261abc36a8214807f092c52188990cca00fa013c0d7005200d4003805d0732009c17582ab0ffe02fc10980ed0b26226a02ec0d7006a001c070805d017a186421a82db100502f606b80e1006a04dc01a802f0052001ca6684cb21ca00d44ea87f30fea03643578623017a21dc16182e880bb013401488bd00b9038606b80dd80522a5206bc035000e25f417982ef141a1f4440188290d3a030c00880c904da10d431440c3806a0bcc00382ef0fa2200c01482b90cee1ee44cb9076816f3c8424784971e3d024e84d909709223c8a02fc21b0221011e0ec82150da624d2014c0350052011c061805f0ade0fd4a65405f806a00a4061804700be024c00386ed090a0bcc055810301ae052c05b821105a6062416f8fbb25b221341f68327050a421205bc2ef12fa1be43ee80b70429035e177820d13c20592061c03500520a7417940b7862a1baa023c03500520bcc02f804705de25f404982e922e2035c05b81fd053e050c06380dd018617e206ec0070fee1f643b1831503b22cbc37540c3806a0ba41799171053e050c063869d05de25f44ea8007086a1e5c3c886330ffe1d8c0ec8b2f124e17ea02fc0350052017c17740b7891e124c063815d0205011e01a802905de0bcc0498007016e200c88a86230fe229444e8955b008e45b48e2823a816f00d40f54029806a02dc175802906ce2aaa014c029006a02dc1758007100644543f88047018502de01480e1068214ac014809302ae00d405b81410d7e16ac37640b7812600d401480e10682055c3ec80b709e6204c3dd8027293e2a7a05bc0070052024c0ab87188053024c0a78157006a001c05b8029017e270452a80f30de6200c01386cb009e0b3c24882e911a212ec3ec8a9e81870fc4061818c8053001c01a82eb009a00bc049814f143201742fc8435109e1fcc3fa80f302ae02dc4ea80290dda03640a88357260d036634c8740812700d404981ce80bb00d417589d5000e1fdc88a805d07a500a6014848b0a6d024e04980d9006a066a06cc0dd006a024c06c802701c20d9c1a040dd806a073a06cc093006a039c07080dd01b20d0206ec035000e0bac55591150bf103665058522812700d4459408f90520c8a03fc4f715a500d60038093062e01fc01a94cd15160364060813e806b00d404782cb0eca024a047c0930eca1f44506807f006a001c40186910d3a023c52680550f422b4a047c29901ba0a5c04783dd05d20b7c099407f81260c5c01a807f14f6024c5068317000e44f4a66804f027f1d9427e407f80fe53341784111843a087c49240f58b8a190a06ec8eb21a9024e01a89a7012605540ac80d5852a22c2049c9a7006a0a543b0886e80bb0d84505403f800e200c88a893504ce17e201ac03f006a0ba402e83250a7e155c2aa80071a6a03648898420807f00d4174805d007e0c9202ec05d006a0c5c17486ed0a921bc202fc0070fa2200a02ec317006a14c430480d500be277c02e809314720b643764093862e14c409f864501250176298860900be0d0401a800700ba1404470890681ab14c4304803501aa0c5c1a087d90f75035614c80ae80bb45b43d08a4c806b00d402e805f852a02ba02ec03501aa0c5c37680ab00ba079c2988007141a13f422c805f0b6e17142e185c1130e037414686090325017e01a8531000e283427e845901aa0c5c37680ab00ba079c21980f50ac21824aad942d0cae0554a5f832300be10ac2a085e680bb191c21a805d02220fa4217854107f104462188541082d035601a8531134e036437088770a0212ec26881dc81a319c42c1896a806b00d4a6680b10de20c9400380d50a72153c210864711f61c9c1208e2f1eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x15b419241e18ace0c920abc1570649057e0af8324827b04f4192415982b20c920aec15d0649054e0a983248143028419241df86160c9204ac0950649041e083832482130424192410b82160c9206fc0df064903960728324829f053c19241dd84620c92082c1050649076e18b832481630f2405841d78c5e2bda0e7c79905dd03460f380d0839b0e940ca400b800e002a0c1c62f0305071e127877e838b19ec0e240cb8bb6032a00cc091003106e61a2879283630f1c3b4417182e2163a0cdc0070899064e2428576831b12142fa4189890a11920c3c48508d505ce242846682cb12fc174415b896e0ba20aac4b905d105462ae82e88297158c174414989520ba20a2c4ab05d1050e22a82e882831164174413f8ad60ba209bc56505d1028e05182e8826b128c174413389420ba2096c6e105d1049e36e82e8815702ac17440a5814a0ba2092c6d705d1048636782e8822f115c17441118db60ba2081c4b305d103f625382e881f312bc17440f38bd20ba2078c47b05d103be23c82e881db17bc17440e786a20d1c7f640e189ce19fa06ec48300ae2ffa06cc41d00ae2c5a06bc42900ae3002067c48d00ae3102062c3eb0835030e25a8057135903062608057136502f629383f681771fbc24e40a789c6015c4db409f8c9204d2045c007147d02160f382a880b7479416e40198032015c24e82af065a06e40f9805b001a36c41e085ed010a0c8c2ef891f0f5643c48bb890f1226099407b9147115e24043fc80070c76208492994830f9e1bb41f9877b06961b1c012957d2a72466c1bc82e9005206741378638810b015c1968019055e207c13288290f2a09cc376957d0a9a1bc202dc057065a138c2608019055e0edc8e283c10d9a016c37f826480b73c5448988691202243c4578a4b037218c48d48085030e0c9407c805a8033022c1d08057013e0c8ca01800d1b6200641e0409f8fee1c5c3fd8057082253a440f839f22221c4449f835d0576021447783248117015c196405d800e1c32013c6e305d10086053832480331f1410a8739072a00343a2839f0032104c87883fa803300643e2820f123e27ac4898319120218ec88a877b10ae0aba00cc20f03ee100c326891f121e451c92984991e8a106200bc24b00aa1a7c1ea930722e249f401080170f2a27e41ab87950bd20064013809e80331864401401780aa4c1c34f829d004245c42f483d5049600a40038679002e1fec00c867d0cb6186c103883512d227fa00cc24b000e19b41588479058209f44b4875d055a53b200bc007004219e41b79307050a0a748b885e9090a00a400b864b0b8e08ec25f8e6d1d0a387c18a82770eba22547448e8d121610b200bc007004219e498380550d3e49f414a8285053a45c42f483d5049600a405e89350116017400c827528ba27fc00b89f10716141ca0d856f064a090408b8b0d0a2e02442a9405d8052092c02a83d5260e45c434f927d00420d5c14e8295000e19e405e893501762d9455c808b064617a422180c10b9a11dc25080c3019a439402e837b010a03142f3806d0c0210ac2f0862f0e0103160ff91cf225213ec3b3852481870bbc03588490dfa10143f091cf023503062f484bf008e174c283856f064a11741208121015a473c288408b839a022a05ed30700aa1a7c93e80bb16ca0a5401091710bd20f541258029091253b411d8969039a071c05680550d3e49f41ea87ff21c9025e04b902c81774c1c02a869f24fa0d5c01091710bd20f5412588ad004e53b44fc408b8b9625a40e381cb21ca08ec056406b8116017e0b2832480430a5405e930722e201ac8bf85e90042171c18a89910b910086014824b00aa1a7c1ea930722e249f40358b65017a0a74142802101760bbc3c7839f22fe017c37c8de30189017e014824b00aa1a7c1ea930722e249f40358b65017a0a741428021017607841cf917f032212849d68a1d0cde0bbc8bf85e90ffe212410a94951322135c4f2823d00be0874a2e40bb85de07843c7839f238a001c32488210fe22124061945d06f6033c060866d067a473c05d40cf8c921be440b80c585da2ae2061c7f10c92030c40b92a1286653c441a40c38fe22084324878f000e030455c866d0dfa279410e80bb8c6a072420386ec8043008405d825c818311e43de86c0804307848e2828516ca0a742f4839f22fe092ca2e80c10042030c55c8883244e055c92091630b8e03140068767225220d419980c9979e031e1eb81f8818b1bb410685372252142c41a8195019d030e2f482c102ae03ba060c00706f625b4a4280c10b921ffc4f240bd8052015498391710d3e49f403585e916ca092c460924703de0a5405687ff15fd02b6177840502c101fe32487bd0ba501ae0f29307033222b48e280550d3e49f48b885e9049600a4035801907660a7414282950c7229144f8807f1005026e810834b205d025e785812b1ed101fe8e283b30c721fdc41382ee80d74c1c8e280550d3e49f48b8839f115a12141ea824b0052001c0ce829d07660a540ef806b01be06c4113946701e2200c88a8325093e07242b986190fe624d423c81e91bc61ca400681db069604947d1406b82c203141774035862a2792014c029015a00a494a863b144900a60248007053600a401a8466807f0f34006402985360124003803f0051017622e88830ffe4d0201fc63b007e) (ReplayFast.packedGroup 6 0x4be06a87ff0fb616f42dc85b70ee6001c33286670d3a019c48c812f02fa0f1c8af412f8c7a2a44ab682f30eca0854184873102570efc54b412381da15a410a40d580320326302957d0191032e1eb82c6810f021c1eb83fe818f24749ff82f0809b013418840bf85c60b9c057409784be0bca040c00703bd01a60fa826c802b008c00a831109d9015e0e08228803301a402b83e1058e0cb41e080811502006419f921d04ca47141cf881f001a0abc9e9835c81230ecc191408180d2015c1e083b300ae0f8403483c106ba27ac1d3800c80d308cc0e880910476015c003832d241201a4540801906660e4c0ca406983e63c5448888710316032ca8f81df019a18c4525818501ee1792031c1e503d500ee2aa8420805f03bc0b24001805e0004002803b012e01a4031902b201622cc39c8763048a40a2031c8b30e7204ac7b38f570ec6018a034c6ed00760bcc14e853a809700bc01d804b0dda14ec08182f31166098c17785bf0b7a16e42db8161032608043f18215094a2a5c31e899280970bcc459826104c600ec04b8005000200bc39c8763009608642f681872a7a2b740958f5700c709147b2404b805e00ec17988b304be098c0b082ef000a1d8c50a87e709da24d4410800d0b7216dc33c806300d206340a5804a80d318ec401878f157219b437e822307e1018e017803b05e622cc12f8263000a1d8c3f3867902c20bbc50a84ed126a16fc2de85b9071e018c0c6863b10061e3c55c866d0dfa1f82031c14b01e6451440191550961012e2588f1b008b0cfc020c3df018d00ee01781610a3a0bcc17788b3286609842588041038d001614282f280030bcc78482ef1dfa00bc0b080010eb21d8c04b873f0dd900067848efd1dc60b4c13082631c3600bc78386830e921bb43ae8285012e3be435686e90076161c00083011146227c45088a710724584484890d085a1b24a1c84090e3a1c6c38585e30f52018c162400185a6015c50d88a905ae24cc78183ed12a250e426c8001000a1a9a01dc6e90e921a0c1698a1b11520cac0c3893300ae3c0c1f68045007500be001812f005e04c40b5403d879a05e481d4039815605aa016c10b02d1000e016902700060a8c1508038805b00cc01682f505d5000e019802d05d60a8c016803305d600cc01682f1005a00cc057804b20a21bb4827873b20a600f4027806915a603cc0408003207e01f423e8028800700b401988b52002406c1dd8002810300cc800835306a241544568fce800708d445d88b722b645ac0019518807b00b401988b52002406c34d905506a6233c81f83bb046a22ec45b915b22d600f4001c0031fb101a601990010d1200b445a86c700d2013c040895102e61a6c2c3905506a61e241124081805a00cc0574069805a00cc178404b805a00cc45a830c80670a540194039a09e3c1412c9046806700b480d9027000e098c130829b1e0a4144377829d050a413c16090110d0623d43558493048e2bec823402d8066012c800802d1ec6414401c8033009600b417980691e0a3d8c0408fa920a2220444383ed02da02fca1990530e76413c1468571202102fe2d09001076e08d41a9834706a241548198fcf06c60a2c151836f202209dc827408181ee047c0b140698066012c01682a105e5012e016800705c2409c1659051053e0b02019c6ed005a3d8c019902720a20b7c186404385360bca019c02d05ea0b2c14d82f505e500b605f806901aa409c00382e520024144019800f005a03940258043009e11b40918fcf1e0a411c443888b10c205b44488115129a0204376800d074e0a3c82982bb05a2021c222863700ae065a147d4330e4a1d5c78d93dc8103001c15282b080670b3c16680d5204e001c82882e520021a3403480bf01020c440918f05117e00cc443830702da0a3c15b42cf81aa409c003905105ca400434680690e720ac4160943313e60edc40d94f5038e27bc7829423110e05b40918658859b0354813800720a20b94800806909b2048c45f8887111605b444882d120a60a96a19828f876e08d2091c34506a60d1c1a8905520663f3c19c836280d3035405f824f1cfe3a04091828f000e010c1a282e520020d4c1a3835120aa40cc7e78179069e0dec9c3859500d1035606a82e2851f3ea4091800705ca400482888bf11020fb4147901128760a92165c4df02d50b0e1d4800c85831d2c53c42bb8562064415cc12d0dd90ade19f900120a20f5c34688bf1116224438486e70f0d0ac619d8703205a1d2c82d42ada9d20cfa097cee31dfa05ac0978f04805f00bc0b542ab817e0c42091c12302d10aa60f086ec84fb20fc1e5833e84eb1edc13c860284e7049c376402982b600a40b2427192d208a2116c1cb082a54cc28e822c811f4254047426d899a082a133c00701d2140212ec0ef0ba509560a19398849711f409b852c848307a419a423d83d21bb207fc7ad01fd08de00380e90d2108c634d8186845303c42e94227815205a2110c30d0dd9086e013821381da11f40b2421181e6050c2ce420d82ca477c0aa420b88fa14a208ec11d2295080608e8a88832704740c941fd823a15d208ac11d022907de08e823c83d70474120416b82d60c920b1c1630649059e0b3832482d305a4192413f827e0c9209bc1370649028e051832483d31d0c19240ab81560c92054c0a9064903a6074832483c7)) (q (ReplayFast.packedGroup 6 0x157c00c88210baa16dc0458073873e019e9eb87cd12b24384033942d04ae10842c885ff0bcd019e00c833f07360f5c95283fa80b31a743ef8b5f0ec6499a025c0af053a006402580590c0a00d401584e7015e0a6c14a85ed011607ac13e85eb00ce01c6376850b0a75019e2f6800701161ffc05782610eba021c8dc833f15720f4c13f8a1480b3012c2f685eb006a02bc015863d2afa23e4aa2833f042a00340f1876505de13dc2d18581023a021a025c0af0096026cabf404b8c7a15fc01a80af000e139c34e879500ce012c07184f70b3a06740e0807100b21d8c93383150d6901c614280ae80b3006402c879500ce001c27380350c7a012c07184f70b3a067404c87ff03820c8c045877b0a6201e40c7847f157246e4388875d0dda1b1ca7d87cb11d225144b0874f22820bf4286843080b315fc033800709ce18f4063804b01c613dc2ce819d0382022c03980591352146c25840598c7a02bc03384e7006a012c4d5800701c613dc2ce819d013201c41cf81e50f1e1e543ff8059019a0c8c2f1808b0ef61e943e6896110ba020c55c87c3102e46e2041c1d10b0e14c400384d90d461adc29d808325aa2154a9e900f048a4132041cf07010602748099049203a415c3458246813b074c85a87072185012e02580ae80cf02bc31e808b00ce167404dc4f70095022e00380e903be0bba033c019005618f406388ff0cbe0cfc302803500ce021e00c81eb010e0ef2033c0af000e0a5c17780e90b02047201ac02b027e15a401a80f3028655fc3c780af0d3a18f410880c704aa15fc10a831500ce03cc0a1957f0ffe18f4108857f000e139c0d6819900fa2ae48dc84cf102e141402b89ae80fb03bc09284bc80cf0c5427381eb034623fc13e8175038a139412e867e80a323e410a4035806a040c07682190ad204fc01580af0dda07ac13e850b052a14ea01ac5690dda054409f80af005618f4273803503360f2c32f8625040a080c4ca837b03ee03c404e805105de13dc14e84bc80a3006414c807d09621ed442040358ad202bc033805101161a743ff80350c92207c35481ab02ee2a44025c29505dd00d603381510ad2022c3ff84e7042a012c03380af02a215a404587ff042a1f4c31e81d901de00d417784f7097a06b40d3408b815e18f447c91fb042a014400384e704c627e453f80ef03525622033c0190ad21bb409f80af0056019c47c82150c0a0ecc0f583a1052a026c17e81f080cf139c3ee93cd015e1a742b48215124e1ffc19f8295003215a409f821502a202bc015800709ce0bbc27b8605053a0a6c25e83d701e2105c4cf8431135e18b447e91cf0761012e3c58733237100d614194350d8100ae025856902a203543b9863d000e00ac2db85b90b7a048c07680f301fa1e8c8a28067123200d4282862506121324095403581aa012c01580ed01e6451403385b90b6e1ffc0d88a90805703543ff804b0ad20544003802b00ce036c278808b006a0614548918902f6094a0c2c7dd062905ee2838773077e1f7410a87a30992207206dc0d5249a18f406d8505099e185c30e802b05e6019c06a804b0ad20544273817b0b9a03bc3c58215071a05f631286170c3a0efc6c2932c82f7139c2e987d3042a249c34a82a1097904be273817b12d24ea206dc0d500961dcc0a1869b146500ae02580d50c7a139c09781630056265428280db028604cc0a2861b02fa45148af93a904ea20d2015c12f02c6035434e804b0ad205443b9863d09ce13bc26784d10cfe03bc0c2881f0fa61f64399802b0979061610a914500fe24742ce896906c5036e06a87ff009615a406d41638c7a18741ea8504825f03543ff804b0ad2001c278808b01b700d43ee9144811703ac07184e70c42186c0be93a9135e141c138404b81aa18f400384e70096022c310861b0c4a05f48af93a9040e0f1c0338995106a25a406d85070ba60a5423f82ef032603a206dc08b01aa05f48af83c700ce012c4148765228a0bbc27b812e811703543ff80d5011613dc27780db081a11844f280350c96078c3b281f705de058c96e915f073e006c08e800082c70064324864b077e1ed425885a71ca1036e06a869b0ee628ca01ac7950069022e045804b01aa14c431e80db0f2a16741b1839f0309036e045804b01aa1dcc31e8163034e036c1b1866306be070c283850500ce187430b84cd077e361440e83a30429058e04580d50fba006430286ed01aa001c18a8323279a2d7c8a286c7137a058cab68a91032605e60ef82f282c7398c1a88e968117012c06a863d000e139c0f1882110521d8c3b281630b0a15fc30e918904a645144fd808b077e26bc00c839f04f60a9c0f5860d0b4e39da0b1c7651052078c00680d5025e45141798a910cc6192c0fb82b4825f18f4003859d07ca05e445c8362809703543b985310b6e16e43ed87ff025e1e8c2f681630036004c0be8a91030a078c3b281eb023a012a0c2c3230ef61bb436387cb12c6463400c8b1524ea08ca0b1c01901aa1f6c3b9812f0f46164c19187ff0b7616e42db877b0a6218f4273915f2752058c548956d131a06140f186ed042a1b1ca7487cb0e222564472950517ad06160c9875d0d61058e06a93a922be1f6c3b9812f0f46164c3ff85bb0c7a001c2738625078e141403380e9135e09ec14d829d0c06058c50a91b91571058e3ae851d0325) (q (ReplayFast.packedGroup 6 0x1c631e88f90a5e27e2031c0010dda001419180350086016c02294150c7a139c0318ab900cf050c965406380320004021804503221814002863d000e4f348a287310e5e48f440d82e5082e0f2ca7f4045852a006400080370d221e142808043006a001419186050dda01145af8143139a1b1c2ab907b06a23fca022c019000200dc28086910f0a1a6c26780350c0a1bb42da80450aae198421340458032000401b869109a2133c05782bd149e295c28087850d3616d41e783f30c7a48f4398877b006a001419186050dda01141908063084e1d1c073406380321bb40028323006a02bc00080370d221e143bd84d1099e0af45278a570a021a6c2da83cf07e618f491e804509ce2ae43988605000e13640d381e50135010e151829d0032001c35d86ed006a016c3028005000218f4179804301c6155c35e8ec30eee3b1483486950ee604bc1a892670f461ad42ca8fe480b7006403c4043800a001c071863d0d7a1a54354877b0d761b0c01a800109ce049449a831500864f343d187870b6a1dc402d8135095a234c4b483b480b70c8c376805b07e601163e58965119a39f402540438c7a2ae408c92ca806f001c05f4035800218f400380e9247a00d439981df05e60a740c84035800e03a401a81df008500d6273800104ce08dc3c2869b099e249c268863d000e03a491e800501020bbc179805f02d60e3402a80350b2601648a2803714d500d61c686170c3a09e408d801f130205f2002c6ed0fba0012017c1eb000500ae0d6802e800b006430280012afa1e1419f8237076600640f580030ab2021a000c0190c0a00ac31e8007000201140f1830d08ea019c002958d01150016033802b0002001c022830d0d7601c43b180050ffe11d4179855f03c615a4039803509ce018c2c081eb11fe047454882a706e205c2031c0190b2a161c003830d05e6038c35d863d10421364469819d01320a9c2d98063062609fc03b8a1d09ba0e7416485d308a6169c7664067803200ac0008007008a0c3435d8071000a0bcc278855f1042078c2b480730c0a1dec2988067073e006430281a7011501c600c860525ea27d2022c019000a01fc0038035008a0b8c0ef802b0ef61814000807306460bd403881510dda14c426c82a30542018c041809b22762d7c0a1859500f9026e04d83870d020d1c81c409ba00e1cec80240838f9625844a387550ea61ba480180070d1a0f14386915d0e5901fe00c804500e60c5400287ff0002181401a802b0c7a27d4424821500321814015800113ea001c0ef8005006a18f4045839f00fe07dc00f80b9043e0c2203fc0190c0a00ac0008fca808b006400086050056001c17980e9008a01fc041839f011707ac7e5408380320004179800701d211d40398605000a00ac31e83b52b1a4f347e581f7003e1e1a03fc0730429011600c863d000a000403982f3000e1aec07184f1062a1ffc302803509ce4bd43148ac911fe1e3c3ce8595033a2bfc10a8007008a19b4240807e80e71f7400240718c7a064c3309364800300143ee80050ef6000409f81e30dda0c8c36387cb000204fc298832312c646342f183290465000614d8035000e0b9431e80710a0a133c26686250c2e4cdc1308163000a1a7417084e7000201cc2b4821900fa1e2c07082150ee2015c08a816103ee027c4cd4073806a001c172863d00e2141426680731052064a039c035000e0b941708071000218f428284cd000a064c410877b00320c8c1cf93d704ae08ca038c019000e098401a82e502c6001434e82e10c0a14c427780710106061c8bf8593000e0984172816305c21dec14d80190646178c000839f00e607dca16833f01161f343e593d70d8e1d12045c01912c64634194808787ae105a041c0fd028604cc0a2800100e607dc32581bf0ba60ecc4f44073a64e07bc0de80ac80e313bc003803505ca058c002863d0b3219844fe81a70ad203f4099817502ee20441d9821480b308642f68186800b006447c8035005618140028569042a095402c858d1ed9016647c8569042a04fc00382e505c24c3c1d98145000307ac000400580321814abe833f11f200140f1821507660e841eb81f0800b006430291fb0c32187c91488f92afa00d4015863d000e00147b68309086e114423a83b3061a0852002c78511f255f427380350c7a001c17282e1132a098c98789f9030e016403882150ec61d74039919b000a2852039c0190aa611441cf887f15bd01c68b483b308a1016631e803523f6186430f92292afa0c2201ac019006a0322025c01903f100d600c80af006a1a74025800704c2061c04189ab09e2139c3ee8b5f126a1e8c3b886a900b2022c015860500e607ac13e829d053601c42af8087067e197c1e9942d0c3609e43da80b28107022c31e800701060bba039c0190fba0c8c30280af0d3a012c5af87a30ee21aa402c808b0ef600d429884f10136157c039406780320c8c2f1806680e7006441085e300e5026e00380af04c2139c31e893511a6022c01a802b062a08540c98a910ba6146423f881d07a626bc1cf81ff039101e617e81f880b31f6c31e80af006a012c02c869d000e09840c3808b0ef6139c5af893500f20b9c041c30d0a0a13340c940798032012c01a818d0b7216dc01582ef152218141918ac900f21bb436381ed1fa20d2481a407985de0c8c278818d0a62) (ReplayFast.packedGroup 6 0x1148d082f1029a05040e3405387263c6ca7f800c808f08cc02a85e10dea00cc3248971240a0e4c0c08019001a022c2bf804680a33c6c19f403f851607ac8068f01208224a47fe403d84660fcc00980b905ea14c4025849500a9004e04e8011028a05240ef82a7002607a409b86ed015a0baa009c09d0079004604e8011002600f60ab815f05e5004e00980c70401004e00881eb074e0002008c09d007e02dc04e8011009e035401f4011807e00f400983230022014c04e80c712a21a6c495831d02e615fc92f824f0a62110c0ed81e105e603344f88153054e09bc1c0836b12ba01442f685212642491c126837a80a301442c885e706ea1c3a028c05124d62444471808700c206cc06c40878c0210ac317911e80a308cc19681b3078100fe01e8011007e01444a881730cce0af43fb871680a300fc00980ca807f004c19186ed0d8e14c4221808700a21dec798891325e608ca01ec011013a00f4057401380220274009803f015f0bac178815909ee0c4201fc013013a00f602782f08027014c009803f0d3600f201fc053013a00fa009c013013a02da009c0d10026021e027809d040205e201ed17f0311004e1278011013a014c009803d06f60acc16180870fba3db2043c2b5079a49343c68230807b021c198800d0fba00f2043cfcb001a02bc1b640138022014c0438013057a199c8bf8186810f0274043804f019203563b282f28193021c06481df040203461d480008193013c05fc09d05e5021e008809d010e11d41404087817e0e3404340bf80221d94127837b041226044bf81df0402064c0878842810f0044029809d017e00340dc80870e72077c1008193057a13d437d8a468023027400880c8817f10d4057836d072e2cfc4dc83430c5219a427a8950802302fc00880530402032c04e87dd007f0ea401f40cb842a02d447c40b78eca11d2029c09d00a611d43b280530cc2000447c83a90429014e02980b7013a02fc10080c981be05e205fc09d018e037c0ed82f280a7014c27a859702e502de3309115013a014c05b80bf09ee0bc412782bd0e6a199c37d81870afe03240c98a4702ee4c341bd81f51085032605b80c78eca02e205fc951062208fc17840b9813a11d405940b780a6027405b84f702b2254411f82ea816f02740bc40b58d3608c44a887a1000102ce17982eb009e0aaa057c79b046102b6924853a813f08ec001409d84be000400b401f803e0cfa04dc1db0dd901ae172943300d502662ac85450841024e10c823a810f1d94376407980f20cd2041c201004e085203fc05b01d101e605b80928047008c08a4019803217f203bc0190f6901ce00c85a680d300641f340678032154a031c0191799016600c8c0280ab006458a404580322f82021c01917b100ce00c8ba88037049c0a58212800b0c3413182f28003001400d86d1000200cc28086910f0a0014414801b16be164c23084d10c2e187441084e70086076c17781910e6a1adc35c89a90ba604bc4b4828714d5010e0008005000e1a5c0028001003625dc01988290d221e145af8501028600ec2c9846109a21874273875f0d6e1ae417989a900cd00ce0008005003625dc3328829001a18f400380e901c603ac01b832300660484077804309fa050c5af957d0d7a0cfc022829b02c9011600c805901f207ac56b83d716b1010e00d8001000a25dc01980ef024220a43c284f316be03cc0ad4033800a000400d8037000e03ac0748665105218f4273803b00662d7c35487ff005e234c2f680430d6e1ae403185d28067001400380e9007600dc07580e300361994410800109ce55f48fd843b008a1b440c886b700aa051c02c81eb0065015600c855309621ed41f88fbc808b55f401b800701c6006c0028001015e1cd4021c6d10321006e000863d09ce006cabe91fb13f21fd452b843b0d3e00dc3c3401b800a0034000863d09ce006c02185010d2248f434d8661099e16d455c823100aa0bcc213803b03b5010e00d800510520034000800701d200dc0218191008a199c26789d70e421aa401d8067285a032c19f406783ee00ca031c0190c9612c43da8e52808b000401b80430322001c075801b000a20842738ab90462558439b403b8a7e00ea021c0051052006c00380e90d860c8c3bd87cb12c646348d38232803700140968005000e0c3431e80051042000400384e70322011455c87370c8e558453484cd04da050408b85b501c2038c0688ac900c603a4021801a80c7473c034401b8412006c4a64043800a000402281910c7a208439b9561022e16d41368a6909ce2ae400686d9040a080c5648043139207dc00181311dfe0d247784045800a000431e806704a1010e00c80010322010c00382e50d3a0014410800d0e72139c36c87fd040616d40fb85a706fe1a3a021c019000a208400684e7015e0bcc4eb8a0715721b640d883c31592080c2d380b4800b000400384e70dda0014191803500b6010c0228191282a01440398063015e0bcc4f1913b10da038c136817f13de253442c82a680e70004021804503221ae43768005064600d402d94150c7a2d7c0a182110b2a056a031c001008601140c886ed006a016c002863d000e139c038869d00c6156428590ab00e61dcc54390a7247a0ee43c0833e80e7139c0008043008a064403886ed000a0c8c01a805b282a18f433f80670f45)))) (q (q (ReplayFast.packedGroup 6 0x8ec06a8323047a002c064810b08fa002412580f90a5202fc308862301d6011407e877b13062ae415f800d08c628d4524403b80021bc201ac0e10216203a00dc0ab0035007605b82ee801f09cc0a2400b800e002c36180d50e8a0c8c0338233138a0112005c09b0016003c0a782f2801f002c00e867701361b92005c00f013a00d43a2809b032201ac03c83bb01aa0c8c00583d7018d002e000800a806b00d401b400f813605740ab82ef001e00de020800c803b00740ab809b05e5007604d9373009655740008035003a026c09380370cfe06441758711019602740a286f1101e075411940378cde050a01ac01d0136053c177401d803a1be40a1401d801e057404d844a801f026c007825f0322055c179400f8136036408b80df01a2017a005c3ef04ca034c119400180160a8c00580070442000400e863d001600dc28187850f2e134491e8501006a0c8c01d8557016a1b1c00780491f223cfc08f81151f7d00ee00e863d001600dc281878503ce0004267898301de14040a0879709a2187491e803500ae02643de803b00a5002e0058007003a00041a2803500b60174037866f04be1b9411a88bb22b604942ab90bd117e41a2037c05d000e007404580e30c7a079c03786bd0d322ac2037c00b003a00d4038805d00021e5c037814b063602641d3802e80e3002c0f38001000e01c202ec00b03ce0004003801d03220174038c0711306097c4eb405d803a0644005803500b601d41be805d103e505419140758016001c00e808b01c618f4000872b04be1af43cb805680bb1ae435b8007003a022c005803500b6038c000826903ce02640298ec3007700bc10c89a88017001c00e808b01c6000413483450c7a00d43a2805d04be002c35e87a10f2201bc03a81910266021409594290d460a9c1d38369027600bc0f5812900763eac7cf89231f390176003800104be001c00e808b000209a402e80e30c7a1af403ac06f00021e8431e81e7003a02bc15c8983030e4b2a02ec007003a022c0718001068a18f40f380350322097c4eb86bd02661e840378983010a1a8c1d38369005e07ac7e4803b2052248c7fc401d800e000412f801d006e13e4071853100ba03543a283230d7a1dec3d08043008a0234119405d80ba001c03f801c80bb0074003800101c6097c27c80370d7a1e5c191806f0f220bac1a281e702c600d426c813900ae051c0a886c7127e01d40b6906f20d641b4374814b0d1601743378939012e121a0b6c6930486221c445816d112205bc8608235029619bc372416f8e1a1b9c04b823480eb42dc83390b9117e1a3403a41478002001c12f801d006e0d141d3800702c600d426c81eb1ff240ac812868d089d04e600e80070002038c12f84f9006e1af43cb83230f421dec0668531006a051c3a283932aee0c7c11991a71226246c480885f0f92520c09c8493154601620b1c0070021057e429833e82b71ce40d2406b876e01aa041c7390105056639c866a811f023c37640718e7201c20aac7390401054639c81928037006c376414d8e7207f20a5c73924cd05269ef833e828f15a43764005800a1bb20a2c2410dd9050e1db82930dd902c639c80b080130024376413f876e073209ac7390bed04ce1db89e282631ce433a412f8c1a0cfa096c32f067d04ae336833e804b009419f4127876e09aa091c7391d3d019e1db8066810b1bb4042833e82431c7c376411d85120cfa08dc7390959046639c850a822f0edca19411392ae0cfa087c7390a0d040e4ba833e81fb445419f40f9a57a1bb2075cedd067d03a6a15833e81cf48d419f40e1a3ee0cfa06dc76d067d03661db873481ab20a437640d18eba1bb2065c7210dd90326101833e817f1c9437640af8da21bb204bc3b7057901de19b833e80af1ce410a4023881e0cfa00ec01d000e00440118a5100ae1a84037c79f0001015e34a91fa804700740038262803b001c0088001003a015c3b28096803b001c008860f14a2232cab680351042064c31e8505266e000400e825f05e20e3401191c710a601bc08a4023800e004401a84d9096201dc7cf88ab1f4d00760038011003a008c02bc21512be0002011c0070eca0bcc12f8000803b00740118821006a07ac0fb80070022064c10c81bf0c96079c000863d261e232c2828a410c3a133c40c85d301de260a011c01d006a07dc011881b102a087c3e04023806a07ac0fb80070022232c520401d806a07dc0b7821d003a14743f8881d0b8655b200ec82102de00d40f581f70c96001c0088193003a1fe401294a9022a015c1598d74803b00d4057801d004502be01a81f7043a05bc3258007002202bc528881d158a170c0e240afa866073a02bc219006a04543078056806b02bc0f18007006a03a40ef8096815f020405780be818f097c00640bf800e022a01cc23b007102e61198541101d02de159833e815f001c07440ad843202a40aa408b817e1402043c47f021214a2029c1f70005011e09086ec807f491c1bd401382260cfa008c01301720c3400880910466012c01f85310bbe49ac489890103ca0e7c03183a70f56520c00691eb0ef6167c021403f84660e7c01f86ed1476024201fc3f3039a225c01ec971006500460258013013a00440a28149017200f401f823303d604cc07e853100aa49d44898869008e014c0e6806321fe4e7c1fe85d113e2) (q (ReplayFast.packedGroup 6 0x8cc01880210d860c8c2ef926b1226240490c807f0c5e24544a3801b0e22017463b83f3002b1e9404540138466008400380310006021c044801108fa004c10c81ad074e0e7c25e800d05460a743be4013846600840018089000e004400a8323004e021c23e80ed097a01ec009803100660a4401d862f103e06ec0624015802608cc010800300621f142ef926b002a246c02988cd007618bc02b83f301161c4403586c300aa00cc119802124d6244c4348089010e11f400380111a5606ec03d8393097a03cc00c4015807a0172009c0150466008400180130106002c150808e802708cc01080030026021a00ac2330042000c04380150027004c116813f103e023200ac0310466001c01080030022005404480870106002c0479399014a01b4464891b07e62334212408f8112001c043801108fa08e2017c31d05fe0032009c02f03d6021c0af851d0025023602e8322800b056c0024001800202ca041c0050002020a045c1590009022600081550009021e00280010299005600080148053000401440858002083200bc001002d01fe00080dc80f30004058800480ef02e40024075826a0012039c131000901c6416800480df000454e406d80021fa2035c10d0009019e26d800480cb048c002405d9476001202dc11b0009016608c800480af39f40024053821e0012028c9a3000901364a78004809307ec0024047a466001201fd1cb000900e6362800480630bf4002402d8e920012011c54d000900862ac8004803b1b1c002401b8ea60012005c057000b012c002823280130004175804d05dd001601c80050012258c8c6925b007500262ef874500360c7c3e687cf0d0a00843b58249000a00ec011854f0c5e001c004800b00c6029c1fe87b3276e1fb411a86a522a1006e00e801a8047001401d854f0e8a49bc0224021803600143a2801d0076153c3178009063e31dc34280050076496c48790e1115e18bc2a785df00c6029c06083fd0f660dcc032880d0fda1fac49e401d8002001400486f10a9e49bc0d0800b8ef6274c00580428037177c3a29351008900163a280050465003e3128086800b000437880050136003c154801b02d2000c2a380aa8037003c154801d0c5e012c002809b01ee1bd400d80bd0afa000c2a38021061e0312010c0010212041423e80a9043202b40b58165009e00fc7f7401b8096007400786f501ee0aa431780050006151c00d847d01560ae419181650f4e008410c890f042e01b200ec005001e0aa401680ab0039003e007880e804308f4002809b0bc2194448790e1011e1c4415d400f800a026c007802101ee008c276816702c208f403d8a31122621a40188055014202541d781af110a00e606a83228063008407b809b000a008c0b3823d02c201ec2ee8a311226237424d8449087214d4906868708e2131448788e50a1e43848a3800f0072012a011c021001e14d4262862f009600140668023047a28c4238890f1222451c47290e111c6143c88f8439088e112401880398dea011402a80330182202489980fe8063026c3178535019a0014007802101ee008c11e8a311222238c4ea911f122621a402a803100a203a403180d5035e0c8c4428493145500c6002804b07b2039406f895d13020b241c9955c804314d40028031008d003e29a862f000a026c01080f7006208f4054816b019a00e432785a50bbe49b419188e7001e238c9734039806214d4317890f12222394471926d223e11bc22180ac804314d4262862f0096001404d80490bba28c4238890f1222244c47290e111c62404287803900a6447c2758439088a00840a9805b00b206fc07480d50646512c022405b8136001402480390a6a28c4487891111c618bc029911f098a13ac010815308e2239428786e90892111c01881d10202026c00280070e1224dc4488851114a02241818efc80b3026c4ea8005018615f45798007248e17b407280df06f607040f7819f001a035419187a90f9e10049a84053800a026c06680218042058201cc5dd00710126002809b047a089a023c23d000500e6518891311ba243c472854700624c5407b871102d216b40c84035815200e2018caf50a6500b62a38002804714d4001401d800a026c154802c801718ec07e4005809600141d3801d01aa0c8c1198009000a07743a280730a3e002c00689d3057e1dec07e863b00b20184579401d873e0012004c7450089001600086f1003a08cc11d8005001628c448788e5001214cc98a80f70e2204740224009803a08ec022880f0216002200ec23301aa0c8c00e80050f5200ec2a380fb1462244c434890f115e1ea402a8063281206dc1fe859b235500760008005001608cc11d80e101ee042c3788a31121e2394299880e800b000400582330476032404d823d006a011c01880e1025a008c07b813d000a033c0038973003a1c44024403180021bc411980d50646011c01a85df0c5e14d40da890f122622bc4808869046608ec0058055008a018c00f87ab036e46a4515924b25360c740184047806a08cc06a83230bbe1ea4023803b0c5e06d402a8063036e474c8d54047900a00d4284823d001608ec064809b01c204b40978023027a001c00e82f30092027439b8047066901260c882f30d32011c0a480770cfd00d611d800b006a0122002c12d003e0ab406d8077000a0482024c80f0466) (ReplayFast.packedGroup 5 0x240448888e3121e23944078021003600ec01380f30b6251c4021888f005a162c01e401f8052001c3f892e30e2210540408001103e01a41918233001e01ac361801d0156007c00381330082031a00fc0e1003e00940838102800314c40008076806f0744014c055005200dc019800503ba039c0274037874e00da028c137000100a602a8029009f02443e2800a80531bfc119839f0052018a025c49500950136182804a8077075c01d403d830600ea01ac807007500ae4b9803a8053018402540278fae00ea00dd2ff0075005e8ca803a801f18bc01d40098846012a001c3fd009500060258001002e207c00b800f0006077400480070036027412f9399004700ec119804300324c4a00dc01b001e02040c882f305d6053c03282a680371f9400bc03b0012005c2228323001e000c0ee823300aa010c31d8050802f0024191803b0bc600743b782330c5e28c403389130b5e536a007c03b004e00260078081002e059c0158008802f000c007820b09aa189430e824b08fa020400d84ed00be028c00b8a2301da117c3ea80288037000c007820b09aa1894125800701ca01bc10d801780b202ec4cd4003800600ca007c003021600ca004c0030bce001c07280df088217641bd800f087d000e00180050101000e00b8035000a02ac10d847d041e001c19180030052006c0498079013d000e00280ab0436001c19180e500161fc423e820f0c8e04440928023013e000c10c80ad001204f493e857f238a092c273881715fe174a011c03b000a001c07287f108fa083c323802300f2176411d813d015a0024125927d0afe2bfc40b805a806b00ec0028017000e03943b7820f013e0ecc1cf83a706460034026800300ea00d4261863b016a563200bc01705e500d601d84c307660e7c1d3859f064601d4026800c802f005c01d8005041e00d4002820f047600f423e80ac807b083c11d803b0ede0ecc1cf8323003a08cc5658062806b05ac001876f006900c6038803a805700ec0118002804f1dbc0014021807601c448788e5004625cc8ca80f708de03d42e9401b843206b4009c165002212f2004c219010900160258001802607ac0f6801303d6024411980210f8a002400981eb03ee06fc003803100ba0fcc00a86c3003a00ac0d68165066a173423e80f1013a022c000800500e619cc0278924802b49ac48a8947122624042ef87c500361f3c38880148013001c008801303d6022410c808708fa06b425e82a30112021c23e801303ee001c00881eb043206b425e86c3006208cc01083b3064649ac48a894700361c4443e89131202044403e8009074e00341eb812b0f96009c3bd8112804f))) (q (ReplayFast.packedGroup 3 0x6c015846f0b6211cc07b801321ce474c12d92290b7e0034117825f04763fe200bc029103e0c8c119800100960fcc00a801d00a200c44898901121e239400780112a02492c3d285af01ae2a5c3888016803300a400381810ef60c8c3d581b706ee166c0174011806e001c0148001003e027c008881f064608cc01889131202237400c8047003a00fc2d793a30ef600d40c088f1008500660148037001e01444078033009a08ac15681810e220e4c01d80190ef623c200fc233005200dc40f83230062244c00f801d2746060402483930045007e00f87f125c61c440e584150f7e000440f83230c92014401480311226) (q (ReplayFast.packedGroup 2 0xa4008881f064601a401889131202018ca4180290062243c457800f000e207c19191a900120062003c0290102000440f83230466012c1f980150d86007402880ab002e1dec3e38007152e1c4400d880e800f001c2de85cd0025006e0148007006e000402583f3002a007405580390d8600c448788e5001e) (ReplayFast.packedGroup 1 0x46600241d48029000a0004003800d00c6000c3d7911a800b00140224009800a002a003c0050742002a002c0050466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35602 : (runProg 6 (evenMask 217) (s35602,get4 s35602 0) p35602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h112 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u126 Z3196 126) 128),(R Z7301 u16 16),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),(R (R Z4369 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,(R Z5131 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2307 45),Z5783,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z152,Z3488,(R Z7479 u118 118),Z152⟩,⟨(R Z988 u87 87),Z4608,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1830 107),Z5248,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,(R Z6272 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z318,Z3721,Z318,Z318⟩,⟨(R (R Z1223 u20 20) u23 23),Z4865,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R Z1992 u118 118),(R (R Z5539 u23 23) u87 87),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2737,(R Z6771 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,⟨(R u92 Z1388 92),Z5009,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5638 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2960,Z6975,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 (R u126 Z3292 126) 128),(R Z7332 u16 16),(R u65 Z28 65)⟩,⟨Z758,(R (R (R Z4402 u23 23) u87 87) u112 112),Z758,Z758⟩,⟨Z1625,(R Z5149 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3546,(R Z7627 u118 118),(R u84 Z179 84)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z4720,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1864,Z5302,Z1864,Z1864⟩,⟨(R Z2574 u118 118),Z6372,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z356,Z3769,Z356,Z356⟩,⟨Z1258,(R Z4914 u78 78),Z1258,Z1258⟩,⟨Z2035,(R (R Z5563 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2816,Z6812,Z2816,Z2816⟩⟩,⟨⟨Z505,(R Z4101 u112 112),Z505,Z505⟩,⟨(R u92 (R u84 Z1448 84) 92),(R Z5048 u112 112),(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨Z2205,Z5664,Z2205,Z2205⟩,⟨(R u126 Z2991 126),(R Z7056 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R Z7372 u16 16),(R u1 Z45 1)⟩,⟨(R (R Z829 u78 78) u112 112),Z4458,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5171 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6084,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3606,(R Z7678 u118 118),(R u65 Z227 65)⟩,⟨Z1096,(R Z4760 u78 78),Z1096,Z1096⟩,⟨Z1889,Z5461,Z1889,Z1889⟩,⟨Z2626,Z6464,Z2626,Z2626⟩⟩,⟨⟨Z383,Z3823,Z383,Z383⟩,⟨Z1305,Z4963,Z1305,Z1305⟩,⟨Z2057,Z5587,Z2057,Z2057⟩,⟨Z2846,(R Z6870 u118 118),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z547 107),(R Z4144 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1505,(R Z5091 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2232 107),Z5714,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),Z7160,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R Z7419 u118 118),(R u1 Z100 1)⟩,⟨(R u84 Z921 84),Z4558,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1775,(R (R Z5224 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2500 49),Z6190,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z277,Z3670,Z277,Z277⟩,⟨Z1122,(R (R (R Z4821 u23 23) u87 87) u112 112),Z1122,Z1122⟩,⟨Z1959,(R (R Z5521 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u84 Z2673 84),Z6713,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,⟨Z1342,Z4984,Z1342,Z1342⟩,⟨Z2079,Z5605,Z2079,Z2079⟩,⟨Z2876,(R Z6925 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u92 Z597 92),(R Z4186 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u30 Z1527 30),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2249 43),Z5760,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u92 Z3093 92),Z7215,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3234 u64 64),(R Z7305 u16 16),(R u1 Z11 1)⟩,⟨(R Z665 u78 78),(R (R Z4376 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1594 u23 23),(R Z5135 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2311 45),Z5804,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3495,Z7571,(R Z162 u20 20)⟩,⟨(R u84 Z1019 84),Z4636,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1840,Z5258,Z1840,Z1840⟩,⟨(R u49 Z2526 49),(R (R Z6280 u16 16) u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z333,Z3735,Z333,Z333⟩,⟨(R u84 Z1238 84),Z4879,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1996,(R (R Z5544 u23 23) u87 87),Z1996,Z1996⟩,⟨(R Z2756 u62 62),(R (R Z6775 u16 16) u118 118),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z471,(R Z4032 u112 112),Z471,Z471⟩,⟨(R u92 Z1392 92),Z5014,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2169,(R Z5643 u112 112),Z2169,Z2169⟩,⟨(R Z2972 u62 62),Z6979,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u126 Z3301 126) 128),(R Z7338 u16 16),(R u65 Z32 65)⟩,⟨Z773,(R (R Z4407 u23 23) u87 87),Z773,Z773⟩,⟨Z1659,(R Z5153 u78 78),Z1659,Z1659⟩,⟨(R u109 Z2328 109),(R Z6016 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z185,Z3555,(R Z7639 u118 118),Z185⟩,⟨(R Z1063 u23 23),Z4740,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1875,(R (R Z5420 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u49 Z2578 49),Z6420,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,Z3793,Z363,Z363⟩,⟨Z1279,(R Z4918 u78 78),Z1279,Z1279⟩,⟨Z2044,(R (R Z5568 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2827,(R Z6825 u118 118),Z2827,Z2827⟩⟩,⟨⟨Z509,Z4112,Z509,Z509⟩,⟨(R u92 (R u84 Z1454 84) 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨(R u43 Z2214 43),Z5668,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),(R Z7062 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R Z7378 u16 16),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1744,(R (R Z5178 u78 78) u112 112),Z1744,Z1744⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3616,Z7803,(R u65 Z237 65)⟩,⟨Z1102,(R Z4765 u78 78),Z1102,Z1102⟩,⟨(R u45 Z1905 45),(R Z5502 u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2650 u20 20),(R Z6480 u118 118),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z387,Z3830,Z387,Z387⟩,⟨(R u30 Z1313 30),(R (R Z4969 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2061,Z5591,Z2061,Z2061⟩,⟨Z2853,Z6889,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z556 107),(R Z4156 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1510,(R (R Z5097 u78 78) u112 112),Z1510,Z1510⟩,⟨(R u107 Z2236 107),(R Z5738 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3073 u64 64),(R Z7176 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,Z7428,(R u65 Z116 65)⟩,⟨Z926,Z4567,Z926,Z926⟩,⟨Z1780,(R (R Z5231 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2508 113),(R Z6236 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3683,Z289,Z289⟩,⟨(R Z1142 u94 94),Z4827,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1966,(R (R Z5525 u23 23) u87 87),Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6727 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,⟨(R u92 Z1349 92),Z4988,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2087,Z5611,Z2087,Z2087⟩,⟨Z2893,(R Z6929 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z607 92),Z4206,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u30 Z1536 30),(R Z5118 u78 78),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2270 107),Z5767,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z7240,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3238 128),(R Z7314 u16 16),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R Z4382 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1611,(R Z5140 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2315 109),Z5840,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3501,Z7576,(R Z167 u20 20)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z4680,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1850,Z5269,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6302,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3759,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1242,(R Z4895 u112 112),Z1242,Z1242⟩,⟨Z2018,(R (R Z5548 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2787,Z6781,Z2787,Z2787⟩⟩,⟨⟨Z480,Z4056,Z480,Z480⟩,⟨(R u92 Z1440 92),Z5020,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2178,Z5653,Z2178,Z2178⟩,⟨(R u126 Z2979 126),Z7022,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R Z3315 u112 112) 128),(R Z7345 u16 16),(R u1 Z37 1)⟩,⟨Z808,(R (R Z4420 u23 23) u87 87),Z808,Z808⟩,⟨(R u128 (R u92 Z1669 92) 128),(R Z5158 u78 78),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u45 Z2333 45),(R Z6040 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z194,Z3575,Z7664,Z194⟩,⟨Z1076,Z4748,Z1076,Z1076⟩,⟨Z1879,(R (R (R Z5426 u23 23) u87 87) u112 112),Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z3800,Z372,Z372⟩,⟨Z1286,Z4925,Z1286,Z1286⟩,⟨Z2049,(R (R Z5574 u23 23) u87 87),Z2049,Z2049⟩,⟨(R Z2836 u87 87),Z6857,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4124 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1458 92),(R Z5066 u78 78),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u43 Z2223 43),(R Z5699 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),(R Z7066 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R (R Z7384 u16 16) u118 118),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4500,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R (R Z5183 u78 78) u112 112),Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),Z6140,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3633,(R Z7812 u118 118),Z261⟩,⟨Z1108,(R (R Z4799 u23 23) u87 87),Z1108,Z1108⟩,⟨(R u109 Z1925 109),(R (R Z5512 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2661 84),(R Z6640 u118 118),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z391,Z3847,Z391,Z391⟩,⟨(R u30 Z1324 30),(R (R (R Z4974 u23 23) u87 87) u112 112),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2065,Z5595,Z2065,Z2065⟩,⟨(R Z2864 u64 64),Z6905,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z565,(R Z4166 u78 78),Z565,Z565⟩,⟨(R Z1516 u94 94),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),(R Z5744 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7183 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z7436,(R u65 Z126 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z4574,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u43 Z1789 43),Z5236,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z6245 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3691,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z4844 u112 112),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1973,(R (R Z5529 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u49 Z2693 49),(R Z6748 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1371,Z4996,Z1371,Z1371⟩,⟨(R Z2096 u112 112),Z5616,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u113 Z2921 113),Z6940,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5122 u78 78) u112 112),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u107 Z2277 107),Z5771,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7272,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3244 128),(R Z7324 u16 16),(R u65 Z24 65)⟩,⟨Z750,(R (R Z4392 u23 23) u87 87),Z750,Z750⟩,⟨(R Z1620 u87 87),(R Z5144 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2320 109),Z5857,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3519,(R Z7614 u118 118),(R u84 Z175 84)⟩,⟨(R u84 Z1028 84),(R Z4698 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1858,Z5273,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6334 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3763,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1247,(R Z4910 u78 78),Z1247,Z1247⟩,⟨Z2028,(R (R (R Z5554 u23 23) u87 87) u112 112),Z2028,Z2028⟩,⟨Z2804,Z6791,Z2804,Z2804⟩⟩,⟨⟨Z489,Z4078,Z489,Z489⟩,⟨(R u92 (R u84 Z1444 84) 92),(R Z5042 u112 112),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨Z2201,(R Z5658 u112 112),Z2201,Z2201⟩,⟨Z2986,(R Z7031 u118 118),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,(R Z7350 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z825 u78 78) u112 112),Z4432,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z6054,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3599,Z7670,(R u1 Z206 1)⟩,⟨(R Z1091 u87 87),(R Z4756 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1885,Z5431,Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z6438,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3814,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1299,Z4936,Z1299,Z1299⟩,⟨Z2053,(R (R (R Z5580 u23 23) u87 87) u112 112),Z2053,Z2053⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1467 30),(R Z5070 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2227 107),Z5710,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),Z7112,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R Z7389 u16 16),Z88⟩,⟨(R Z906 u20 20),Z4514,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,(R Z5191 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2491 49),(R Z6170 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z268,Z3641,(R Z7837 u118 118),Z268⟩,⟨(R u30 Z1112 30),(R (R Z4815 u23 23) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1943,(R (R (R Z5516 u23 23) u87 87) u112 112),Z1943,Z1943⟩,⟨(R u84 Z2669 84),(R Z6676 u118 118),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z395,Z3858,Z395,Z395⟩,⟨(R u92 Z1335 92),Z4979,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2069,Z5600,Z2069,Z2069⟩,⟨Z2872,(R Z6919 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z589 u28 28),(R Z4174 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u30 Z1521 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2245 43),Z5755,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 Z3089 128),Z7191,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R Z7470 u118 118),Z139⟩,⟨(R Z962 u23 23),Z4588,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1818 107),Z5241,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R Z6264 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z302,Z3715,Z302,Z302⟩,⟨Z1216,Z4860,Z1216,Z1216⟩,⟨Z1984,(R (R Z5535 u23 23) u87 87),Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R Z6765 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3970,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1384 u28 28),Z5004,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2101 u112 112),Z5629,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2942,Z6959,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z631 45),Z4240,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1576,(R Z5127 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z5776,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3147 109),(R Z7295 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 (R (R Z3209 u94 94) u118 118) 126),(R Z7302 u16 16),(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R (R Z4370 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1585,(R Z5132 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2308 45),Z5785,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z154,Z3489,(R Z7483 u118 118),Z154⟩,⟨(R u84 Z1016 84),Z4620,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1833,Z5252,Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z6274 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,Z3722,Z328,Z328⟩,⟨(R (R Z1224 u20 20) u23 23),Z4867,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R Z1993 u118 118),(R (R Z5541 u23 23) u87 87),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2746,(R Z6772 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,⟨(R u92 Z1389 92),Z5011,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5639,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2962,Z6976,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u126 Z3294 126) 128),(R Z7335 u16 16),(R u65 Z29 65)⟩,⟨Z764,(R (R (R Z4403 u23 23) u87 87) u112 112),Z764,Z764⟩,⟨(R u30 Z1627 30),(R Z5150 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2325 109),Z6000,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z180,Z3547,(R Z7628 u118 118),Z180⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z4733 u78 78),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1866,(R Z5304 u112 112),Z1866,Z1866⟩,⟨Z2575,Z6402,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3771,Z357,Z357⟩,⟨Z1261,(R Z4915 u78 78),Z1261,Z1261⟩,⟨Z2038,(R (R Z5565 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2818,Z6813,Z2818,Z2818⟩⟩,⟨⟨(R Z506 u78 78),(R Z4103 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1449 92),(R Z5050 u112 112),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨Z2206,Z5665,Z2206,Z2206⟩,⟨Z2996,(R Z7057 u16 16),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R (R Z7373 u16 16) u118 118),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4460,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R Z5172 u78 78),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6086 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3613,Z7679,(R u65 Z231 65)⟩,⟨(R u30 Z1097 30),(R Z4761 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1890,Z5482,Z1890,Z1890⟩,⟨Z2628,Z6470,Z2628,Z2628⟩⟩,⟨⟨Z384,Z3826,Z384,Z384⟩,⟨Z1306,(R (R Z4966 u23 23) u87 87),Z1306,Z1306⟩,⟨Z2058,Z5588,Z2058,Z2058⟩,⟨Z2847,Z6871,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z548 107),(R Z4146 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1506,(R Z5092 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z5716,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3047,(R Z7173 u16 16),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3418,Z7420,(R u1 Z102 1)⟩,⟨(R u84 Z922 84),Z4560,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1776,(R (R Z5225 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u49 Z2505 49),Z6214,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,⟨Z1124,(R (R Z4822 u23 23) u87 87),Z1124,Z1124⟩,⟨Z1962,(R (R Z5522 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u84 Z2674 84),(R Z6715 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨Z2081,Z5608,Z2081,Z2081⟩,⟨(R u128 Z2883 128),(R Z6926 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z602,(R Z4188 u78 78),Z602,Z602⟩,⟨(R u30 Z1530 30),(R Z5115 u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u43 Z2250 43),Z5762,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 Z3095 128),(R Z7223 u118 118),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3235 u64 64),(R Z7308 u16 16),(R u1 Z14 1)⟩,⟨(R u30 Z688 30),(R (R Z4378 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1601,(R Z5137 u78 78),Z1601,Z1601⟩,⟨(R u45 Z2312 45),(R Z5818 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3496,Z7572,(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1020 84) 92),Z4640,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1843,(R Z5263 u112 112),Z1843,Z1843⟩,⟨(R u49 Z2528 49),(R Z6282 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z335,Z3737,Z335,Z335⟩,⟨(R u84 Z1239 84),(R Z4884 u112 112),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2006,(R (R Z5545 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2757,(R Z6776 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z472,Z4036,Z472,Z472⟩,⟨(R u92 Z1393 92),Z5015,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2175,(R Z5646 u112 112),Z2175,Z2175⟩,⟨(R u126 Z2973 126),Z6980,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u126 Z3303 126) 128),(R (R Z7339 u16 16) u118 118),(R u65 Z34 65)⟩,⟨Z774,(R (R Z4408 u23 23) u87 87),Z774,Z774⟩,⟨(R u128 Z1660 128),(R Z5154 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2329,Z6020,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z186 84),Z3557,Z7661,(R u84 Z186 84)⟩,⟨(R Z1064 u23 23),Z4743,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1876,(R (R Z5421 u23 23) u87 87),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z6422,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3794,Z365,Z365⟩,⟨Z1280,(R Z4920 u78 78),Z1280,Z1280⟩,⟨Z2046,(R (R Z5571 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2830,Z6833,Z2830,Z2830⟩⟩,⟨⟨(R Z510 u78 78),Z4120,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1455 92),(R Z5062 u78 78),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u43 Z2216 43),Z5671,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3009 43),(R Z7063 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R (R Z7379 u16 16) u118 118),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4480,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1748,(R Z5179 u78 78),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6112,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R Z7804 u118 118),(R u65 Z239 65)⟩,⟨(R u30 Z1103 30),(R Z4767 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1913,(R (R Z5509 u23 23) u87 87),Z1913,Z1913⟩,⟨(R Z2651 u20 20),Z6484,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z388,Z3831,Z388,Z388⟩,⟨(R u30 Z1314 30),(R (R Z4970 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2062,Z5592,Z2062,Z2062⟩,⟨Z2856,Z6895,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z557 107),(R Z4158 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1513 u94 94),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),Z5740,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7177 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,Z7429,(R u65 Z117 65)⟩,⟨Z927,Z4568,Z927,Z927⟩,⟨Z1781,(R (R Z5232 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R Z6238 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3684,Z292,Z292⟩,⟨(R (R Z1143 u94 94) u118 118),Z4828,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1967,(R (R Z5526 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u49 Z2686 49),(R Z6732 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z405,Z3875,Z405,Z405⟩,⟨Z1353,Z4990,Z1353,Z1353⟩,⟨Z2088,(R Z5612 u112 112),Z2088,Z2088⟩,⟨(R u49 Z2902 49),(R Z6930 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 Z608 92),Z4208,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5119 u78 78),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u107 Z2271 107),Z5768,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3117 45),Z7242,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3239 128),(R Z7315 u16 16),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R Z4383 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1614,(R Z5141 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2316 109),(R Z5843 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z172,Z3505,(R Z7608 u118 118),Z172⟩,⟨(R u84 Z1025 84),Z4684,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1853,Z5270,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6304,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z348,Z3760,Z348,Z348⟩,⟨Z1243,(R Z4904 u78 78),Z1243,Z1243⟩,⟨Z2020,(R (R Z5550 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2789,Z6782,Z2789,Z2789⟩⟩,⟨⟨Z483,(R (R Z4065 u23 23) u87 87),Z483,Z483⟩,⟨(R u92 (R u84 Z1441 84) 92),Z5028,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨Z2195,Z5654,Z2195,Z2195⟩,⟨(R u126 Z2983 126),(R Z7023 u118 118),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R Z7347 u16 16),(R u1 Z38 1)⟩,⟨Z809,Z4421,Z809,Z809⟩,⟨(R u128 (R u92 Z1670 92) 128),(R Z5159 u78 78),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u45 Z2334 45),Z6044,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3578,Z7665,(R u1 Z195 1)⟩,⟨Z1077,(R Z4751 u78 78),Z1077,Z1077⟩,⟨Z1880,(R (R Z5427 u23 23) u87 87),Z1880,Z1880⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3810,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1287,Z4926,Z1287,Z1287⟩,⟨Z2050,(R (R Z5576 u23 23) u87 87),Z2050,Z2050⟩,⟨(R Z2837 u87 87),Z6858,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4133 u23 23) u78 78) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 (R u84 Z1459 84) 92),(R Z5067 u78 78),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨(R u43 Z2224 43),(R Z5701 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3031 107),Z7069,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R Z7385 u16 16),(R u65 Z70 65)⟩,⟨Z883,Z4502,Z883,Z883⟩,⟨Z1756,(R (R Z5184 u78 78) u112 112),Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),Z6148,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3635,(R Z7819 u118 118),Z262⟩,⟨(R u30 Z1109 30),Z4805,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u109 Z1930 109),(R (R Z5513 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,(R Z6660 u118 118),Z2662,Z2662⟩⟩,⟨⟨Z392,Z3848,Z392,Z392⟩,⟨(R u30 Z1325 30),(R (R Z4975 u23 23) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2066,Z5597,Z2066,Z2066⟩,⟨(R Z2865 u64 64),(R Z6913 u118 118),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4168 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1517 u94 94),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),(R Z5746 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3079 128),(R (R Z7184 u16 16) u118 118),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,Z7438,(R u65 Z127 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z4576,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u43 Z1802 43),Z5237,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),(R Z6248 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3707,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1147 u94 94) u118 118),Z4849,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1976,(R (R Z5531 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u49 Z2694 49),Z6758,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3884,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1381 u28 28),(R Z4997 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2097 u112 112),Z5621,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u113 Z2928 113),Z6941,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4224,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1572,(R Z5123 u78 78),Z1572,Z1572⟩,⟨(R u107 Z2278 107),Z5773,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7278,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3246 128),(R Z7326 u16 16),(R u65 Z25 65)⟩,⟨Z751,(R (R Z4396 u23 23) u87 87),Z751,Z751⟩,⟨Z1621,(R Z5145 u78 78),Z1621,Z1621⟩,⟨(R u109 Z2321 109),(R Z5965 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z176,Z3521,Z7618,Z176⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z4700 u112 112),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1859,Z5276,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z6336 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3764,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1251 u87 87),(R Z4911 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2029,(R (R Z5559 u23 23) u87 87),Z2029,Z2029⟩,⟨(R Z2809 u23 23),Z6800,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z495,Z4084,Z495,Z495⟩,⟨(R u92 Z1445 92),Z5044,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2202,Z5660,Z2202,Z2202⟩,⟨Z2988,(R Z7032 u118 118),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R Z7351 u16 16),(R u1 Z42 1)⟩,⟨(R (R Z826 u78 78) u112 112),Z4440,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5166 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6056,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3601,Z7673,(R u65 Z221 65)⟩,⟨Z1093,(R Z4757 u78 78),Z1093,Z1093⟩,⟨Z1886,Z5432,Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3816,Z380,Z380⟩,⟨Z1301,(R (R Z4952 u23 23) u87 87),Z1301,Z1301⟩,⟨Z2054,(R (R Z5581 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2841,(R Z6865 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z532 43),(R Z4138 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u30 Z1468 30),(R Z5072 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2228 107),Z5711,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z7114 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,(R (R Z7392 u16 16) u118 118),(R u1 Z89 1)⟩,⟨(R Z907 u20 20),Z4517,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1771,(R (R Z5208 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2492 49),(R Z6172 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z272,Z3642,(R Z7843 u118 118),Z272⟩,⟨(R u30 Z1113 30),(R (R Z4816 u23 23) u87 87),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1950,(R (R Z5517 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u84 Z2670 84),Z6680,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z396,Z3859,Z396,Z396⟩,⟨(R u92 Z1336 92),Z4980,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2072,Z5602,Z2072,Z2072⟩,⟨Z2873,(R Z6920 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4176 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u30 Z1522 30),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2246 43),(R Z5756 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3090 128),Z7194,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨Z141,Z3464,Z7474,Z141⟩,⟨(R u84 Z970 84),Z4592,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1819 107),Z5244,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z6266 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z304,Z3716,Z304,Z304⟩,⟨Z1217,Z4861,Z1217,Z1217⟩,⟨Z1987,(R (R Z5536 u23 23) u87 87),Z1987,Z1987⟩,⟨(R u113 Z2725 113),(R Z6766 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1385 u28 28),Z5006,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5631,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z6965,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z633 45),Z4252,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1578,(R Z5128 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2300 45),Z5778,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),(R Z7296 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3211,(R (R Z7303 u16 16) u118 118),(R u1 Z8 1)⟩,⟨(R u109 Z663 109),(R (R Z4371 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,(R (R Z5133 u78 78) u112 112),Z1588,Z1588⟩,⟨(R u45 Z2309 45),Z5787,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z156,Z3491,(R Z7508 u118 118),Z156⟩,⟨(R u92 (R u84 Z1017 84) 92),Z4624,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1837,Z5255,Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z6276 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z330,Z3724,Z330,Z330⟩,⟨(R (R Z1226 u20 20) u23 23),Z4876,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R Z1994 u118 118),(R (R Z5542 u23 23) u87 87),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2750,(R Z6773 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z466,Z4012,Z466,Z466⟩,⟨(R u92 Z1390 92),Z5012,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5640,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2968 u62 62),Z6977,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3295 128),(R Z7336 u16 16),(R u65 Z30 65)⟩,⟨Z767,(R (R (R Z4404 u23 23) u87 87) u112 112),Z767,Z767⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5151 u78 78),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3551,Z7635,(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z4737 u23 23) u87 87),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1869,(R (R Z5418 u23 23) u87 87),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6406,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3773,Z359,Z359⟩,⟨Z1275,(R (R Z4916 u78 78) u112 112),Z1275,Z1275⟩,⟨Z2041,(R (R Z5566 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2819,(R Z6814 u118 118),Z2819,Z2819⟩⟩,⟨⟨(R Z507 u78 78),Z4108,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 (R u84 Z1450 84) 92),Z5053,(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u43 Z2212 43),Z5666,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,(R Z7060 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R Z7374 u16 16),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4468,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R (R Z5173 u78 78) u112 112),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6088 u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7682 u118 118),(R u65 Z232 65)⟩,⟨Z1099,(R (R Z4763 u78 78) u112 112),Z1099,Z1099⟩,⟨(R u45 Z1892 45),(R Z5483 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2639,Z6472,Z2639,Z2639⟩⟩,⟨⟨Z385,Z3828,Z385,Z385⟩,⟨Z1307,(R (R Z4967 u23 23) u87 87),Z1307,Z1307⟩,⟨Z2059,Z5589,Z2059,Z2059⟩,⟨Z2850,Z6872,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z551 107),(R Z4150 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,(R Z5094 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2234 107),(R Z5720 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3052,(R Z7174 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,Z7426,(R u1 Z104 1)⟩,⟨(R u84 Z923 84),Z4562,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1778,(R (R Z5229 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R Z6220 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3680,Z285,Z285⟩,⟨Z1127,(R (R Z4823 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1964,(R (R Z5523 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2675,Z6719,Z2675,Z2675⟩⟩,⟨⟨Z402,Z3864,Z402,Z402⟩,⟨(R u92 Z1347 92),(R Z4986 u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2082,Z5609,Z2082,Z2082⟩,⟨(R u128 Z2886 128),(R Z6927 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4200 u23 23) u87 87),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u30 Z1531 30),(R Z5116 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2251 43),(R Z5763 u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u92 Z3096 92) 128),Z7232,(R u128 (R u92 Z3096 92) 128),(R u128 (R u92 Z3096 92) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3236 u64 64),(R Z7312 u16 16),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R (R Z4380 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1604,(R Z5138 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2313 109),Z5819,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3498,Z7573,(R Z165 u20 20)⟩,⟨(R u84 Z1022 84),Z4648,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1847,Z5267,Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R Z6284 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z341,Z3756,Z341,Z341⟩,⟨(R u84 Z1240 84),Z4885,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2008,(R (R (R Z5546 u23 23) u87 87) u112 112),Z2008,Z2008⟩,⟨(R Z2759 u62 62),(R Z6777 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z475,Z4048,Z475,Z475⟩,⟨Z1397,(R Z5016 u112 112),Z1397,Z1397⟩,⟨Z2176,Z5647,Z2176,Z2176⟩,⟨Z2975,Z7016,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u126 Z3305 126) 128),(R Z7340 u16 16),Z35⟩,⟨Z775,(R (R Z4410 u23 23) u87 87),Z775,Z775⟩,⟨(R u128 Z1661 128),(R Z5156 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2330 45),Z6032,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3559,Z7662,(R u84 Z187 84)⟩,⟨(R Z1065 u23 23),(R Z4746 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1877,(R (R Z5424 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3795,Z366,Z366⟩,⟨Z1281,(R (R Z4923 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2047,(R (R (R Z5572 u23 23) u87 87) u112 112),Z2047,Z2047⟩,⟨Z2834,Z6834,Z2834,Z2834⟩⟩,⟨⟨(R Z511 u78 78),(R Z4121 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R Z5063 u78 78),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨(R u43 Z2221 43),(R Z5693 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),(R (R Z7064 u16 16) u118 118),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R Z7380 u16 16),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R Z5180 u78 78),Z1749,Z1749⟩,⟨(R Z2456 u64 64),Z6118,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z247,Z3619,(R Z7808 u118 118),Z247⟩,⟨(R u30 Z1104 30),Z4771,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 Z1918 109),(R (R Z5510 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u20 20),Z6604,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z389,Z3842,Z389,Z389⟩,⟨Z1316,(R (R Z4972 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2063,(R Z5593 u112 112),Z2063,Z2063⟩,⟨Z2859,Z6898,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z558 107),(R Z4160 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1514 u94 94),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),Z5742,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7180 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z7430 u118 118),(R u65 Z118 65)⟩,⟨Z934,(R Z4570 u112 112),Z934,Z934⟩,⟨Z1782,(R (R Z5234 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R Z6240 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3686,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1144 u118 118),Z4835,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1969,(R (R (R Z5527 u23 23) u87 87) u112 112),Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6736,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨(R Z1358 u94 94),Z4991,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2091,Z5613,Z2091,Z2091⟩,⟨(R u49 Z2908 49),Z6933,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u92 Z610 92),Z4213,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R (R u30 Z1543 30) u62 62),(R Z5120 u78 78),(R (R u30 Z1543 30) u62 62),(R (R u30 Z1543 30) u62 62)⟩,⟨(R u107 Z2272 107),(R Z5769 u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3119 45),(R Z7244 u118 118),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3241 128),(R Z7320 u16 16),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z4384 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,(R Z5142 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2317 109),(R Z5854 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3506,Z7612,(R u84 Z173 84)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z4692,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1854,Z5271,Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z6306,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3761,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u84 Z1244 84),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2021,(R (R Z5551 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2795,Z6787,Z2795,Z2795⟩⟩,⟨⟨Z484,(R (R Z4067 u23 23) u87 87),Z484,Z484⟩,⟨(R u92 Z1442 92),(R Z5031 u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2197,Z5655,Z2197,Z2197⟩,⟨(R u126 Z2984 126),Z7024,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R Z7348 u16 16),(R u1 Z39 1)⟩,⟨Z811,Z4423,Z811,Z811⟩,⟨(R u128 Z1671 128),(R (R Z5160 u78 78) u112 112),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 Z2336 45),Z6048,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3579,Z7668,(R u1 Z200 1)⟩,⟨(R Z1089 u87 87),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1882,(R (R Z5428 u23 23) u87 87),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z6434 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3811,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,Z4927,Z1292,Z1292⟩,⟨Z2051,(R (R (R Z5577 u23 23) u87 87) u112 112),Z2051,Z2051⟩,⟨(R Z2838 u87 87),(R Z6859 u118 118),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1462 92),(R (R Z5068 u78 78) u112 112),(R u92 Z1462 92),(R u92 Z1462 92)⟩,⟨(R u43 Z2225 43),Z5708,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3033 107),(R Z7078 u118 118),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R Z7386 u16 16),(R u65 Z71 65)⟩,⟨(R Z904 u20 20),Z4504,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1768,(R (R Z5186 u78 78) u112 112),Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6156 u118 118),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3637,(R Z7833 u118 118),Z263⟩,⟨(R u30 Z1110 30),(R (R Z4813 u23 23) u87 87),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u109 Z1931 109),(R (R Z5514 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2663 84),Z6662,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z393,Z3849,Z393,Z393⟩,⟨(R u30 Z1326 30),(R (R Z4976 u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2067,Z5598,Z2067,Z2067⟩,⟨(R Z2866 u64 64),(R Z6917 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4170 u78 78) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1518,Z1518⟩,⟨Z2242,Z5753,Z2242,Z2242⟩,⟨(R u128 Z3083 128),(R Z7185 u16 16),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,Z7442,(R u65 Z128 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4578,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1807,Z5238,Z1807,Z1807⟩,⟨(R u113 Z2514 113),(R Z6261 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3708,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1201,(R Z4854 u112 112),Z1201,Z1201⟩,⟨Z1980,(R (R Z5532 u23 23) u87 87),Z1980,Z1980⟩,⟨(R u113 Z2718 113),Z6761,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1382 u28 28),Z4999,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2099 u112 112),Z5622,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u113 Z2934 113),(R Z6942 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z627 45),Z4232,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1573,(R Z5124 u78 78),Z1573,Z1573⟩,⟨(R Z2294 u112 112),(R Z5774 u112 112),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7280,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,(R Z7327 u16 16),(R u65 Z26 65)⟩,⟨Z752,(R (R Z4400 u23 23) u87 87),Z752,Z752⟩,⟨(R Z1622 u87 87),(R Z5147 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2322 109),(R Z5966 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3525,(R Z7619 u118 118),(R u84 Z177 84)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z4708 u112 112),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1862,(R Z5298 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1254,(R Z4912 u78 78),Z1254,Z1254⟩,⟨Z2032,(R (R Z5560 u23 23) u87 87),Z2032,Z2032⟩,⟨(R Z2810 u23 23),Z6806,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,⟨(R u92 Z1446 92),Z5046,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2203,Z5662,Z2203,Z2203⟩,⟨(R u126 Z2989 126),(R Z7037 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R Z7370 u16 16),(R u1 Z43 1)⟩,⟨(R (R Z827 u78 78) u112 112),Z4448,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5167 u78 78) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6070,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z225 65),Z3602,(R Z7674 u118 118),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),(R Z4758 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1887,Z5451,Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z6442,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z381,Z3817,Z381,Z381⟩,⟨Z1302,Z4955,Z1302,Z1302⟩,⟨Z2055,(R (R Z5583 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2843,Z6867,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z542 107),(R Z4140 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1471 30),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2229 107),(R Z5712 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z7146,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,Z7411,(R u1 Z91 1)⟩,⟨Z908,Z4554,Z908,Z908⟩,⟨Z1772,(R (R Z5222 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z6174,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z273,Z3654,Z273,Z273⟩,⟨Z1114,(R (R Z4818 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1955,(R (R Z5518 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2671,(R Z6692 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z397,Z3860,Z397,Z397⟩,⟨(R u92 Z1337 92),Z4981,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2076,(R Z5603 u112 112),Z2076,Z2076⟩,⟨(R u128 Z2874 128),(R Z6921 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4178 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u30 Z1524 30),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2247 43),Z5757,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R u92 Z3091 92) 128),Z7196,(R u128 (R u92 Z3091 92) 128),(R u128 (R u92 Z3091 92) 128)⟩⟩⟩,⟨⟨⟨Z146,Z3465,(R Z7475 u118 118),Z146⟩,⟨(R u84 Z971 84),Z4596,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u107 Z1827 107),Z5246,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z6268 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3718,Z309,Z309⟩,⟨Z1221,(R Z4863 u112 112),Z1221,Z1221⟩,⟨(R Z1990 u118 118),(R (R (R Z5537 u23 23) u87 87) u112 112),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u113 Z2726 113),(R Z6767 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3984,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1386,(R Z5007 u112 112),Z1386,Z1386⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5633 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2949,(R Z6967 u118 118),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z634 45),Z4338,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1579,(R Z5129 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2301 45),(R Z5779 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),(R Z7299 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3232 u64 64),(R Z7304 u16 16),(R u1 Z9 1)⟩,⟨(R u109 Z664 109),(R (R Z4372 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,(R Z5134 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2310 45),(R Z5802 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z159,Z3493,Z7570,Z159⟩,⟨(R u84 Z1018 84),Z4628,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1838,Z5257,Z1838,Z1838⟩,⟨(R u49 Z2525 49),(R (R Z6278 u16 16) u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z3733,Z331,Z331⟩,⟨(R Z1227 u20 20),(R Z4878 u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R Z1995 u118 118),(R (R Z5543 u23 23) u87 87),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R Z2755 u62 62),(R Z6774 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z470,Z4016,Z470,Z470⟩,⟨(R u92 Z1391 92),Z5013,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2155,Z5642,Z2155,Z2155⟩,⟨(R Z2971 u62 62),(R Z6978 u118 118),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3297 128),(R Z7337 u16 16),(R u65 Z31 65)⟩,⟨Z772,(R (R Z4405 u23 23) u87 87),Z772,Z772⟩,⟨(R u128 (R u92 Z1658 92) 128),(R (R Z5152 u78 78) u112 112),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u109 Z2327 109),Z6008,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3553,Z7637,(R u84 Z184 84)⟩,⟨(R u84 Z1038 84),Z4739,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1874,(R (R Z5419 u23 23) u87 87),Z1874,Z1874⟩,⟨(R u49 Z2577 49),Z6418,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3774,Z360,Z360⟩,⟨Z1276,(R Z4917 u78 78),Z1276,Z1276⟩,⟨Z2043,(R (R (R Z5567 u23 23) u87 87) u112 112),Z2043,Z2043⟩,⟨Z2821,Z6823,Z2821,Z2821⟩⟩,⟨⟨(R Z508 u78 78),Z4110,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 (R u84 Z1453 84) 92),Z5055,(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u43 Z2213 43),(R Z5667 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3002 43),(R Z7061 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,(R Z7377 u16 16),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1743,(R Z5174 u78 78),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6092,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R Z7683 u118 118),(R u65 Z233 65)⟩,⟨(R u30 Z1100 30),(R Z4764 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u45 Z1899 45),(R Z5500 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2645,(R Z6478 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z386,Z3829,Z386,Z386⟩,⟨(R u30 Z1312 30),(R (R Z4968 u23 23) u87 87),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2060,Z5590,Z2060,Z2060⟩,⟨Z2852,(R Z6885 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z554 107),(R Z4152 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1509,(R Z5096 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2235 107),(R Z5727 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3054,(R Z7175 u16 16),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,Z7427,(R u65 Z115 65)⟩,⟨(R u84 Z924 84),Z4565,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1779,(R (R (R Z5230 u23 23) u87 87) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R Z6234 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,Z3682,Z286,Z286⟩,⟨Z1133,(R (R Z4825 u23 23) u87 87),Z1133,Z1133⟩,⟨Z1965,(R (R Z5524 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2681,Z6725,Z2681,Z2681⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨(R u92 Z1348 92),Z4987,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2085,Z5610,Z2085,Z2085⟩,⟨(R Z2889 u118 118),(R (R Z6928 u16 16) u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u92 Z605 92),Z4204,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u30 Z1533 30),(R Z5117 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u43 Z2252 43),Z5764,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u128 (R u92 Z3097 92) 128),(R Z7234 u118 118),(R u128 (R u92 Z3097 92) 128),(R u128 (R u92 Z3097 92) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,(R Z7313 u16 16),(R u65 Z19 65)⟩,⟨Z724,(R (R Z4381 u23 23) u87 87),Z724,Z724⟩,⟨Z1610,(R Z5139 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2314 109),(R Z5828 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3500,(R Z7574 u118 118),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4676 u112 112),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1849,Z5268,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6298,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z344,Z3758,Z344,Z344⟩,⟨Z1241,(R Z4894 u112 112),Z1241,Z1241⟩,⟨Z2017,(R (R Z5547 u23 23) u87 87),Z2017,Z2017⟩,⟨(R Z2760 u62 62),Z6780,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z478,(R Z4052 u78 78),Z478,Z478⟩,⟨Z1412,Z5018,Z1412,Z1412⟩,⟨Z2177,Z5649,Z2177,Z2177⟩,⟨(R u126 Z2978 126),(R Z7018 u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3308 128),(R Z7341 u16 16),(R u1 Z36 1)⟩,⟨Z776,(R (R Z4412 u23 23) u87 87),Z776,Z776⟩,⟨(R u92 Z1668 92),(R Z5157 u78 78),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 Z2331 45),(R Z6038 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3572,(R Z7663 u118 118),Z189⟩,⟨Z1067,Z4747,Z1067,Z1067⟩,⟨Z1878,(R (R Z5425 u23 23) u87 87),Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z369,Z3799,Z369,Z369⟩,⟨Z1284,Z4924,Z1284,Z1284⟩,⟨Z2048,(R (R Z5573 u23 23) u87 87),Z2048,Z2048⟩,⟨(R Z2835 u87 87),Z6837,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z512,(R Z4122 u78 78),Z512,Z512⟩,⟨(R u92 (R u84 Z1457 84) 92),(R Z5065 u78 78),(R u92 (R u84 Z1457 84) 92),(R u92 (R u84 Z1457 84) 92)⟩,⟨(R u43 Z2222 43),(R Z5698 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R Z7065 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R Z7383 u16 16),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R Z5182 u78 78),Z1754,Z1754⟩,⟨(R Z2457 u16 16),Z6124,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z256,Z3620,Z7809,Z256⟩,⟨(R u30 Z1106 30),Z4774,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u109 Z1924 109),(R (R Z5511 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,Z6620,Z2660,Z2660⟩⟩,⟨⟨Z390,Z3843,Z390,Z390⟩,⟨Z1317,(R (R Z4973 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2064,Z5594,Z2064,Z2064⟩,⟨(R Z2861 u64 64),(R Z6901 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z559,(R Z4162 u78 78),Z559,Z559⟩,⟨(R Z1515 u94 94),(R (R (R Z5104 u23 23) u78 78) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),(R Z5743 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7182 u16 16),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,Z7431,(R u65 Z125 65)⟩,⟨Z936,(R Z4572 u112 112),Z936,Z936⟩,⟨Z1784,Z5235,Z1784,Z1784⟩,⟨(R u113 Z2511 113),(R Z6242 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3688,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1145 u94 94) u118 118),Z4838,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1970,(R (R Z5528 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z6742,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,Z4992,Z1360,Z1360⟩,⟨Z2094,Z5614,Z2094,Z2094⟩,⟨(R u49 Z2911 49),Z6934,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z613,Z4216,Z613,Z613⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z5121 u78 78),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u107 Z2276 107),Z5770,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3121 45),Z7246,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3242 128),(R Z7321 u16 16),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R (R Z4388 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z5143 u78 78) u112 112),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2319 109),(R Z5856 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z174,Z3517,Z7613,Z174⟩,⟨(R u84 Z1027 84),(R Z4696 u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1856,(R Z5272 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6330,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3762,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u84 Z1246 84),(R Z4909 u78 78),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2026,(R (R Z5553 u23 23) u87 87),Z2026,Z2026⟩,⟨Z2801,(R Z6789 u118 118),Z2801,Z2801⟩⟩,⟨⟨Z485,(R (R Z4068 u23 23) u87 87),Z485,Z485⟩,⟨(R u92 Z1443 92),Z5032,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2199,Z5657,Z2199,Z2199⟩,⟨(R u126 Z2985 126),(R Z7027 u118 118),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R (R Z7349 u16 16) u118 118),(R u1 Z40 1)⟩,⟨(R Z824 u78 78),Z4426,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1678,(R Z5161 u78 78),Z1678,Z1678⟩,⟨(R u45 Z2338 45),Z6050,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3598,(R Z7669 u118 118),(R u1 Z201 1)⟩,⟨(R Z1090 u87 87),(R Z4755 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1884,(R (R Z5430 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R Z6436 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3813,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,Z4934,Z1293,Z1293⟩,⟨Z2052,(R (R (R Z5578 u23 23) u87 87) u112 112),Z2052,Z2052⟩,⟨(R Z2839 u87 87),Z6860,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,(R Z5069 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z5709,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3035 107),(R Z7103 u118 118),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z87,Z3375,(R (R Z7388 u16 16) u118 118),Z87⟩,⟨(R Z905 u20 20),Z4512,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1769,(R Z5189 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2490 49),Z6160,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3639,Z7834,Z267⟩,⟨Z1111,(R (R Z4814 u23 23) u87 87),Z1111,Z1111⟩,⟨Z1939,(R (R Z5515 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u84 Z2664 84),Z6664,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z394,Z3854,Z394,Z394⟩,⟨Z1327,(R (R Z4978 u23 23) u87 87),Z1327,Z1327⟩,⟨Z2068,Z5599,Z2068,Z2068⟩,⟨(R u128 Z2871 128),(R Z6918 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4172 u78 78) u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1520 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2243 43),Z5754,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u92 Z3085 92) 128),(R Z7186 u16 16),(R u128 (R u92 Z3085 92) 128),(R u128 (R u92 Z3085 92) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R Z7464 u118 118),(R u65 Z130 65)⟩,⟨(R Z960 u20 20),Z4586,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1815 107),Z5239,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R Z6262 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨Z1215,Z4859,Z1215,Z1215⟩,⟨Z1982,(R (R Z5533 u23 23) u87 87),Z1982,Z1982⟩,⟨(R u113 Z2719 113),(R Z6764 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1383 u28 28),Z5001,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2100 u112 112),Z5624,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u113 Z2937 113),(R Z6955 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4236 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1575,(R Z5126 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2298 45),Z5775,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7294 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u126 Z3291 126) 128),(R (R Z7328 u16 16) u118 118),(R u65 Z27 65)⟩,⟨Z753,(R (R (R Z4401 u23 23) u87 87) u112 112),Z753,Z753⟩,⟨(R Z1623 u87 87),(R Z5148 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2323 109),(R Z5968 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z178,Z3545,(R Z7623 u118 118),Z178⟩,⟨(R u84 Z1031 84),Z4712,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,Z5300,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6356,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨Z1255,(R Z4913 u78 78),Z1255,Z1255⟩,⟨Z2034,(R (R (R Z5561 u23 23) u87 87) u112 112),Z2034,Z2034⟩,⟨Z2815,Z6811,Z2815,Z2815⟩⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,⟨(R u92 (R u84 Z1447 84) 92),(R Z5047 u112 112),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨Z2204,Z5663,Z2204,Z2204⟩,⟨(R u126 Z2990 126),(R Z7053 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z7371 u16 16),(R u1 Z44 1)⟩,⟨(R Z828 u112 112),Z4456,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5168 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6072,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3603,Z7675,(R u65 Z226 65)⟩,⟨Z1095,(R Z4759 u78 78),Z1095,Z1095⟩,⟨Z1888,(R Z5459 u112 112),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6452,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z3818,Z382,Z382⟩,⟨Z1304,(R Z4961 u112 112),Z1304,Z1304⟩,⟨Z2056,(R (R Z5585 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2844,Z6869,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z545 107),(R Z4142 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1503,(R Z5089 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2230 107),Z5713,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),Z7158,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,Z7417,(R u1 Z92 1)⟩,⟨(R u84 Z920 84),Z4556,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1774,(R (R Z5223 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2499 49),Z6182,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z276,Z3656,Z276,Z276⟩,⟨(R u30 Z1115 30),(R (R Z4820 u23 23) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1956,(R (R Z5520 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u84 Z2672 84),(R Z6696 u118 118),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z399,Z3861,Z399,Z399⟩,⟨Z1341,Z4983,Z1341,Z1341⟩,⟨Z2078,Z5604,Z2078,Z2078⟩,⟨(R u128 Z2875 128),(R Z6924 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4180 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u30 Z1525 30),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2248 43),Z5758,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3092,Z7200,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z150,Z3467,Z7476,Z150⟩,⟨(R u84 Z972 84),Z4600,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1828 107),Z5247,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),(R Z6270 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z315,Z3719,Z315,Z315⟩,⟨(R (R Z1222 u20 20) u23 23),Z4864,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1991,(R (R Z5538 u23 23) u87 87),Z1991,Z1991⟩,⟨(R Z2731 u118 118),(R Z6768 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z455,(R (R Z3996 u23 23) u87 87),Z455,Z455⟩,⟨(R u92 Z1387 92),Z5008,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5635,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2950,Z6971,Z2950,Z2950⟩⟩,⟨⟨(R u109 Z657 109),Z4355,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R Z5130 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2306 45),(R Z5782 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u126 Z3185 126) 128),(R Z7300 u16 16),(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35602 ok35602)
