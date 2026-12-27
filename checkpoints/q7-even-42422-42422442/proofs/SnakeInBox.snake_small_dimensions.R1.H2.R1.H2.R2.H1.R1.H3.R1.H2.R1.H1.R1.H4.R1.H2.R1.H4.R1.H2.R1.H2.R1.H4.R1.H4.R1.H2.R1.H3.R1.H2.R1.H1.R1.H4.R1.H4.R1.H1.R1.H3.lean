import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s18993 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83567179005976) (lf 155653) (lf 155653)) (node (lf 855784546461073558) (lf 1008919572671742016) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8929278100447367282850) (lf 882809985133166648) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467)) (node (node (lf 24740957921293) (lf 1116994970222805020) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362592317) (lf 14966587452) (lf 4362592317) (lf 4362592317)) (lf 1958123) (lf 1144021517937393688)) (node (node (lf 972865490711134356) (lf 100059182366760) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 53331750412361) (lf 720657313635139596) (lf 53331750412361) (lf 53331750412361)) (lf 8523833403) (lf 107214866481210)) (node (node (lf 57727112241161) (lf 1008922871206674476) (lf 57727112241161) (lf 57727112241161)) (node (lf 16711950553) (lf 90170691354660) (lf 16711950553) (lf 16711950553)) (lf 3162407) (lf 86866519113744))) (node (node (node (lf 7158066364012550996100) (lf 8264961083723387158552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1531963) (lf 9371900862525073948744) (lf 1531963) (lf 1531963)) (lf 16443547813) (lf 3195253)) (node (node (lf 9961593089371192508422) (lf 1144027563506122780) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1630279) (lf 129757338239036) (lf 1630279) (lf 1630279)) (lf 1941713) (lf 136352529055772)) (node (node (lf 10478020865789331144716) (lf 116553870213160) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1728707) (lf 7010501415318493364236) (lf 1728707) (lf 1728707)) (lf 2089087) (lf 136352529055808)) (node (node (lf 59926403964965) (lf 1144014369366474806) (lf 59926403964965) (lf 59926403964965)) (node (lf 2056413) (lf 114359947362364) (lf 2056413) (lf 2056413)) (lf 3359031) (lf 116553870049296))) (node (node (node (lf 2617319431) (lf 8265096191712208519192) (lf 2617319431) (lf 2617319431)) (node (lf 9224227823600260169882) (lf 9371954909019137376334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13282196222757367775272) (lf 107212987154448)) (node (node (lf 3422773267) (lf 6863008537417445982238) (lf 3422773267) (lf 3422773267)) (node (lf 8560262138234951729288) (lf 882793497022201864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16712114389) (lf 1144021518340046878)) (node (node (lf 10805821592) (lf 100059853537324) (lf 10805821592) (lf 10805821592)) (node (lf 680007) (lf 76969840934924) (lf 680007) (lf 680007)) (lf 3252619) (lf 1008919579315667022)) (node (node (lf 1958031) (lf 9371954895824997842998) (lf 1958031) (lf 1958031)) (node (lf 1843421) (lf 1062939679261130788) (lf 1843421) (lf 1843421)) (lf 3375433) (lf 113254932676624))) (node (node (node (lf 83572078723204) (lf 100059182366748) (lf 83572078723204) (lf 83572078723204)) (node (lf 69823216705591) (lf 76971384471564) (lf 69823216705591) (lf 69823216705591)) (lf 16846250155) (lf 136352529055760)) (node (node (lf 3691192343) (lf 9371783745845017919518) (lf 3691192343) (lf 3691192343)) (node (lf 100344827939109294114897932) (lf 936823494652952584) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114783927) (lf 139648916504620)) (node (node (lf 10773348921001831055364) (lf 116553870213164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1777753) (lf 7674728317161321299980) (lf 1777753) (lf 1777753)) (lf 3473689) (lf 819738698689216528)) (node (node (lf 8929061901273685835922) (lf 9150539925943575281722) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1013431976714698912) (lf 1071947978161750054) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359063) (lf 1144027563506122768)))) (node (node (node (node (lf 1106053) (lf 819738698689380376) (lf 1106053) (lf 1106053)) (node (lf 1107989974220062870) (lf 1117009263874179136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852630117) (lf 1062953972912341052) (lf 7852630117) (lf 7852630117)) (lf 3228009)) (node (node (lf 81000833945388945089052676) (lf 113254932676636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1597507) (lf 122606552842276) (lf 1597507) (lf 1597507)) (lf 2089199) (lf 13086588956)) (node (node (lf 1269787) (lf 5100634152) (lf 1269787) (lf 1269787)) (node (lf 44535388905489) (lf 765699906978791436) (lf 44535388905489) (lf 44535388905489)) (lf 2056427) (lf 954870335869190202)) (node (node (lf 57728185999369) (lf 1144037459110920236) (lf 57728185999369) (lf 57728185999369)) (node (lf 16711884953) (lf 1062939682751217700) (lf 16711884953) (lf 16711884953)) (lf 3326247) (lf 1116979577059786768))) (node (node (node (lf 4630618117) (lf 9371783742546483036184) (lf 4630618117) (lf 4630618117)) (node (lf 33539064487979) (lf 954876376337989708) (lf 33539064487979) (lf 33539064487979)) (lf 7449927751) (lf 3449251)) (node (node (lf 927828394254614662) (lf 1144050653250650140) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 57729259987013) (lf 720652915320127496) (lf 57729259987013) (lf 57729259987013)) (lf 16577880243) (lf 107212987432990)) (node (node (lf 10478164998020038557708) (lf 1008916274136809512) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 64327135043605) (lf 8781388846397831544844) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443678942) (lf 954873085252239432)) (node (node (lf 33538124849165) (lf 927841584031563830) (lf 33538124849165) (lf 33538124849165)) (node (lf 2056395) (lf 747687702123823140) (lf 2056395) (lf 2056395)) (lf 3178813) (lf 100059853537296))) (node (node (node (lf 11208417415) (lf 9371954879332323426328) (lf 11208417415) (lf 11208417415)) (node (lf 35738221912093) (lf 9372062998708729348180) (lf 35738221912093) (lf 35738221912093)) (lf 16712016101) (lf 107214866432016)) (node (node (lf 46731190509587) (lf 7600878300367170224158) (lf 46731190509587) (lf 46731190509587)) (node (lf 5302231115) (lf 7674593206973476683784) (lf 5302231115) (lf 5302231115)) (lf 2023543) (lf 10939269160)) (node (node (lf 15033704600) (lf 1116992771199516716) (lf 15033704600) (lf 15033704600)) (node (lf 1827033) (lf 1062926485121597452) (lf 1827033) (lf 1827033)) (lf 3547567) (lf 1008922877850550356)) (node (node (lf 16040583311) (lf 927843783054721082) (lf 16040583311) (lf 16040583311)) (node (lf 1040479) (lf 1062939679261163556) (lf 1040479) (lf 1040479)) (lf 3539273) (lf 139646432968720))) (node (node (node (lf 109961364447364) (lf 5100634140) (lf 109961364447364) (lf 109961364447364)) (node (lf 12819325111) (lf 1062926485121818636) (lf 12819325111) (lf 12819325111)) (lf 1639370194860933164) (lf 107212584484888)) (node (node (lf 10268893319) (lf 9371846796239801221150) (lf 10268893319) (lf 10268893319)) (node (lf 100949364644900102929465358) (lf 7231979435594699227144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121131113) (lf 107214598045750)) (node (node (lf 10847144912192706764834) (lf 109956263641132) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5973385241) (lf 8781713105571002810380) (lf 5973385241) (lf 5973385241)) (lf 3391773) (lf 2684583952)) (node (node (lf 16376021156) (lf 9372062984415078187066) (lf 16376021156) (lf 16376021156)) (node (lf 876647) (lf 1062942977796014122) (lf 876647) (lf 876647)) (lf 3359067) (lf 1117015860944044048)))) (node (node (node (node (lf 1138823) (lf 83567984345112) (lf 1138823) (lf 1138823)) (node (lf 66524816023607) (lf 1144050653250650176) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 1044949469739221052) (lf 7852564517) (lf 7852564517)) (lf 3162479)) (node (node (lf 1155210) (lf 927851479636181020) (lf 1155210) (lf 1155210)) (node (lf 1663171) (lf 122606687027238) (lf 1663171) (lf 1663171)) (lf 16040960233) (lf 13086752796)) (node (node (lf 10671579283) (lf 136347495268392) (lf 10671579283) (lf 10671579283)) (node (lf 14027448521) (lf 882793497290637324) (lf 14027448521) (lf 14027448521)) (lf 17114816699) (lf 1144016570873266234)) (node (node (lf 10994736881380184383522) (lf 8264979114614571089974) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 761883) (lf 93469226237994) (lf 761883) (lf 761883)) (lf 3244331) (lf 123151745089552))) (node (node (node (lf 10000343173) (lf 1143997876692058136) (lf 10000343173) (lf 10000343173)) (node (lf 94905178124558541550600218) (lf 1117009263874179148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577798375) (lf 3416479)) (node (node (lf 44531361882121) (lf 837756396002181150) (lf 44531361882121) (lf 44531361882121)) (node (lf 99135164195684672269221896) (lf 7674476113383164837896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1675405039932047444) (lf 954870333990141982)) (node (node (lf 10551960982613777399822) (lf 139646433067048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 134704470204565) (lf 6567806579146423091212) (lf 134704470204565) (lf 134704470204565)) (lf 9408965512754617893054) (lf 113262784528460)) (node (node (lf 1400999) (lf 1144014369366573110) (lf 1400999) (lf 1400999)) (node (lf 1810525) (lf 765702100633337892) (lf 1810525) (lf 1810525)) (lf 3350935) (lf 1008906378532012048))) (node (node (node (lf 13745036271623) (lf 1144001175226662940) (lf 13745036271623) (lf 13745036271623)) (node (lf 1564735) (lf 74773166489608) (lf 1564735) (lf 1564735)) (lf 7315742763) (lf 113262784528400)) (node (node (lf 14295408787) (lf 9371765731446508404766) (lf 14295408787) (lf 14295408787)) (node (lf 59928820162629) (lf 7674647250169005228040) (lf 59928820162629) (lf 59928820162629)) (lf 8523800631) (lf 123158389325864)) (node (node (lf 417827) (lf 102259682132012) (lf 417827) (lf 417827)) (node (lf 1728711) (lf 882782497342455820) (lf 1728711) (lf 1728711)) (lf 3375377) (lf 1144030866671910996)) (node (node (lf 11289920815357227327522) (lf 1144016568389730362) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2089183) (lf 8781713118765142343716) (lf 2089183) (lf 2089183)) (lf 3359055) (lf 1144024264971190288))) (node (node (node (lf 2885804043) (lf 139646432804892) (lf 2885804043) (lf 2885804043)) (node (lf 17114325179) (lf 122605076447246) (lf 17114325179) (lf 17114325179)) (lf 1957999) (lf 107212584779800)) (node (node (lf 1253401) (lf 9150512888952648220702) (lf 1253401) (lf 1253401)) (node (lf 8191291231262545068174) (lf 8560226073697495678984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643491687329514818043960) (lf 954863187500105782)) (node (node (lf 12282290311) (lf 1144024264971190316) (lf 12282290311) (lf 12282290311)) (node (lf 8120901705) (lf 747675607495917582) (lf 8120901705) (lf 8120901705)) (lf 3359007) (lf 109955994845200)) (node (node (lf 1499191) (lf 1008916274136809536) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 1062942977796046890) (lf 1892581) (lf 1892581)) (lf 3318163) (lf 83565836730392)))) (node (node (node (node (lf 1335435) (lf 1143997876691894296) (lf 1335435) (lf 1335435)) (node (lf 35737953443865) (lf 9150512912042392404040) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443613413) (lf 1071984262045827132) (lf 16443613413) (lf 16443613413)) (lf 3309935)) (node (node (lf 17043571204103) (lf 123151745384476) (lf 17043571204103) (lf 17043571204103)) (node (lf 97926681079912863791333380) (lf 1071979318270083114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958121) (lf 113262784528412)) (node (node (lf 12550627467) (lf 1116992771199516712) (lf 12550627467) (lf 12550627467)) (node (lf 696403) (lf 6272631652368769122316) (lf 696403) (lf 696403)) (lf 16779215068) (lf 113262784528448)) (node (node (lf 12550758539) (lf 927841584031465526) (lf 12550758539) (lf 12550758539)) (node (lf 614427) (lf 104464342564920) (lf 614427) (lf 614427)) (lf 3195187) (lf 4295327760))) (node (node (node (lf 11074183301) (lf 1116976278525280280) (lf 11074183301) (lf 11074183301)) (node (lf 1126004372998078634) (lf 1144050653250650188) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 57731139051561) (lf 136352529055779)) (node (node (lf 1225023080250851336) (lf 927828389891768350) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 128106595131529) (lf 7674485120582419595272) (lf 128106595131529) (lf 128106595131529)) (lf 16712114405) (lf 1116982328389730334)) (node (node (lf 8191210140627843104910) (lf 1117015860944044072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9002984002601856041108) (lf 7674611223571009454092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8120967233) (lf 136350381572172)) (node (node (lf 1564839) (lf 8265096208204882935862) (lf 1564839) (lf 1564839)) (node (lf 6241820749) (lf 801730897652367396) (lf 6241820749) (lf 6241820749)) (lf 3473729) (lf 1116994970222805008))) (node (node (node (lf 40134926016521) (lf 4295295004) (lf 40134926016521) (lf 40134926016521)) (node (lf 35738356211743) (lf 1004380791624548364) (lf 35738356211743) (lf 35738356211743)) (lf 16040960235) (lf 123158389325840)) (node (node (lf 954846693886673028) (lf 7600896314765679738910) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100344827939109294114947140) (lf 1044909887320424456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16712130743) (lf 13086752812)) (node (node (lf 1466531) (lf 1144016568389681196) (lf 1466531) (lf 1466531)) (node (lf 2023623) (lf 1071933684510588940) (lf 2023623) (lf 2023623)) (lf 3522833) (lf 1144037463741677664)) (node (node (lf 12282388627) (lf 1144016568389828666) (lf 12282388627) (lf 12282388627)) (node (lf 123709890896033) (lf 882796790993616934) (lf 123709890896033) (lf 123709890896033)) (lf 3539279) (lf 136347495530512))) (node (node (node (lf 11476787339) (lf 1144014369366392860) (lf 11476787339) (lf 11476787339)) (node (lf 140200551833759) (lf 122606553661476) (lf 140200551833759) (lf 140200551833759)) (lf 1648378493627318350) (lf 954870333587488792)) (node (node (lf 10330573028832560988168) (lf 9371900839435329765406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1712209) (lf 6051171644292049518604) (lf 1712209) (lf 1712209)) (lf 136905708339416) (lf 1116999922186387510)) (node (node (lf 22542605918217) (lf 136347495530540) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564368585) (lf 1062927584633257998) (lf 14564368585) (lf 14564368585)) (lf 3490079) (lf 139646432673808)) (node (node (lf 34638307680295) (lf 116553870311488) (lf 34638307680295) (lf 34638307680295)) (node (lf 1925351) (lf 107756703416376) (lf 1925351) (lf 1925351)) (lf 3473761) (lf 8264852997332330070040))))) (node (node (node (node (node (lf 90119) (lf 1008889885857480728) (lf 90119) (lf 90119)) (node (lf 1107989974220161190) (lf 1117005965339246656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852597349) (lf 936853181466918968) (lf 7852597349) (lf 7852597349)) (lf 3342691)) (node (node (lf 42333143965709) (lf 1144016568389681180) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362592313) (lf 129757338665068) (lf 4362592313) (lf 4362592313)) (lf 17114718439) (lf 107212987154460)) (node (node (lf 972861642219094152) (lf 102258474057768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535523123217) (lf 7231790286609372577804) (lf 44535523123217) (lf 44535523123217)) (lf 8255332411) (lf 900827140340645946)) (node (node (lf 31338833158153) (lf 1117009263874179116) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101272217) (lf 90170691387428) (lf 15101272217) (lf 15101272217)) (lf 3211559) (lf 927828389891653648))) (node (node (node (lf 1089541) (lf 9150404799263056248856) (lf 1089541) (lf 1089541)) (node (lf 34638710399027) (lf 9150593976835685220424) (lf 34638710399027) (lf 34638710399027)) (lf 15369543845) (lf 3228021)) (node (node (lf 10671480971) (lf 1117009263874179100) (lf 10671480971) (lf 10671480971)) (node (lf 5302198343) (lf 130856849883196) (lf 5302198343) (lf 5302198343)) (lf 1908945) (lf 139651063988252)) (node (node (lf 10478164980977407000588) (lf 123151745286184) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1990867) (lf 7674584201973245181964) (lf 1990867) (lf 1990867)) (lf 8523833455) (lf 139651063988288)) (node (node (lf 33538124898317) (lf 7600959378354602573878) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810587) (lf 127554087092284) (lf 1810587) (lf 1810587)) (lf 3424567) (lf 123151745122320))) (node (node (node (lf 2617368583) (lf 9150539907251877609496) (lf 2617368583) (lf 2617368583)) (node (lf 35738222026797) (lf 9372062995410194464846) (lf 35738222026797) (lf 35738222026797)) (lf 13282196222757233557544) (lf 10939072528)) (node (node (lf 10403094675) (lf 819741997895434270) (lf 10403094675) (lf 10403094675)) (node (lf 8560262142083443769480) (lf 738665109706276872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443547861) (lf 10939105320)) (node (node (lf 123156108132504) (lf 100060658843692) (lf 123156108132504) (lf 123156108132504)) (node (lf 581655) (lf 855760899175546892) (lf 581655) (lf 581655)) (lf 3293443) (lf 1117005965339246659)) (node (node (lf 11476983951) (lf 9372062982216054931510) (lf 11476983951) (lf 11476983951)) (node (lf 1810645) (lf 855774093315112996) (lf 1810645) (lf 1810645)) (lf 3408201) (lf 116553870213136))) (node (node (node (lf 900803497552822404) (lf 102258474057756) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 69823216705567) (lf 122604942229516) (lf 69823216705567) (lf 69823216705567)) (lf 15772246187) (lf 139646432731152)) (node (node (lf 3691241495) (lf 954849988058808350) (lf 3691241495) (lf 3691241495)) (node (lf 61028331806735) (lf 1044909887320457224) (lf 61028331806735) (lf 61028331806735)) (lf 16577781943) (lf 139651063988268)) (node (node (lf 10773348923200854310916) (lf 123151745286188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510288981) (lf 8560226075896518934540) (lf 6510288981) (lf 6510288981)) (lf 3490073) (lf 83567178874896)) (node (node (lf 12013838485) (lf 9371900854828492554298) (lf 12013838485) (lf 12013838485)) (node (lf 1013431976446263456) (lf 801734196187250730) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424599) (lf 1008922871206674448)))) (node (node (node (node (lf 1138821) (lf 837753097467297816) (lf 1138821) (lf 1138821)) (node (lf 9076653868811560468630) (lf 1144030862041055296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 936856480001851452) (lf 7315693637) (lf 7315693637)) (lf 3342697)) (node (node (lf 9463480452) (lf 123151745286172) (lf 9463480452) (lf 9463480452)) (node (lf 565315) (lf 1004407181514620964) (lf 565315) (lf 565315)) (lf 1958095) (lf 100066497314844)) (node (node (lf 2080612379) (lf 113254932512808) (lf 2080612379) (lf 2080612379)) (node (lf 53331750395921) (lf 87970325921804) (lf 53331750395921) (lf 53331750395921)) (lf 2056379) (lf 1008908582051905594)) (node (node (lf 10920940896786378424328) (lf 1144050653250650156) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 761939) (lf 91270202982438) (lf 761939) (lf 761939)) (lf 3424553) (lf 1144001175226662928))) (node (node (node (lf 2483200005) (lf 900803493190172696) (lf 2483200005) (lf 2483200005)) (node (lf 67624059232307) (lf 1117005965339246668) (lf 67624059232307) (lf 67624059232307)) (lf 7449927719) (lf 3506553)) (node (node (lf 9346855575561) (lf 86864371712030) (lf 9346855575561) (lf 9346855575561)) (node (lf 57729796874309) (lf 630578718380752904) (lf 57729796874309) (lf 57729796874309)) (lf 9224480056519836713138) (lf 900827138461597726)) (node (node (lf 1302559) (lf 1144024264971190312) (lf 1302559) (lf 1302559)) (node (lf 102762974726248130400632900) (lf 747674507715854348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443547838) (lf 1008916280780783688)) (node (node (lf 59927477723173) (lf 954863182198439990) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663131) (lf 8560036937906308562980) (lf 1663131) (lf 1663131)) (lf 3244349) (lf 900819985864507408))) (node (node (node (lf 13356032135) (lf 9372062965723380514840) (lf 13356032135) (lf 13356032135)) (node (lf 11658630518499585654812) (lf 9372063005305799114848) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 16712016073) (lf 13086752784)) (node (node (lf 46731190542357) (lf 7822239229252087496734) (lf 46731190542357) (lf 46731190542357)) (node (lf 5167996939) (lf 765686707202113544) (lf 5167996939) (lf 5167996939)) (lf 8523817079) (lf 13086752808)) (node (node (lf 303139) (lf 1144014369366392876) (lf 303139) (lf 303139)) (node (lf 1777863) (lf 1071933684510556172) (lf 1777863) (lf 1777863)) (lf 3244301) (lf 1117009266760155220)) (node (node (lf 1071961176328683662) (lf 954865381221597242) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 778271) (lf 1071946878650122276) (lf 778271) (lf 778271)) (lf 3375437) (lf 109956263641104))) (node (node (node (lf 1138699) (lf 113254932512796) (lf 1138699) (lf 1138699)) (node (lf 105015911309471) (lf 1062972117002059788) (lf 105015911309471) (lf 105015911309471)) (lf 13429720636300764741676) (lf 878288798956634136)) (node (node (lf 12282175639) (lf 954849988058906654) (lf 12282175639) (lf 12282175639)) (node (lf 100949364644900102929432590) (lf 7674701293364533772296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121131065) (lf 900827140072210486)) (node (node (lf 10847144904496058220550) (lf 927851479636181036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510288969) (lf 936836692953399310) (lf 6510288969) (lf 6510288969)) (lf 3440925) (lf 2953019408)) (node (node (lf 16376021140) (lf 109956263641152) (lf 16376021140) (lf 16376021140)) (node (lf 942183) (lf 855777391849996330) (lf 942183) (lf 942183)) (lf 3391835) (lf 1144037459110920208)))) (node (node (node (node (lf 1204359) (lf 954846689523761176) (lf 1204359) (lf 1204359)) (node (lf 31339772715033) (lf 954873077803089992) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906709733) (lf 1062963868517138492) (lf 15906709733) (lf 15906709733)) (lf 3211631)) (node (node (lf 1155204) (lf 1117002666804314140) (lf 1155204) (lf 1155204)) (node (lf 1613893) (lf 1004407181648838694) (lf 1613893) (lf 1613893)) (lf 16040960209) (lf 109962102112284)) (node (node (lf 10671579275) (lf 139646432804904) (lf 10671579275) (lf 10671579275)) (node (lf 15101206735) (lf 936836692819181580) (lf 15101206735) (lf 15101206735)) (lf 16846332141) (lf 1144021520219095098)) (node (node (lf 10994736873683535806474) (lf 9150422830154240180278) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 680011) (lf 93469226270762) (lf 680011) (lf 680011)) (lf 3260715) (lf 139646432772112))) (node (node (node (lf 11074084997) (lf 9371846792941266337816) (lf 11074084997) (lf 11074084997)) (node (lf 94905178124557991190806554) (lf 1144030862041055308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15638257831) (lf 3359103)) (node (node (lf 1224988445433233416) (lf 86865713922078) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 99135754527527676485877768) (lf 8559919828922833928200) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16712114419) (lf 1008895937332641822)) (node (node (lf 10551960982613777367054) (lf 1008919572671741992) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9003002018649834406084) (lf 765688906225369100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523817057) (lf 116559171977292)) (node (node (lf 1564843) (lf 7822347328837284118582) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 7674611236765148987428) (lf 6510321749) (lf 6510321749)) (lf 3375425) (lf 1116992771199516688))) (node (node (node (lf 13745036271621) (lf 2953117724) (lf 13745036271621) (lf 13745036271621)) (node (lf 35738356244535) (lf 1004407179635572744) (lf 35738356244535) (lf 35738356244535)) (lf 7449960523) (lf 116559171977232)) (node (node (lf 10268876933) (lf 837756396404949022) (lf 10268876933) (lf 10268876933)) (node (lf 44535388872717) (lf 74770817679368) (lf 44535388872717) (lf 44535388872717)) (lf 16712130803) (lf 4295327779)) (node (node (lf 1351843) (lf 927843783054671916) (lf 1351843) (lf 1351843)) (node (lf 2023635) (lf 936825693676208140) (lf 2023635) (lf 2023635)) (lf 3408145) (lf 1117015863829921888)) (node (node (lf 11289920813158002606098) (lf 9150485882748046737466) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826975) (lf 765703200144965670) (lf 1826975) (lf 1826975)) (lf 3408207) (lf 113254932774928))) (node (node (node (lf 9597722763) (lf 837769590141796380) (lf 9597722763) (lf 9597722763)) (node (lf 140200551866527) (lf 1004407180038225934) (lf 140200551866527) (lf 140200551866527)) (lf 69826438324303) (lf 900827138058944536)) (node (node (lf 10330428896601853558792) (lf 9371873817837565493278) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781650092566125297806) (lf 8707800026287440527368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1121531563521933528) (lf 954870335600754742)) (node (node (lf 15503646887) (lf 113254932774956) (lf 15503646887) (lf 15503646887)) (node (lf 5973286937) (lf 78069352562702) (lf 5973286937) (lf 5973286937)) (lf 3408159) (lf 5100503056)) (node (node (lf 34638441930803) (lf 1117002666804314176) (lf 34638441930803) (lf 34638441930803)) (node (lf 1925349) (lf 1071950177185005610) (lf 1925349) (lf 1925349)) (lf 3375457) (lf 900803493189877784)))) (node (node (node (node (lf 1597579) (lf 819738699360550936) (lf 1597579) (lf 1597579)) (node (lf 66524816023593) (lf 9371873840927309676616) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676933) (lf 1071986461069115452) (lf 15906676933) (lf 15906676933)) (lf 3342703)) (node (node (lf 43432789811215) (lf 136347495530524) (lf 43432789811215) (lf 43432789811215)) (node (lf 1026937276696404162) (lf 122608297689144) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1958097) (lf 116559171977244)) (node (node (lf 837756402512576650) (lf 109955995140136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 942163) (lf 6567779557548658819084) (lf 942163) (lf 942163)) (lf 16779149532) (lf 116559171977280)) (node (node (lf 1053944578863022218) (lf 954863182198341686) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608356753915930) (lf 127554087092280) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227955) (lf 109955994976272))) (node (node (node (lf 13221666949) (lf 1143997876692156440) (lf 13221666949) (lf 13221666949)) (node (lf 1126004372998078618) (lf 9150539936938691559502) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 66527500509225) (lf 107212584452112)) (node (node (lf 1225023080250834952) (lf 1008893184392396830) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8560262142083443769540) (lf 7674512142180183867400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16712114389) (lf 1116979577060089886)) (node (node (lf 8191210140627843072142) (lf 1144037459110920232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9003002017000365523092) (lf 8707628891700623392780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 211114286383168) (lf 136352529055820)) (node (node (lf 1368207) (lf 9150539923744552026166) (lf 1368207) (lf 1368207)) (node (lf 6241820701) (lf 90163980468260) (lf 6241820701) (lf 6241820701)) (lf 3506497) (lf 1144016568389681168))) (node (node (node (lf 40134926082057) (lf 109955994943516) (lf 40134926082057) (lf 40134926082057)) (node (lf 69823350956087) (lf 87970326142988) (lf 69823350956087) (lf 69823350956087)) (lf 16846266603) (lf 136347495194640)) (node (node (lf 1237015) (lf 7822257243650597011486) (lf 1237015) (lf 1237015)) (node (lf 100344237589254090412032012) (lf 1062924286098341896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114783987) (lf 123156241842220)) (node (node (lf 1351717) (lf 109955995140140) (lf 1351717) (lf 1351717)) (node (lf 1630359) (lf 7231979437793722482700) (lf 1630359) (lf 1630359)) (lf 3375385) (lf 1144050657881211000)) (node (node (lf 16308953267) (lf 9150512904345811009594) (lf 16308953267) (lf 16308953267)) (node (lf 123709622460577) (lf 936839987327369254) (lf 123709622460577) (lf 123709622460577)) (lf 3391829) (lf 139646433067024))) (node (node (node (lf 11476885643) (lf 102258876825628) (lf 11476885643) (lf 11476885643)) (node (lf 17114325151) (lf 122606687879206) (lf 17114325151) (lf 17114325151)) (lf 1648386740300103758) (lf 1008895936929988632)) (node (node (lf 10330573028832560971784) (lf 9150593953745941037086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 44535523156041) (lf 6272532573176966791180) (lf 44535523156041) (lf 44535523156041)) (lf 136905574121688) (lf 1144014371850010678)) (node (node (lf 57727112241189) (lf 139646433067052) (lf 57727112241189) (lf 57727112241189)) (node (lf 16711885013) (lf 1071934784022216718) (lf 16711885013) (lf 16711885013)) (lf 3522847) (lf 86864371630096)) (node (node (lf 93696104730989123407855638) (lf 123151745384512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 114354578489400) (lf 1892547) (lf 1892547)) (lf 3490145) (lf 9150296712871999160344))))) (node (node (node (node (node (lf 155655) (lf 1116976278524985368) (lf 155655) (lf 155655)) (node (lf 1107989974220161174) (lf 1144027563506122816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047258181) (lf 936856480001851448) (lf 7047258181) (lf 7047258181)) (lf 3178857)) (node (node (lf 42334217707533) (lf 109955995140124) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362575929) (lf 1004393987374891044) (lf 4362575929) (lf 4362575929)) (lf 1958119) (lf 10939072540)) (node (node (lf 972865490711134344) (lf 4295327784) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 53331750412305) (lf 7674512144379207122956) (lf 53331750412305) (lf 53331750412305)) (lf 2089211) (lf 107214866579514)) (node (node (lf 57728185999397) (lf 1144030862041055276) (lf 57728185999397) (lf 57728185999397)) (node (lf 16711885001) (lf 936838893184614436) (lf 16711885001) (lf 16711885001)) (lf 3227943) (lf 954849988058529808))) (node (node (node (lf 1409392645) (lf 837753097870065688) (lf 1409392645) (lf 1409392645)) (node (lf 34638710399019) (lf 9371954905720602493000) (lf 34638710399019) (lf 34638710399019)) (lf 7449944167) (lf 3252619)) (node (node (lf 10671480967) (lf 1117015860944044060) (lf 10671480967) (lf 10671480967)) (node (lf 13893181639) (lf 1044957721847988286) (lf 13893181639) (lf 13893181639)) (lf 130857723298000) (lf 837759151492251678)) (node (node (lf 10478164998020038606868) (lf 136347495432232) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728659) (lf 8560027917512914272268) (lf 1728659) (lf 1728659)) (lf 8523735103) (lf 109964249628744)) (node (node (lf 59927477723179) (lf 7822320307239519846454) (lf 59927477723179) (lf 59927477723179)) (node (lf 2056415) (lf 129753110380604) (lf 2056415) (lf 2056415)) (lf 3359035) (lf 136347495268368))) (node (node (node (lf 9597689991) (lf 9371900836136794882072) (lf 9597689991) (lf 9597689991)) (node (lf 35738222026781) (lf 9150593983432754987092) (lf 35738222026781) (lf 35738222026781)) (lf 16712016103) (lf 13086588944)) (node (node (lf 7748434236364146507923) (lf 7379517371482252951582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560262142083443753096) (lf 7674584199774221926408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2007269) (lf 13086588968)) (node (node (lf 15033704606) (lf 927841584031383596) (lf 15033704606) (lf 15033704606)) (node (lf 103367511432038938879508502) (lf 936825693676175372) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326211) (lf 1117005970372755534)) (node (node (lf 12819193999) (lf 900822184887844922) (lf 12819193999) (lf 12819193999)) (node (lf 794719) (lf 936838887815741476) (lf 794719) (lf 794719)) (lf 3424585) (lf 123151745286160))) (node (node (node (lf 109960357789828) (lf 4295327772) (lf 109960357789828) (lf 109960357789828)) (node (lf 69823216672799) (lf 1004407179904008204) (lf 69823216672799) (lf 69823216672799)) (lf 9224444023324234301610) (lf 139646432993296)) (node (node (lf 10268893331) (lf 1116979577060065310) (lf 10268893331) (lf 10268893331)) (node (lf 100949364644900102929465414) (lf 1062924286098374664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372063017957968363702) (lf 878304194132918326)) (node (node (lf 125355399856260) (lf 136347495432236) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973385289) (lf 8781587004781436207116) (lf 5973385289) (lf 5973385289)) (lf 3522841) (lf 1116976278524854288)) (node (node (lf 16443138213) (lf 9150593969139103825978) (lf 16443138213) (lf 16443138213)) (node (lf 843877) (lf 93462515351594) (lf 843877) (lf 843877)) (lf 3473751) (lf 1117009263874179088)))) (node (node (node (node (lf 1335429) (lf 83567179038744) (lf 1335429) (lf 1335429)) (node (lf 35737953558569) (lf 1117015860944044096) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 1044942872669356092) (lf 7315693605) (lf 7315693605)) (lf 3178861)) (node (node (lf 9463480452) (lf 136347495432220) (lf 9463480452) (lf 9463480452)) (node (lf 1614019) (lf 1044957720103157796) (lf 1614019) (lf 1614019)) (lf 17114718443) (lf 107214597963804)) (node (node (lf 3959660571) (lf 116553870049320) (lf 3959660571) (lf 3959660571)) (node (lf 53331750363153) (lf 87970325954572) (lf 53331750363153) (lf 53331750363153)) (lf 17114816755) (lf 1008913531397734458)) (node (node (lf 1400875) (lf 837769590544482358) (lf 1400875) (lf 1400875)) (node (lf 761931) (lf 91270203015206) (lf 761931) (lf 761931)) (lf 3162411) (lf 2953117712))) (node (node (node (lf 4630814725) (lf 954846689523925016) (lf 4630814725) (lf 4630814725)) (node (lf 34638576115755) (lf 1144027563506122828) (lf 34638576115755) (lf 34638576115755)) (lf 6912794663) (lf 3187075)) (node (node (lf 44531361898509) (lf 819741997224230942) (lf 44531361898509) (lf 44531361898509)) (node (lf 44535120437257) (lf 630578718649188360) (lf 44535120437257) (lf 44535120437257)) (lf 2007157) (lf 107212987531294)) (node (node (lf 10551960965571011592206) (lf 116553870311464) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102762089264516544363790356) (lf 747674507984289804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1148555359906676926) (lf 1117002671837872200)) (node (node (lf 59926403915789) (lf 1008906378532192310) (lf 59926403915789) (lf 59926403915789)) (node (lf 2056347) (lf 6567806592340562624548) (lf 2056347) (lf 2056347)) (lf 3211583) (lf 100060658843664))) (node (node (node (lf 7305658333200028598407) (lf 86864371630108) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1423172670715281452) (lf 630578720192692232) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 1117020816129425608) (lf 109964249595920)) (node (node (lf 46731190509573) (lf 8264961087021922041886) (lf 46731190509573) (lf 46731190509573)) (node (lf 1053955576127045770) (lf 765686707470549000) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8121147447) (lf 109964249595944)) (node (node (lf 319523) (lf 102258876825644) (lf 319523) (lf 319523)) (node (lf 2023641) (lf 1098955282677432332) (lf 2023641) (lf 2023641)) (lf 3293455) (lf 1117009268907638868)) (node (node (lf 1466419) (lf 1008908577555349562) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 8707718976887310499876) (lf 1843423) (lf 1843423)) (lf 3391821) (lf 954873077803057168))) (node (node (node (lf 1006739467) (lf 123151745122332) (lf 1006739467) (lf 1006739467)) (node (lf 140200551866551) (lf 122606285078542) (lf 140200551866551) (lf 140200551866551)) (lf 1941739) (lf 878301993096364056)) (node (node (lf 10671546515) (lf 1116979577060163614) (lf 10671546515) (lf 10671546515)) (node (lf 131405666967695) (lf 7674728314962298044424) (lf 131405666967695) (lf 131405666967695)) (lf 66528306077753) (lf 107214598144054)) (node (node (lf 88859811120682653817520134) (lf 1008916274136809516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8120967257) (lf 738668408241160206) (lf 8120967257) (lf 8120967257)) (lf 3473693) (lf 102258473926672)) (node (node (lf 134152365310100) (lf 927851479636181056) (lf 134152365310100) (lf 134152365310100)) (node (lf 942187) (lf 936842186350624810) (lf 942187) (lf 942187)) (lf 3440987) (lf 1144050653250650128)))) (node (node (node (node (lf 1597575) (lf 1008889885857513496) (lf 1597575) (lf 1597575)) (node (lf 66524279136297) (lf 1008916274136842312) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241477) (lf 1071971067906097212) (lf 15638241477) (lf 15638241477)) (lf 3244399)) (node (node (lf 1171471) (lf 1144024264971190300) (lf 1171471) (lf 1171471)) (node (lf 46734412161093) (lf 1044957720237375526) (lf 46734412161093) (lf 46734412161093)) (lf 1958125) (lf 109964249595932)) (node (node (lf 12550660251) (lf 100059853537320) (lf 12550660251) (lf 12550660251)) (node (lf 15101206729) (lf 1062937482385784844) (lf 15101206729) (lf 15101206729)) (lf 137455329968348) (lf 109964249595968)) (node (node (lf 90068884532266470469812234) (lf 9371783759039157452854) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 679963) (lf 1062942981286101034) (lf 679963) (lf 679963)) (lf 3309867) (lf 100059182366736))) (node (node (node (lf 13221568645) (lf 954846689524023320) (lf 13221568645) (lf 13221568645)) (node (lf 138001260109995) (lf 1117015860944044108) (lf 138001260109995) (lf 138001260109995)) (lf 9076870068535266164902) (lf 3383707)) (node (node (lf 10035389073414974177288) (lf 900806791724892190) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99135754527527676485861384) (lf 8781280757807751200776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16712114419) (lf 1008913529518686238)) (node (node (lf 86441664369572064459407374) (lf 1008922871206674472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8117540287063797563540) (lf 765688906493804556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523817025) (lf 116561319460940)) (node (node (lf 1400975) (lf 9150512902146787754038) (lf 1400975) (lf 1400975)) (node (lf 6510321741) (lf 8707628904894762926116) (lf 6510321741) (lf 6510321741)) (lf 3408193) (lf 1144014369366392848))) (node (node (node (lf 22541666230281) (lf 100059182333980) (lf 22541666230281) (lf 22541666230281)) (node (lf 35738356244511) (lf 950373879711924232) (lf 35738356244511) (lf 35738356244511)) (lf 7449960491) (lf 116561319460880)) (node (node (lf 14295441557) (lf 7379535385880762466334) (lf 14295441557) (lf 14295441557)) (node (lf 59928820162573) (lf 855758700152291336) (lf 59928820162573) (lf 59928820162573)) (lf 17114800375) (lf 10939269164)) (node (node (lf 1368227) (lf 1008908577555300396) (lf 1368227) (lf 1368227)) (node (lf 2023647) (lf 1044912086343712780) (lf 2023647) (lf 2023647)) (lf 3440913) (lf 1117015865977405536)) (node (node (lf 11289920815357025861650) (lf 9371846811632964010042) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843297) (lf 8560054953404329705510) (lf 1843297) (lf 1843297)) (lf 3440975) (lf 116553870311440))) (node (node (node (lf 11476770955) (lf 100059853537308) (lf 11476770955) (lf 11476770955)) (node (lf 12819292319) (lf 1062972117136277518) (lf 12819292319) (lf 12819292319)) (lf 69826438291535) (lf 107212584878104)) (node (node (lf 10330573011789929414664) (lf 8265096195010743402526) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8781650092566125265038) (lf 8781587002582412951560) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905708437736) (lf 1008906383028650038)) (node (node (lf 1035927981061849222) (lf 116553870311468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8120901657) (lf 936826793187835918) (lf 8120901657) (lf 8120901657)) (lf 3440927) (lf 116553869918224)) (node (node (lf 31339772796967) (lf 1144024264971190336) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 8707718980185845383210) (lf 1876163) (lf 1876163)) (lf 3408225) (lf 1116976278524887064)))) (node (node (node (node (lf 1335443) (lf 819738700165857304) (lf 1335443) (lf 1335443)) (node (lf 66524816023577) (lf 8265096218100487585864) (lf 66524816023577) (lf 66524816023577)) (lf 15906676901) (lf 3482023)) (node (node (lf 43432789794823) (lf 139646433067036) (lf 43432789794823) (lf 43432789794823)) (node (lf 1026930679425286276) (lf 127558314950712) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906709713) (lf 116561319460892)) (node (node (lf 33537051025429) (lf 5100797992) (lf 33537051025429) (lf 33537051025429)) (node (lf 679955) (lf 738667308461096972) (lf 679955) (lf 679955)) (lf 137455329968348) (lf 116561319460928)) (node (node (lf 33538124898341) (lf 1008906378532094006) (lf 33538124898341) (lf 33538124898341)) (node (lf 1810643) (lf 129753110380600) (lf 1810643) (lf 1810643)) (lf 3277107) (lf 5100634128))) (node (node (node (lf 13221798021) (lf 9150512885654113337368) (lf 13221798021) (lf 13221798021)) (node (lf 1126004372998013082) (lf 9371900865823608832078) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 13282196222757368004648) (lf 10938974224)) (node (node (lf 1543675923) (lf 1116979577059901470) (lf 1543675923) (lf 1543675923)) (node (lf 7969930299079227113608) (lf 87970057486344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2040053) (lf 1116999920575774750)) (node (node (lf 8191210140077751713934) (lf 1144050653250650152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 729159) (lf 8781415867995595816972) (lf 729159) (lf 729159)) (lf 3187075) (lf 139651063988300)) (node (node (lf 1958055) (lf 9371900852629469298742) (lf 1958055) (lf 1958055)) (node (lf 6241755165) (lf 855774093315080228) (lf 6241755165) (lf 6241755165)) (lf 3547567) (lf 109955995140112))) (node (node (node (lf 110511187370119) (lf 123151745089564) (lf 110511187370119) (lf 110511187370119)) (node (lf 69823350956063) (lf 122606285062156) (lf 69823350956063) (lf 69823350956063)) (lf 15906726091) (lf 136350381572112)) (node (node (lf 1677910035) (lf 8264979101420431556638) (lf 1677910035) (lf 1677910035)) (node (lf 100344827885064449117683724) (lf 1071931485487300616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577880247) (lf 123158389325868)) (node (node (lf 10773096719422698307588) (lf 5100797996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 2023575) (lf 7674701295563557027852) (lf 2023575) (lf 2023575)) (lf 3408153) (lf 83564762955792)) (node (node (lf 12550824083) (lf 9371873833230728282170) (lf 12550824083) (lf 12550824083)) (node (lf 1013431976714764496) (lf 1044926379994873894) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424597) (lf 954876376337989648))) (node (node (node (lf 13624500363) (lf 900822184887795740) (lf 13624500363) (lf 13624500363)) (node (lf 1144019321196298398) (lf 122606956314666) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1648386740300070990) (lf 1008913529116033048)) (node (node (lf 88520954912905) (lf 9371954882630858309662) (lf 88520954912905) (lf 88520954912905)) (node (lf 53331750412365) (lf 639588116927201292) (lf 53331750412365) (lf 53331750412365)) (lf 2056315) (lf 1144021519950659638)) (node (node (lf 31338833174537) (lf 1117005965339246636) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564368537) (lf 747687708834709540) (lf 14564368537) (lf 14564368537)) (lf 3178789) (lf 837756396002066448)) (node (node (lf 93696104703966975552176150) (lf 136347495530560) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990851) (lf 127550328635448) (lf 1990851) (lf 1990851)) (lf 3514795) (lf 83565836828696))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1143997876691861528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107986125593821334) (lf 1008922871206674496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047258149) (lf 936853181466918972) (lf 7047258149) (lf 7047258149)) (lf 3211625)) (node (node (lf 42334217805837) (lf 5100797980) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441187619047702584) (lf 122606552809508) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 17114718415) (lf 10939105308)) (node (node (lf 972865490711117960) (lf 109955994976296) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 53331750395977) (lf 738678309214519308) (lf 53331750395977) (lf 53331750395977)) (lf 2056435) (lf 927848738104918074)) (node (node (lf 57727112224777) (lf 1117015860944044076) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270233) (lf 1044925284241702948) (lf 14564270233) (lf 14564270233)) (lf 3260711) (lf 1008893184392282128))) (node (node (node (lf 2483134469) (lf 9150422813661565763608) (lf 2483134469) (lf 2483134469)) (node (lf 67624193466427) (lf 9372062992111659581512) (lf 67624193466427) (lf 67624193466427)) (lf 7047274535) (lf 3424633)) (node (node (lf 13892837519) (lf 1144037459110920220) (lf 13892837519) (lf 13892837519)) (node (lf 15503843527) (lf 1062972120357503038) (lf 15503843527) (lf 15503843527)) (lf 7852679219) (lf 878304192522305566)) (node (node (lf 10478164998020038606860) (lf 139646432968744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1744981) (lf 8707601870102859120652) (lf 1744981) (lf 1744981)) (lf 115457101795695841518534718) (lf 927851487487967304)) (node (node (lf 59926403964941) (lf 9371846809433940754486) (lf 59926403964941) (lf 59926403964941)) (node (lf 1826971) (lf 6272640672762163413028) (lf 1826971) (lf 1826971)) (lf 3522875) (lf 139646432804880))) (node (node (node (lf 11208302727) (lf 9150593950447406153752) (lf 11208302727) (lf 11208302727)) (node (lf 33539064438813) (lf 9371954912317672259668) (lf 33539064438813) (lf 33539064438813)) (lf 136904835915977) (lf 107214597963792)) (node (node (lf 1220629) (lf 819741998700740638) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 747672308961034248) (lf 1663051) (lf 1663051)) (lf 2007253) (lf 107214597963816)) (node (node (lf 123156108132504) (lf 1008906378532012076) (lf 123156108132504) (lf 123156108132504)) (node (lf 1777875) (lf 1044912086343680012) (lf 1777875) (lf 1777875)) (lf 3350935) (lf 1144027568137027662)) (node (node (lf 16040419471) (lf 102259682181178) (lf 16040419471) (lf 16040419471)) (node (lf 778319) (lf 1044925280483246116) (lf 778319) (lf 778319)) (lf 3457353) (lf 136347495432208))) (node (node (node (lf 109961364447366) (lf 109955994976284) (lf 109961364447366) (lf 109961364447366)) (node (lf 11732696719620923932726) (lf 882782498349154316) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 1941613) (lf 139651063988240)) (node (node (lf 10671562903) (lf 1144001175226941470) (lf 10671562903) (lf 10671562903)) (node (lf 100948774286038799349235726) (lf 1071931485487333384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2039929) (lf 100066497396790)) (node (node (lf 10846928731713944436742) (lf 139646432968748) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8120901717) (lf 8707908114877520871436) (lf 8120901717) (lf 8120901717)) (lf 3375389) (lf 1143997876691730448)) (node (node (lf 16443023509) (lf 9371954898024021098554) (lf 16443023509) (lf 16443023509)) (node (lf 876645) (lf 1044928579018096682) (lf 876645) (lf 876645)) (lf 3539287) (lf 1144030862041055248)))) (node (node (node (node (lf 1597573) (lf 900803493190008856) (lf 1597573) (lf 1597573)) (node (lf 35737953558553) (lf 1144037459110920256) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 1062957271447273532) (lf 7852564549) (lf 7852564549)) (lf 3260781)) (node (node (lf 9463480452) (lf 139646432968732) (lf 9463480452) (lf 9463480452)) (node (lf 1630403) (lf 1062972118612672548) (lf 1630403) (lf 1630403)) (lf 17114718415) (lf 107214866432028)) (node (node (lf 3959676955) (lf 123151745122344) (lf 3959676955) (lf 3959676955)) (node (lf 123709085573321) (lf 855771899526365196) (lf 123709085573321) (lf 123709085573321)) (lf 17114816747) (lf 1116999922454822970)) (node (node (lf 10994520700901422022666) (lf 7600896327959819272246) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1007709) (lf 1044926383753330726) (lf 1007709) (lf 1007709)) (lf 3195179) (lf 4295294992))) (node (node (node (lf 9463472261) (lf 1116976278525181976) (lf 9463472261) (lf 9463472261)) (node (lf 94905178124558541550665754) (lf 1008922871206674508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040927463) (lf 3219847)) (node (node (lf 44531361898505) (lf 86865713889310) (lf 44531361898505) (lf 44531361898505)) (node (lf 99135754527527676485877828) (lf 7231754255613330292744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1675405039932162148) (lf 927848736225869854)) (node (node (lf 10551960982613777399830) (lf 123151745384488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102762974726248130400632852) (lf 7674593209172499939340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1148553160883421374) (lf 1144024269602144328)) (node (node (lf 59927477723149) (lf 1116992771199696950) (lf 59927477723149) (lf 59927477723149)) (node (lf 9224371956932425629850) (lf 765702100364902436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244351) (lf 927841584031383568))) (node (node (node (lf 1122313) (lf 1116979577059786780) (lf 1122313) (lf 1122313)) (node (lf 1423172670715281436) (lf 74772361183240) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 7449976939) (lf 13086851088)) (node (node (lf 10268876947) (lf 9150404802561591132190) (lf 10268876947) (lf 10268876947)) (node (lf 42336231399437) (lf 7674611221371986198536) (lf 42336231399437) (lf 42336231399437)) (lf 8523800679) (lf 123156241842216)) (node (node (lf 352291) (lf 900822184887795756) (lf 352291) (lf 352291)) (node (lf 1777815) (lf 855760899175579660) (lf 1777815) (lf 1777815)) (lf 3326223) (lf 1144030864524427348)) (node (node (lf 11289668611578869858322) (lf 1116994970222854202) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827023) (lf 8707908128071660404772) (lf 1827023) (lf 1827023)) (lf 3457357) (lf 1117002666804314128))) (node (node (node (lf 2885787659) (lf 136347495268380) (lf 2885787659) (lf 2885787659)) (node (lf 12819325087) (lf 1004392886386851854) (lf 12819325087) (lf 12819325087)) (lf 1941733) (lf 878304192119652376)) (node (node (lf 12282224791) (lf 1144001175227039774) (lf 12282224791) (lf 12282224791)) (node (lf 8781650092566125297862) (lf 8560172030501967134728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121032761) (lf 927848737836482614)) (node (node (lf 10847144912192639614982) (lf 1117002666804314156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510288921) (lf 8707601871202370748430) (lf 6510288921) (lf 6510288921)) (lf 3522845) (lf 4295196688)) (node (node (lf 16375906452) (lf 954873077803057216) (lf 16375906452) (lf 16375906452)) (node (lf 106994141370981130044981282) (lf 1044928579018129450) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539291) (lf 83565568294936)))) (node (node (node (node (lf 1204363) (lf 1116976278525018136) (lf 1204363) (lf 1204363)) (node (lf 66524279136281) (lf 1144024264971223112) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 1062977062656868412) (lf 15638241445) (lf 15638241445)) (lf 3285391)) (node (node (lf 43431850270731) (lf 116553870311452) (lf 43431850270731) (lf 43431850270731)) (node (lf 55531042086981) (lf 1004407181917274154) (lf 55531042086981) (lf 55531042086981)) (lf 16040927441) (lf 13086851100)) (node (node (lf 12550627475) (lf 1008906378532012072) (lf 12550627475) (lf 12550627475)) (node (lf 123159329751240) (lf 6125057699778824273932) (lf 123159329751240) (lf 123159329751240)) (lf 16779215084) (lf 13086851136)) (node (node (lf 10994736881380117200906) (lf 100060658925622) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1007691) (lf 10737909816) (lf 1007691) (lf 1007691)) (lf 3162419) (lf 102258474057744))) (node (node (node (lf 11074117765) (lf 1008889885857775640) (lf 11074117765) (lf 11074117765)) (node (lf 855786745484361882) (lf 1144037459110920268) (lf 855786745484361882) (lf 855786745484361882)) (lf 1908841) (lf 3277185)) (node (node (lf 1225023080250851340) (lf 86866519228446) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 128107132035269) (lf 639585917903945736) (lf 128107132035269) (lf 128107132035269)) (lf 2007283) (lf 1116979577059827742)) (node (node (lf 8191210140627843104918) (lf 1144030862041055272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9003002018649834406036) (lf 7010528436916257636364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523620417) (lf 123158389325900)) (node (node (lf 1958059) (lf 9371873831031705026614) (lf 1958059) (lf 1958059)) (node (lf 6510321693) (lf 8781415881189735350308) (lf 6510321693) (lf 6510321693)) (lf 3440961) (lf 102258876825616))) (node (node (node (lf 40133852274697) (lf 102258474024988) (lf 40133852274697) (lf 40133852274697)) (node (lf 69823350956091) (lf 1004417075240370184) (lf 69823350956091) (lf 69823350956091)) (lf 7181262891) (lf 123156241842192)) (node (node (lf 14295408773) (lf 837756397210255390) (lf 14295408773) (lf 14295408773)) (node (lf 59928551661581) (lf 936823494652919816) (lf 59928551661581) (lf 59928551661581)) (lf 16712130791) (lf 4496818220)) (node (node (lf 1400995) (lf 1116994970222805036) (lf 1400995) (lf 1400995)) (node (lf 1826967) (lf 1062926485121630220) (lf 1826967) (lf 1826967)) (lf 3457297) (lf 1144037461594194016)) (node (node (lf 12550856883) (lf 1116994970222952506) (lf 12550856883) (lf 12550856883)) (node (lf 12986944728738600517712) (lf 91263492096038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457359) (lf 123151745384464))) (node (node (node (lf 10403045515) (lf 1116992771199516700) (lf 10403045515) (lf 10403045515)) (node (lf 17114325175) (lf 1071979316391034894) (lf 17114325175) (lf 17114325175)) (lf 1648386740300103782) (lf 927848735823216664)) (node (node (lf 10330573028832560988180) (lf 9150539910550412492830) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8781650092016033906830) (lf 9002947931467330224136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905708437720) (lf 1008913531129298998)) (node (node (lf 31338833174565) (lf 123151745384492) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101272277) (lf 1044913185855340558) (lf 15101272277) (lf 15101272277)) (lf 3473695) (lf 136347495137296)) (node (node (lf 34638441930791) (lf 113254932774976) (lf 34638441930791) (lf 34638441930791)) (node (lf 1876131) (lf 104457765879864) (lf 1876131) (lf 1876131)) (lf 3440993) (lf 1143997876691763224)))) (node (node (node (node (lf 1597587) (lf 7600878297068635340824) (lf 1597587) (lf 1597587)) (node (lf 66524279021593) (lf 9150539933640156676168) (lf 66524279021593) (lf 66524279021593)) (lf 16443547845) (lf 3178869)) (node (node (lf 9961376916589078724614) (lf 1117005965339246620) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1026937276495052932) (lf 122608297689148) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941737) (lf 123158389325852)) (node (node (lf 33537050976269) (lf 113254932676648) (lf 33537050976269) (lf 33537050976269)) (node (lf 1745107) (lf 738667308729532428) (lf 1745107) (lf 1745107)) (lf 16376496348) (lf 123158389325888)) (node (node (lf 24741897609229) (lf 1116992771199598646) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810635) (lf 104464342564924) (lf 1810635) (lf 1810635)) (lf 3309875) (lf 113254932512784))) (node (node (node (lf 1006706695) (lf 9371873814539030609944) (lf 1006706695) (lf 1006706695)) (node (lf 1126002723126591642) (lf 9150593980134220103758) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 13282128667113555558440) (lf 13086457872)) (node (node (lf 3422724115) (lf 1144001175226777630) (lf 3422724115) (lf 3422724115)) (node (lf 8560226109437932765320) (lf 87970057519112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16712114405) (lf 1144003926154002462)) (node (node (lf 123705863954585) (lf 837769590141796396) (lf 123705863954585) (lf 123705863954585)) (node (lf 729111) (lf 801717703512834060) (lf 729111) (lf 729111)) (lf 3219847) (lf 954876383787122766)) (node (node (lf 1564815) (lf 9150593966940080570422) (lf 1564815) (lf 1564815)) (node (lf 15101305045) (lf 1044925280483213348) (lf 15101305045) (lf 15101305045)) (lf 3227973) (lf 5100797968))) (node (node (node (lf 110511187370117) (lf 136347495235612) (lf 110511187370117) (lf 110511187370117)) (node (lf 34638576148511) (lf 1004392886252634124) (lf 34638576148511) (lf 34638576148511)) (lf 15906726059) (lf 136347495456784)) (node (node (lf 2080579607) (lf 9150422816960100646942) (lf 2080579607) (lf 2080579607)) (node (lf 100344827939109294114947084) (lf 882780298319200264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114783975) (lf 136352529055788)) (node (node (lf 10773348923201055662114) (lf 113254932676652) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9076798002143725928598) (lf 8707718963693170966540) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3424537) (lf 83565836697616)) (node (node (lf 16308986035) (lf 8265096210403906191418) (lf 16308986035) (lf 16308986035)) (node (lf 1013431976714764448) (lf 1062940778772791334) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473749) (lf 1117005965339246608))) (node (node (node (lf 42333143932939) (lf 1008908577555300380) (lf 42333143932939) (lf 42333143932939)) (node (lf 35738356260921) (lf 14966587448) (lf 35738356260921) (lf 35738356260921)) (lf 17114718443) (lf 1116999920173121560)) (node (node (lf 720660063086346376) (lf 9372062969021915398174) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 44535523155985) (lf 8707502790911056789516) (lf 44535523155985) (lf 44535523155985)) (lf 8523833451) (lf 102265520652346)) (node (node (lf 57728185999399) (lf 1144027563506122796) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101272265) (lf 765702107344224292) (lf 15101272265) (lf 15101272265)) (lf 3227941) (lf 900806791724777488)) (node (node (lf 93696104730989123407757334) (lf 139646433067072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1597603) (lf 129749620326456) (lf 1597603) (lf 1597603)) (lf 3539297) (lf 819738698689347608))))))
set_option maxRecDepth 524288 in
private def p18993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1494312861508ed00b60488aeb00262b440028ac5029600b40ce8acf036a06c455c8ac9008607e40bd816d04960582016c01315a20014562809115d6088c0a581630afa18b42c0858d032201245678ac9036a07e40168ab8800705bc00181968123024c0488ae103662b3c0028ac5033a06cc5678005158a0f940af857d157218b40e483db15e9009e1c284f680270014562804b1562009c0c7814b002608842cb815d0afe18942d5824d15c1004e0ac8ae107ce004a03dc07b075d004e00981b3159e063c0028ac5037206fc564815f1571063e009809395ae00145628177012306e456440138026165c558804b8122002c0494049836200ac567401395d62b5c0ac8005158a295452b801315c209fc4a08905042607dc10a8185101a2b244b28af1071210cc0ba81bd0096012457a835f09aa14944b341698712040a009c1d700262bac56b8159000a2b140a5816902ee12a45648acf03762ae40388ae104fe0f9c112880b031e084c2c781bd0c5e2bd42d6826682d32bac0ac8169159e2b841f38225120505a60ac816906622b82009caeb02b22b841f38013159e05a4254cad7000a2b140bb8c4c802705641f38ad704fe0014562814b14aa295c112890302ee06145648af1086606ec55c8071031e06f42c78af50c5e16b400981f104cd004e4818159127e05d410a8013009601244ab81e1071212a41af416987ca15f4316858102d10f9e0028541158905a60b48ad687b711541ed419388aa064a1f2c005158a052c29f415f8086052c1f3816b07ca0fa40af85a903250f9e0a585810b0618b4317857d0b1e057c1f381928a7f057c29f815d081a2bdc0118af289db0d2c1a683a8832701c40c943db885613b2126c3db0499181e1df833682d3001456281b103662b24575817702d1180e1e1851880570014562819d029600ac0c78af500e2070455c45af87d205ba2d4cc510af9165e0028ac503522b82125c24b0af9152629289268a8f149423b4331800a2b140d481ab06622ac22a0c1a9033a06ac5588acf06632bcc14fc07508be066a016c04302dd00ae22a8c1c804710640028ac5004600b40158aed15760a34198829e8a7f052c208815e88d3113c234453d82ee2b5a27dc1d103e707cc56b44f589ea0d3427d45178c4a182208cc119022e0082276c14f0b0216340b58003032512c622a8af482d305340fb816902ce10ac0218af5038e2ae2235c379066d116e316859688a315242b24423889e109423483ef0c1a18b430044098a2e0e8428f4403851a0a7a127c451029e01bc16b846b0c1a14f42c68192849718b42c042298a82161208fc3ef0a8e180a05fc451032101ae22d845d075d00161148c4f045202fc0358004817f053c201406b880608945704005800a2aec1148c4b15da02fc57b8329081e2b5c0a9811f001601ac0b28417083a2bc457981b109da2b3c22881970b1a14f4629411f823e00dc046411f9562001455d8c4b15da02fc57b8329081e2b5c570827f0812047c12785ab0a82188c25884ed039f127c57840bf8452001455d8ad702a610840b2803703ca2ac45688ae1023e02fc11181f304fe073c2cb853d0b52092c0d1840383622b3a114cae104522bac2018af70846088c0f28ad088472b241148aeb08462b3c56b827f03ee05340db81b515ea2ae4215804302de16142a085af04cf1494133442395ae08a4575827f1592100c57b8421029a001455d8153044a108c08f806f0346092c0c78c510b5108a6570840315ee10840a9822903662b3c0d18423956200dc0b2422987b631542018af715922b5c0f28ad103ea08a44a082691299100e564800502a62b842018af1082e312c0b28037093e1022201cad709da100c0bf84270a7e10f201ec28d007a108c14e453f95ae13b420180051576181c29f862109620c9c1948aed051a00f4211829e98ab06cc5674c538c3e12c2204cab11576047c2048aec98a318b42c6440995e60b5c0d78868800b054c01c800515e610740b241958b0618bc2cc400580722b5c0a981951562078c0f38ae115a22bdc0a884a7081205941f9841715e213b4257861f0a7a16042cb8005159231440e8822104522b3c03a819a98a307cc627c1b915d500160a8817f03ea00120cac195159e00e457081af1896313a002c16d000a074a627c15315da0b5c0b28ad7082e2bc4484817f189b06c4564419580de069c0ca8ae08b7f0f0c19b419588a2053c0f181e715ae2b4457b82290812129c0ca858d0b2214f42a085a90c3e166c12684af042207422a5c54b0c4a16fa625c153007a108c0b24c4988c601f40cd4c478aa2311631a85709887106c28a4c41868a15d431485e28fff086c108821d0ffd206e10a821f10350f6e570828515ad0ea61e683db0a520ea41774c3f8c3a171a61ec3cd07020f7a613c3cf18550b16613813d022600820b6c42702d90afe162834b057d30ee1c38102987317d4221c6310bb5110622183e5088130de1dd832d024630d62ee86290ad530ce1db812307ae30c62b486310be930be16482da985b14242004c2b854a0bd2614c5110a5908e61e5837501be087409980f9020f15c431a855a81ff041c1a780fe846f08e41d68236984f03b4088813c90ff309c43f824310d9309e122824912a930961e5810b1841308e08a81369843096460fc0e3025d30760a782250321) (ReplayFast.packedGroup 6 0x70c1044853822a01a44b183d3076e0f244a08853101a03841b781490f3204e402a80a701f2257c2af83050c5217dc01148ab888a12f427948538a16045411e83d301ce04f43cc895d0096020c5a18525038e2d2a016c4bd00591ff63fe89670a7226223fec5350b591b161888c268b5b14cc4b1458784ee14aa034c85312121ff448285870b5a244c27086c5079a1414483852b06ee09e44868069115524263628383120f161c2d6891309c21b141e683c10a0a0f7429484930a35240e1e980ef022a04f2101c08302450806100835d040524061dd80cb01be073a3c6c3a1074608ea126c3d3049901a606f8069122208741ba83bb019603dc0e7855b095a18d42b882230b0a240a362c90500d2244429c890e8d870c6414a832a8c6700bc047462f8c6a1682312c38307bd123624686208c4718d42f083448c43136c26f84008c270d7429545dd879a0c541bf83dc8baf18742eb45bb80ae03e22d7c4c70c05161e4298901120a161c30988ab069a01a448889050a6a019c4894587920201a4488890510a616bc4558c250aee18742eb8539121e0f341e583c10b0d16be48080691222241410885af07a616ec487813f0f1a1ff442983c107ba0c54484804b120e00240418057155516be429890100d224442ee88ab0796042c07185af06c21884487838306ee1ff4486821701960eec07b81cf0ab612b431a85710782307c2c1825f120518861b0834d0692042c1db83cb00d2244429989130a0a14a4295848704a2242c60f85710c6a17cc1eb82fd1211184e1b080e300d224441088c250ae218d42ad8539121e0e0c1bb87fd121a183606580f68c130f340b145af920a01a4488860912260f4429c85ae8c1301a429a89108bbb214c0348911120217741b085bb121e0dfc1c18377120e1ff448680e1042e0c641dd80cb01ee157431885db065a0a544844607891214b22eec3d30b5e16ee03489110a7224122d7c163121d16b603489110a6a241219bc0d5066d16ae26c84f68b5311242ce84008b47167420085070a31167623685090a29166e1b5830d07ad00b618f802c8b330c7c303457b8b7a15ea2cbc275040901a648284bd09ea01a448986c30d8a14dc48783c1079a0e04224844507ba13dc24e84d3185a14522c9c6290b4516462fb858f8c52157a2c6c4d709a610022c3c3dd05f20c4c18a878d1212242c48382c901360a8c17345858782160e28585188b03020c1b980570546293407c83450ab618d42f0457f890e0bba287c3d707b70f6c2b8450d8a1e1434200457d864614342554579863e0cda2a0c0e3044505b62dd816d02610cce18f833280d312f426a806909ed14fe0868245024901a61b0838906f60e041c280688a7b049427dc1670ab9024608580df012204ba258c10701ed0fb606f822280d3243c48689070ffa0f141d9831910a624240658307052a0cb461c802280cf0f4413d83ec8013019c0048068895314141e08518831f11240c743e789aa0f4425984b90a0a0f9a0cac0cb06320652219c4d508230f441f6c5050a550fae0eb823a87cf14a41f2c47f090610021edc6350be50cc61e9813f02c5073e1b48319039d09fe2fd85fd0b75099e31a8632849b09ac0778c22841705cc105422d84da004a0cbc3cd032d088e1e58255021e04ba0fcc5db03e718c42e141d18c5217720e7c32f01ee07262ed86310ab9065e1c08162832b0cbc0c8c5dd0c5215ac092418f89aa0f4422284010a1e11fc294416f896612e4200416d8bfa15e20b3c6310ad1058e1e083de82bf15c431a85b282bb03ac2708204817f09641088b988127042c6128091824a01c62b886350acd01260738c22805b0f0c1bd833680571354260837b09ed008e1b783d680271444001c4e10a5500060488aeb00262b440028ac50296008c57b8411094e000c1168acf036a06c40db8ab915922bd402181f9085605bc2c085830c5a18bc2be859903a6000429e81608007004c568802315ee129c0028ac501222bac0a5802b159e000c56481bb005a2ae403881970b2218942cd84fa800700ac567801315a2008c57b84a7000a2b140488aeb029607e40e8859d0c2e161c2c980491572070457a84550856000a024c071008616bc0cb402b80262b440118af7094e0014562809115d6052c0da81b1036e2ae45648af503f2010c21581d1032a05ba011c005158a00ac011840d080e073c579402b81222bac0098ad1000a2b140a583e9005a2b240fc804915ea06dc0e08acf157208b4021816f0b0618bc2c7802b15c101260098ad101222bac024822315c101260028ac5029600b456483e900262b440488aeb03f2115456781b51572010c0b785830c5e16641f681d0805b06c40de84b1159d008e0488aeb00262b4401181f301222bac0098ad1000a2b140a5802d15ea06dc0de81c1159e2b2455c822d008601c40cb85910c4a161429e8166805b0fac0488aeb00262b440028ac5029610ac56481b103762b3c55c822d00e2065c2c886250b360742011c02315e601240168af480930244575801315a20014562814b036e06f40e08acf15922ae404981f900861644114816e805b008c579809115d6004c5688005158a052c016862f0b1e024c56781b503622ae4564804303f201240b74093829608b40d080be805b024457586130a8d008e011849f15e200b457040498b0a)) (q (ReplayFast.packedGroup 6 0xddc6268c4f0a1614642568b4b103224044c24c4d80f2004c09583c1045a0f7c0348565189a313e10d8219102d313603c8377078208b400985650a1614642568535102e24044c141cf8196073a116c079078203ec1164c2792e22bdc02c80ba8c1b059c2da422d80f20e0c1e083cd07ba309c17c801300f20f041e585dd062608b43d2896f12fa25e404d82a30592183452b422d80f20f042ee80130aca0f340348c4d189e01644b986350ae23094116809b18a3295405c85c50c521552627cb4b12e108b64bf822d128925ce02c85c10aa2295405d808312e531365a587a6984f004c2b2807904ba0f041e683dd02160f2c1898535159f1e944be89791207026c0988c4714ad05b604d816d050d159603c83c10026142c03485650ac603ec4b24563901a037c08583cb02560dd4568855b0ac618d42fe85710c5604bc128880d043e0dd41e083cd07be0d342958acf12cd0f7e1e6814107bd204e15182b28acb01e41e080fb0ac91b6e17c83cb0bba0c4c4ad895f12ba016404d82a30592020c05a860d85ce180e22e85508acb2594034801303d601e2101c3bd040507ae1c183c1079a0f743cc82f90796177418981c712b6257c4ae85c101360a8c16486350ac9071e2ee831312b629544af40798026142c03481c700f21b6c0f588150432037c40985710c6a156c3068369130212ec301481382160f2c612812f128e097457989888c1b183407b8981018e00b20f5c6db038e07ac1b1836f189a204a0f5c1c700f2240c57985370dc212f40eb81e903d600e40b2841d0811240e0e380790a1614dc6138903130a31361e180fa984f004c03c86db0a6e071c034850b1206042c1e588191296086406f80cb0962308236dc1c70712309c36d86dd10a712f44294c27838e309c03c4c3989b230b625e84f69853054c0f44c27871212f429b84f709aa1b8c37088529847135427b49058786257414a896080f31b544b181c7002601a425e80fb08120f0c4b08363120a203403c821309ea250420981d715af07a456b81ea838f071c61189870a6a2d2c4c4459f8b3e150e00385f10a850576136815c9847308c613898b1697142c5a54c278a6e071a0e1c4c70385308e29c81c6983b037c07b4b4b84e22b12248c49108112bde3d3808312f5250e3ca808312852bd61e58265183d2bce1e8822c95e3122429441c792c6071c4b24aed8632031c197491192ba012c041830b1625071e00989110f320db41db810b038e0f2c285822d12822b742b886350be60f5c185895c95bb0f2c56e4aeb86da0f2c21d80590b360c342f985f70c6a18a42b885c505660d0c0978251158a071a56ecc1f15b309445624ad780720592568c0df043e1ff2488c3d1038d2426183895c8aff0a942bf40798786258418c895d076e042c1e580df01961ff42ae855f0c6218a42b485db0bee048c19682d30045004e03c83c101f6004a481c2711221203e0b38552802701e400988bd07820f3403488b902821dec40783e0917322f41e6806907060f743bd880f85f2177418988b5117222dc02c8a550106172405d85598b7a1562009c3c101f6004a303c58f0aa915962e882e688bb18d42e840fb8a1612f428c401381f604540348013043608344a4826b07d5004e07d83c10a162b241378565120603bc22e83cd00d2004c0dd81c10bba082400482ed069a2b5456e83dd0a4a128c4c5897108762b621f5c50b07d511761e687a5002611722b2c565079a181c03483c10bba00241768ad5101e262c40c894b12e20dd426680e1087603e456c8563093e17f428a862b095a13c2407c25b0a6a25222b2c7a5079a181c22ec5350f4d0bb602a8059101d03ee1e682ed12ca0f041c086d50db2045428584bd08ba1452079c0fb067e03ca22ec4f709ea0d4c26b84d308260ebc22e840085db04541e083cd0a1601a4564880d06ea087c137890912ce14ac2968013069a0d741a9847112820f7409e83af01c20be41768095058e1ff44af8565078e0ba42de85d8921309bc564880d043e0dd408a850b04762b3c31585fd0ac61ff40708908959f132c1e08519095a1774278843b12b52b261e08625879a04fc3124ac587a2181a55dc58f0b6d16fe18f85be95730c141db83c50592295c2a885570c6a18742e885f905ce0cf41eb4a5781060bfc05b4a5588760dc402c82a306060aca49fc5351311244e29c890b8a6e262a309c4d7088a13ca0e3c53312cd01e603c81c7117622cc28582710c2505760eb815c8c27244429c88bc838f142c13983d1038e184c485491187a2135429547fd81ee03e406380cb00b625844ad846b863e0f0c263846a838f09cc1e8850b022a08f4073813d038e30a203cc7fd00f2262c45f890d121f12f4137890b069e0d74204849f09e52436073811507a6142c137813d036a08f203cc079121a14dc45d45bf897616fa486c50b022a09bc11e83d3121a05240da8138921b142c08a823d07a6039c0da813c92170f4c0a48c22920f0da4306433797be0b5459641c3863e0f0c19b40798ffa142c03488b312ca04540e18907047601e440682131213075c4a040798a16045411e83d301ce04f403c838904761b5436c84bd03ba029401080d3020600cc0f7490780d209ac4a08213101a24161c484bd0daa1b64429c40909ee11bc236858c83870454285826f047a214c26c890301de) (ReplayFast.packedGroup 6 0x1e820e1c2570792091408688bb1872158a0c5c1c700d2004c083827f0542095c2808245021a2b244b687a300b20a1c2d985b50b6e18d431886290b4a15a42c5822f039a12f40e1822d130210dc1dd818b0a7e056c06381ec854325644aa846907920f341e083dd02160974189879712a6240c4a8427f84fe083429b82a084ff05b413f825704a60a8661c894a84ff0a8412283b70a6e1e9c1e2859b04fe0a1a0b6c53712b1041e0e3801300d2041c1a4834d02da140e2828af088471834143416d82da0dfc21144978b7a15ba0b6c16d1226140c24b8377189e174429a881712de16b44c145d1903225c44c285ad80b6143e1dd80cb044f03cc27d853e82db0e0c2114107838e004c034816d189e041c21c850f044e255443f810d0a76176a113c50f189e0f1429c8957021a091429d88bd04aa1742083c069038e05b462780130b5a17ec11385e112da255445d881506e6016c06f80f9020e088a2fdc913092e17861e083de8b5b14ec03481c702da244c1e98c4f092e0f041ee8009009616b43d28979102e01540418aaa8b5b012c29a881912e22bdc02d843b09462aca115c7a7050e16e430e8557184d05b60e3801300d205b428785ad045610e44aa887f021a176c10d89868bb710e44aa88bb04aa0f2c28283d1091214a427085638ac6251a115c50507a20f1429c8957117a043412282550ba2083411589488ba322f42828ac504ee25242b1c5631841171e23684008b5b071c0b6853b0a1d161e24585ac8a1f108c21cc3c10bb9108e211890b130d108e29c893e82db071c00980690872143c1e8842312da25bc4a783c107ba2b2410d810d048a0c4c45a879b12d60f2c12a816c8847143c1e881c7002601a42c383c107ba2b2418988b90796042c21189570f4a25f44bc82551205108e08583cb05f2086c2d084e10b82108c61085710c6a16cc4b98287048a1e5a211c94508461e522e0c50515b1168628282b28b0f143c28283d100d2004c0e3843912aa21fc4c3821b0a7622ec12a84890a5213844a385418a82158e2b886350b660a1a29dc505059d143e00981c70872143c4b7853512e1143e0348013038e140c0868497079a0f041ee8ac905f20c4c45c83cb04aa2b3c29a87a712fe108e04d84228a07255c29a8958892f24fc4c3446992aa2b2445844399226089e28282270a7225ba113c539044e043415984e1076e0f144a48253059e22f460f85710c6a17cc2cd87a4859f0f442448c4c85670f4457842a18a6e25c2113c53912ad07ae2b5858f01e5071e0e381eb12c60e041e083cd07ba0be4113880d09ce004c4a6810d0daa1b6403485dd0626256c3cc800912be2574025837300b60f1c1de80830592293429d86370c2e183c150839b09fa14044b384d507ce14a424b84f285430b2415183c70bd617a431886350b86174c2e582b305ca0b7c21c846883d7089c0e3801300d220341db83c5129a04340f5896707a2141426a852908e2121c4af82a106f60e144b0895b06020a8c01182cf0be60e5c31a85d105c90a8626a86d90daa0a820f5c80d021a14040f5894118720dec1c2896112b62424167c0cb06320dbc1db83c5004630cc2f985f50c6a18c42f485db07360cb4167895c83d720341b783b707aa0f1410980e10ffa157c31485f700460be40a481ea8753135415ac3891859089e0e3838900d2089c4b183cd07820f7456488b30db61e62150c3e709ed089e0e380690f32089c4ad8297889608b625e84f4844f0edc1e2836b0b36016418685f70c5217141c486d50db212f430984f709ea134c21b85a9120a0ad20f5c9110f31071e034801312ca07ac113896307820f34406821f06ea17744ad805b045a259c28285631166000c4a08799001213340708a51149e1ff455e855b0ac218d430e85e10b8e0d140e38a5505420f744af834d090e0ea2116c069002625940f5822712c60f044a6810d0792140440680690bba256c02d821f0f32002411681c7062617044af895d009618d41de82c9010617a4526839a845b0f341ee837712c20eec06580f30aba18c42b4812301062572113c80d043e0dd44a6810d0a66259c11388b315a2156c31a85710459089e28283b7078a000c4a080e10ffa157c31485f707ae2574185879883d7089c4598965002601a414b81eb12c5108e02c8c50852f253408683b7116614cc4b3850506da0f2c3cc8aeb12b60a5c4af83050a1e08b214bc3d1090e0c4429681bf185508b628283d115ba2504115c4e10b0d089e1138ac912c5089e4b2822d12ce14140018941099a01a410a836d076e0f141e98013129a1e64113822b12b60a5c4af830507ae17d431885cd12ba020c16482df0653119c28d4297890e0c442d6422b86da0f1428286d50db210ec2cd85fb0bee17f4314862b0b8a13c452a84ad12be167428a848708de188429442278f32133410a836d076e0f1408686d30dae0f0c4ae804b12c2020c185831918660f5c2f985f50bf617dc31a86310bfa18a42d085d10bd215a42e6862b0b8a049c629895b168a0c444af82c9185e0b7c1cd82970652140c113822b09e207ec211834305c9314e21d8059052a0ad21bec37d0385000e1e982790005313613d852c9203131428a45ad87a6029c615456586320cb2116c965159216b203cc083024d004e03c83c101f601a42b2822d002601e41e0812b07be))) (q (q (ReplayFast.packedGroup 6 0x38c258857c823b037c258811c8997132c26687b4929b038407b4949852a15924a3c4cb099a27024a2c0df119d250e18983e0928312f41c084f6927f059c0934913888a13d2488c3db10350aee1c2844b057517c61c08c38885f16a42b3411f895a17c2028c3c1070210ba003c11f00a2001a485c4a107b9242630d82e8920b0e7c1ee48b991721022481c4110a5a136c28483e51177131420448b9893e13d245ac50911670f9429448b185220eba432c0590171206e1d983d688b3121c177442f8a0a13542948c2309f2146c25c84b3085e11621f5c11507d5116622c84009023026c05a462d821e18b2406c10b15e9202e085812e8c2f026c30b45df8656177c1704809877230bc2ef832a8da7159c622845d025b1b4c09647fd88de0a723d1c2a505dd0e5e1cb82de8f3f042c092450988de1422269c2c90b510c8e26983228f3b0d74080479b813604c23ccc2a305c91e5e09e80a38146029401047958a1614723bdc3db07ad1d7e28284d50a511b6e0418b608db30c2c1eb46d78bae17e236ac565088617d41eb46d386860b9a1f1c37f062a0f8a2c8c5910bc518de282863589c209dc295463181c2085c483462d84c60472291c58f0a4501ce039808e85e30c44178462b85be18a62e3856c8bd317a407946278a2214aa30ec52b0a520944238813302c2186e2eb857689bb072407941db89ba076c1914613833208f22eac115027907e60fc832a8a4715d42ea852285e30a9417845a38c26168a07cc0e1042e03e230bc2a305cd18461c083dc8c1f037c085812c8c1717cc622812c8bbf171c2ef443787720a5421b85648c030ddc30445fd809e0ac22fdc39905cd17c623384088bdf141429645cd877a032c48382950b9917b620a829c8bd70efc1bb83dc8bd313ac19745e7890e1796282852885cb0b2417245e3876e15c22edc1d704011746199857901ae0a722e7c03b053917360e485648b7b0a9415d41c7838e2192011c2130045148e1e3852281230f2c048419587760652162c3d30589157e18c8c36878b0f14619454786ca157a212c4250a8d093e0d3824e8aff0c442bf459b878a166a293c21b103504c61e5813083a705440e941d582a207520b5c14d02d50a66145829885cf0f1c173432f86320cba195c319065504d61e58134825b0f2c0964133879604ca175c3c90a4d0ba61e382ea85cb0f1c1724161878e0ba20a5c14b02c1169e2de85a68b8f18742e745578c3a155a2a2c6290a89171631486268b1718c42c545bf8c6217322d4c6350b51169631a85a48b6316c430d45b98b62182a2a6c5f10a990fbe31683ee8b6f18b430843ef8c020fba1cdc5ef073516b62f6839a8b5317a41cd458b8bd60e6a1a2c5e50689161e2f383448a8b178c1a240078a8a001a2bec0e3025f0f2c097457186de0f5e1e283d68adf0f2c61044ab8622161a192c5051589058e1e881628327053c0c9429b851a0a6a191c3230955031619280c482cb054c0b2417582aa05d21f0c3cd07c10f761e683dc86770c7c19d4335863e0cd219cc31f06710b3614882cc853b0a3414e42f1879e0bc21f1c3cd07c5066e0ab819a85e70f3c17942ef879e0bba17ac3cf05e90bde1e782f68a630f44298452987a214a2296c3d10a5907860ac81e082770f4c09d413787a604da09cc3d3027114ae1e8852a8a5f0f44297456989b615f214fc157053d158e0ab8c488abf0c2462944f789ee13d430984d30b5114f60778275027b0f4c09e4523825a0e64173402381c20dbc1e280f90b22008a28fc505000514262368620886310c4226450388de131428f449189aa019a0f9c2a3185e0ac40f985cc88d303ac081443783f20aba196c35b058509fe29e80f282db04fc1264049879a04fc024411d8796037c09741078776032c29f40698a12141c2004013838e004c0348107023a0d241a6838906f60e041c2827f0a0605b2176c6290b890ace18c80cb0a7e30d419642a1892213d213fc96d12aa260440a805b0432143a0b6c16d043214dc40c416d82da14dc2e8411d820e0474113c50509aa0aca0e1c287157603e20c5c46f0b8d047608e8297020d047608381c7002601a40c582270386047413f89711032016c004804b15ee2aaa13fc1c7020e01a412b827f0bc20f040e38069020e089c1e983dd05f230e412282a105da0a1c2db85b90c5218742af85570176020c4a1881112d203841b980f885431d7c3cd879d0f2a0dcc02d83bd01c2143c07c87a10aba16fc31880c70ad214fa13fc22712da205402d850f130216fc06380f30aba18c42b4853f077a25da08ec1c7020e062c0348013044e070c4ac880b129e25541e4805b079a0f041ee82f9062600243cb895312a2012c1de82c90106293405d849b0aa215542ab8ab50c6a18a430e85250a4617a42af85b9073603cc08e82868387070c0b64227841a086461c880883870edc29b89711032174402d85bf018e089a0c5c107038e004c034827f031608340e183cd07820f74115c4a30459070e61c8946831701a400981c7020e09fc1508245031626241e683c107ba2b2417c88bf04aa08aa0c5c0690026071c083827f0542091408683c90a02095c0c581c3079a0f041ee83131872012c13e8437050e16cc31a85711686020c4a18c21116d10de3cf87950ef61e7461083bd059215cc0498631018e17ac2df839b0632) (ReplayFast.packedGroup 6 0xb9a30bc3090592185a2ccc3770b3129c6189897e941f0c2405d469d988e02da276c4870626250c27683dc8b3f138429444e58b3e074a1a0c5050d3a1682172c2c908ba16a41a082e485370a6c4e6825d13cd0a6e12a8263141d08ce1fd83fd09ca07720a8c41f0535053e0a7815104650b8622f819a85bb0b741c682e08bdb17b4131825f138117b64f382651321081e1a6834f040d0ade15b85ec8c0f181c05a4a6f908a0a54419499588422c9a1a4c349075d030e23380c291830c1c510438f8a36119c1c7469d8a12146a2edc1730869147623384ad0a3914c612c825513290e5e460869d11c10e3e1c7839686bf09a42ed41dd851e0c841af40e5837a06e429840c583ba0394062479d869a1e72026c0e9009923460ac8155040d1a7612a88d08d370c641dc858a8d171a6c34e8020855f1a34345802083f307e4157411184de044243cc25704a621e24a4c3b912912346129825711a101e61de8078886f0d9421b4a6584b62b123cfc3b70f3d1b561e88a6487d70e04611426b84d60faa2bfc3d10afd0ece1b183b30da90a7e1bb829e8c230f043084a6b8a1616ba2fcc30b05c217e421f4a6586420a3c1c484d506bd298e25e840894bf0ddc1df833294bb18fc34e86970d2a02140614a59801e0fd40b24a53875a146a4b2cab312c9056e0ad81a1035629424b9c083160516e627085b892b3142c1d7479b84c61e6a180c2f905760c0417e83070e4d0c0639883010e4917e62e385f89223244429c85370eb5244639085330e451166148828f08b10aee146828f057504a61d98129087d22de37e8605871230e22dec38906420a3c26c85b981d60d7a240c911025d100e1468810874f021c09043a58e2e0a5438e43578e7a1cbc14a875086ab08744ac4311862216f214fc3bf066908f60408083116d06561b4819484770e0c0b142258836100a0f1c30913e1066624284810801051e5058a070a662822045c08b03662a840e385b914fa2a040d181988117022c54d8aa1038e022c1e981e3044a06d40d88a731526051c457809b0f1d089655081c701160f3c0f1891f0362051c54941e3953e0e9c1d28a97047a0a7c0d18a64833329f40d2819d14b1051e0bf817702fa2a945458a8f14a5022e55083d1079e022c50283d311ce08943e485b914bd022e1128a6304a22a841d383a507a60d545358ad1118608ec11e819901160f4c1e6814714b9022e55083d3038e0d5c06981e3115e022c4b9860486af0d5c1a485b9020129ae1288aea86ab0944550835506ae08241328251079e0e9c1d28ad1133208f40db81b50f52026c2928a7694c706f40d885251531297e53681b514f9297653f81f714f5296653c8a5d006e2a0a112c3a7074a09440c6823d06aa0d5c56882250411234e4e889cd0a66273a112caa1038e0e9c1d28251031a08f40de81bb14b2234c1128aa30a4a0f3c1e883d311ce281404d87c891a70f3c1e988d31392026c3db4a5994e206740d281a314de29d401b8a588c0b18145318a5f035629aa542c15902ae08fa4b9c49f12e62a1c5428a8d02ee2a52542c17f030a2a12543ca91153a05ec543429f96622a9c14f8a97033a2a2c01bc03712e52cc60d281ab152e2a2c03a819b006e0fcc0b24847909614dc4234b27806e059258dc0fb04f92b3e29b8938954316e45674a8f882e2a2601981648c0b2a240d681a9154116de2db860495132a240d78a8e95ef12dc2004af591162234299888e94db026c5364ad187a20f4c5688af5158a206e40d88e695eb2b441e883d311862684578c2631319093e205824e95d70d541ab820895bb079428c424b8496152a56cc36b13dd2b461e98ad11183097412d825711812b461e883d315a2265412a88d095a30f441e9825304b22382567ca81050a29fa562c26504c2234a40dc25f13a116e61e683d30289152e021842b02d510fe1b1881a853305ac21f80898b721622014c0290532152c0444abd8e6a1ccc010481186f60f0c25d83328bbf0bfc40840c386ca177a03bc0c300ee00821edc33d06860f5c1ed812e857300d420a82b905392aee00680190115107e20d841f08112ad655a8abb17c606a45984abb833a067c59f4ab5975a2ee40d18b1a95672acc5e2819f16a52ace0d1819d164525965f68b3903522eca09cc4110a0a04e20d0cab312ca2cd40d08b1e92cb069c4b24ab396ae2f240cf8bf094a329440d181a91769294659d819d164d293e5ee8bab033a2f524bbc977149e2fd40d18b5e949f06940d78b3692ef30245f581a7169d25ce20e816492df15642ff491186c624424b6c083017525ae1858b5292d3032c1e24967961206745834965835a2ec249fc93f0ae5258e1e184c318860cca4b0c55d12bf059c09041299862049a090c121072204a24aec3c308de130c28a495b82c20e341eb41fd8a5a14bc26f850c829b05340a881fc872715dc2eb85750796026c151854507260b9a4acc37501ed255e1d083a304790eae17a82f306b60eac09e45918c4214ba246c591120d04e6246852c8223045409c40ed822203b409b43c586c60eec185808307ae0f142fa83990b7e110c16f811f065d2556041829516052516070894492a7015c079495181062c02258c0cb06d2042c2584345987e0d120e7c3bb01c2073a07cc37500ae03e24a7c2a31881242648481348bbf0ee414a85de8963)) (q (ReplayFast.packedGroup 6 0x12fc436479f81ce22fa097c10b0f3e01c409748ab971e06145be44d789ae22aa436c86d038e272429b801310e122e625e88b8939b0f0c1bd84bb09ed27260e3848910da14e43af896f802621ba4adc20f01c2250608384fb120d184e2638612927b060c56348ef850e057c612411d82160da408e486d802621b208dc01b003e046c45845ab877616aa45dc3bd0ca9178627d85ba8b630504300439386e20e4a2a7c2fd0bc511e61da83d681430e042f0407388560b8c05084790b62153a017c02f00e522d623384278096154a14cc17b084e010c14c45538aa62c3458481a51629214e0258b0c8113109c04447e785a602c43e547e38fc62dfc0d48b928fc7068c0cf8b82871b0e340408085113500e620e803902c9154e2a98b9503462e922a9c1af034e2e4a1c6c7d9010e1dda1aac89d0f4623bc1aa883b0a7228dc1e0838307ba22d43ed82f9062628b44bd812d8136042c04080b70aa2154c096816707190d563d188ef02160dd43f183551506157412a816713b225ec1248125077629ac51947e38fc61f9a3d1c7e70fb625ec429883b113a1f8c45a821d010204842b5858f0f4522d6124897a8fc7032c3f147a38f4603ca429cac90fcf14e451b47e581460b123f1c77514651e8e02b8439142d0c3e1bf830f120a1e8a029cacf1279001e02980068fbb05240a280e70ba912c612c820f09611f561dd80cb04aa0914048454184aa08442a0413581c613441328134809309bc02447cd8a0e076a2b2c0cb0ac91f0e25e83ea8c4f135431347a187760cba3c2c4c714bd177e04181010aa2177a3bac0c71531048e1dd80cb02451b5e1de808314ed1b4e13785d4885f0f241dd8319021a041c280842e8cab042c04182ff0da5194e080856688cb119426242c3870a0b0a018c0e7006118860ac8155040102260b580890879180e164860305cd158e139843280f7158c22f807b0335179e05580f48ba7096412a89928b9b05640ab8240826b0e4c09a45b987a216e22d3c3c107b9125e18c8107092e161a1c7c79906d60ed41c74183830605f45d444b597b605dc5e2432388de22ea0efc4b503be0c8a281c505078212a428d8503096e22d22cac07f0f8512fe1c083c1097d162e1a685a08a87142424a85e483270e24429407f832601fc3f186550ca614dc29c87e70fca13542f285e707ce11c43ee80270faa0bf43e6836b0f320e3e36b83d6832701fc3f183b70ee901fe03f87e712821e141e0843909da1f343ea87dd05f60e3a03fc3c112821e1429a87e500fe30f2018c13f070600c42e640f7878203ea018c031026d02f6070821701ed027631085e480ff0f04095814107060f7417c8313071e1f72012c25505920ef408583cb0b520e6c2c585670af6169c2e981270a7e14c411182310f32009403f80bd013a064c2a18594871f1f54164877502160f2c3ea877507821e840258249010e298404383bd1522159c2b685a90b8e13f41c7494192b625043f2495b8a6a14ec3f34941878219543298940897f12f427b4413897e104c27a494d81de052409b424b848a2a8a0a5c24b0295078e0f187c48023004400580608343068452881af034a2c620e9c4a703a525261d6813c9257097404845bb841e253226ec3730b75041626e852a82031174622810b12b501de1de859914be031c1498a87024101164b780b6806304140808045006201da12fc10f01c6097c09a490980b20c24002446188c2066a30ec4870ebd07fe26881fe825b1174622812c8c07180c52b46138786141428a42e994de20ea099c30512560ba42f981328b9b039c09f813a823b032c08e45ab81960242298c10f04aa04c219ec4e1091e09dc2974263867a098c12a8a04867b272412e89dc826704cc098833f13990ba62bb86130bae0cf417443978a620e5a295c36512910e4e181839289e70da42e641f385f607ca223c44709e50e661bd84bb0b550586295825101360c140b0833f067a18741cc890892570c1428e45fb80ae24aa1f7c3ef095d008e02d80228a3b1174622809b026604c41a185fa86b70d6c10442d994fa147416c48b1864222c21afc17106bd017602e8c3a86ab037c1aa4391809e040a0b0c5290a5611c4128861302620e441cc83d70dae0582552c305076a0f5c2f98c4508ba256a36cc3b50db127361c883d692b70b24096c09b0259184e2bb8c450bae17cc4ad4569848e2732072c27701ca0822026c17100990f96282859e823315a41f240218232184c0104aa3848e071a105c26904150cbe065832e8af3091c548403d8af20cec1bc803c953f248c2998926953b0a5439b45898b621622062c0cf01892a6e0718259026514c612e85309533131c2cc4a9782c60d34208423782b2055c11b4a9584922a4220dc2a305f60ac220cc41b08320cca549c60d024d045e04182950abd031608b80c4871b0e3409343ef87de187a548c3bd010e049a34ec69d02612a360e681ec8f37043c3cd4a8b8102049a1cfc4ed090e0c4c1cf83a105de0d64294479985f61e62543c2c90c5318a416d4a83843a0472369c09b05921b4c0934a81810618ac03c44638546118a53fc26515e129f61b383b9065529ee1be8a4688c7026c1648462898b131457b4a7989160c4c1794a73862617aa30dc48b05e5118e099861b14e50b3623182cc94ef0bfc6174a7598160b5c5a94a7385fe) (q (ReplayFast.packedGroup 6 0x1a7c32c8245021a1cdc1e382c9077a01e42b385a9063213c2328c3c705920ef403c8083011a159c52d85a8890319f42a783390cd218ec33a86730cf209140868079052a10ce2b685c70dad100e09f8196860309e406a86b5051a153c35686ab0c821a0c1de8083048a0434093856d0b8e1b5c14a82a990221ac213cc279055214dc11386c085530aa412a810f0a6e0c0420182270b0d100e24080db01c61b5445b42a9814209e4335810f04aa0a3418088110a6e19e434084810866038c13b866c84f314dc24885870d460c04086843f0bea059c39e8a95020903d607386d481430354050865107a603d406d833f01c209e420186f70bd20aa41c287490e560eec54e82b28807028406a865101ea038413c80db0a6e100c08381670bea0c0421f440387a6161c26a81dd06f6147c37940f581ea130407a80d501421944278810d01aa0284328800f003e006c00a84030602178c43685f5157a059c54a40f581aa028432883690cee07c42f4838504f2041c06583bb128215ac0b382b30432163c2fa80f50da21b34156843e84f31a7c29b82790d4519de06a80a10ca219dc34f85370d4613543af830108e210fc2f9845d097a009c34b87990d2919de4a0820f04321b1a328c339070217a42a785cb0ca2194e394895b0dd5194632980e1041e1942329c6f30c8e10dc3764651821a0914007801f003600544a08595157a01e427d84dc8b97003c00f801b002a0abc345863f0d2e1a54070820f06d2137402b82950ac230fc20d454f862a0aea050c0a10442153c2e583cd0782046c28285870faa1a8a2e5c5cb09e21f5434f45cb87da31142f985cb09820c042f145cb821e0954329447985fa11e22a7c0d501420a34360850510220f4435882210d06046c08383c102ce1ad435685f50a9d02860788537023a028435a411d81e2028429b869f023a13c22e2c3c7051a1c9440882c90d361ca22c3c28d10221d42278c28d10221d22260c28d001e007c00d801510221a2a13cc00f003e006c00a82af04f210ca1d7c20f12810ce614684c114bd0cae285877485530dec26c81dc83d70dec260833881ab1a6438c80d50cee0a340f5874106de14dc29c83b70e8e1d1440883010e7e15c406585f50bee059c2c7853f0b761c1c57986ee83d71c6406a867705220c841e685cb078210e439382a90e8a087429a87470a0a0ebc08487310ca2015c0f58202855310e439380d50cee0a34007801b002a204439f8731011a19440318083052a015c55740d58e320a34007801b0f0a1d041e680d50e8e0aa4357825d0d32194429a8745087216f440883c10e4e1cc4046873f01060a5458d8b5a855303543a387850e820f341c180e703ba0aa437784d90e8a14d438c42a981aa1e143a0813f0706039c1e681f1032e08ca06ac7850e820e0c06a813f02c503563c28741051a0aa439f80d5053d0aa614783210f0a1d041c185b90dde0aa41d4874485531c6434c86af07760c6461285750b8a15cc221857b01c60f2c1e68367099a08442c383c10a0a046c2c284ad09e20cac15484390e4d1e1638c87850e8a14dc1d487468f0b14e438c477587a60454458476b8a0a046a344c28d0f09194e06f8301090117a626c85df87a603bc0ee45cb851a031c065829f0e7d0cd61e18334808b01141eb455f848e2a2a23ec3a314a511ee285855e87d311ec1f4847c8abf1e3428d453187861674199828d080113b604380810fb5113e407896c80e7113c039434585460d1420d4437821a0dcc14a80830196157a1f7c40313990cbe6148ad6856312dc3e642938f42159420783ee8473034c3ce40e589c203920f9c2ff0bbd0416298868910da041411c843912e104162988239038e14d4438886d0a6208e40e381f30a6a25fc5398985052608743d380cb00ae04144bd429383e614c411c886d07821fc4298823910da0e0c1ee81c70a6a29c20f9c1c7086e0c0c14982a30a620dc40f9805705621724228823910da14d410e8871065e03cc3ba898483e707cc21bc5310d1208e43d341f38bd20a4c2988371047221b421b80c709da0e0c3b58871077a020c36b81f30b96013c22e81030c2e1e7a276c53104721fc221bc531047213b421b86530fe31a2440c465390da18042988239027e071c29a88be886f0c0c2f48293054614c41b882390ed621c44c28437010613a440444ed860608e43b58871021613b42f4429390da0a4c3c286528ed71a2429846538a6208e432989850d1314d40e34653852a17a62988239038e14d41aa432f81960eec1b885e9102613bc27480f303920cba2f4c5c30b92110c22885e88a6325bc436822b84561842291c4ad101113b632982028823040434442858626184208ec3bb01960974495828502390fae04d83030546037c29184dc8473071c43683c10a420fac2088013087213b4433886b0ed608e4564884d013621a430b85d90af62a6c298886115e6218a11cc3c109da21ac21c88670ed61fc402b853b0fe21dac0a0884d152e026c12882388b170f042c583de8f4b0ef4041810b127e15ba208c86d078221bc276897d0a7622f420883dd05f225e43d281010dc3026c344c55114ad1a1e1be8140882321b41a68377070610444c1881704a216ae08e82850b550fae43680130dc20fac344868707cd07e61b2829505f60a8c0fc46e3841e073a370c6e30dc2) (ReplayFast.packedGroup 6 0xda4483855b0c460a8c079870280ff0ce4323807f0c7618fc327820f01c2153c279864c81e70f0419540db832e018205cc54f0b9502d603080b5051a003c00d80150a9e023432587170e2a1a4404180b9027e19c419c806300ae0e9455740b98c961c5c041828d0c020e9458840b58e3e02a603080f3002a006c05480db07aa0354146828f021e0c5c1c2844b0582013c05a809b04be1ab41828683087e17fc2ac896c816b0c1405c86ad04be0ed41b1868307ae020c2ff8559016902e61468811060a02e426081f30e6902e621f85ff0ab202e2087c3050576043c04d8b6b07aa0512087c28d001e006c356825f0d560a5404686db0d0503ce03080f301aa036c18283d5051a0a3c0878717076a204438e869106c6020c1eb85f50bfe16fc2ac86d7074a1c541c2844b0582013c05a809504de04463ee8110821f0184146881101b6043c06a8305051e14dc2c3873d0d4610fc2fa85ff0b7e156436b8357070a112c160804f12d9043e2b180f38922001c38985370e01036e32780d50c96036c32082fd051a20442ca843f0bea059c31f810b152a191206dc0070c92158c33385370c95025e063839080cb032c2dd4061800e1c3c06a806500c2025a050c3d906550186330867f0d42003c00d801500c21cec046872d00c6020c17f805715622aa41ec832b0281025e003870f01421af408a80db012a1984137813d069e1d54032867f012e1a8439d89690e99036e330875501aa1a8455c873a81431984032867f0eaa0354182809b01be1a84085860b0bc5019633080650d7a035439086a10e760ef432a82490dbd0196003870f00ca01243aa4065800e1c3c0328b4b0eb5019629b8720800f028400380650a72043c06d8439021a091437b821104a6196414385b502ce01e439b40db81e614e40878439034213841e8867d01b60de43a487d50a3e1ad206dc375043a043414681dd0bbe036c35a894104aa2a0c3a480c706690186146800f051e00541bf831500c1068621c81618a6a1d62087c4390d3d03ce190828f070e16e429a853908721d62050c00700ca028406a810f0eaa1a84086824501e61d3433083050252020c39d410f8872001a079c379012f0ff41ff83fb07ea087a003c06501420354079810f000e1a8404b83cd04420f0428281a10236000c33486890b95025e29a86a2800f001c1e6822102c1001e101800705be0aa41de810d048a0a3403c86550ada171c29a86d70d820d5c14f8377018e025c1988680812f087402b827e800f003c00d808d021a091415183c7051a0a2400a86390e7619843ad82c905f60ef404180790caa14042b386bd0ca211742d482e5027e0b9c18d831d14d2299c23a847300c619fc04b840b000e2932101c10d048a119c10182f906021cec33082c9077a2a02180c2df08ce043412282af02090b7e29a873c8407119c08682450782169c08283e10706050415782030e750abe16482fb077a2a44043862a855314d433342038a6a1e8a087c0f300ca028406a872d021e14d4397410f8d2a193408682450e4a0b2417f83bd00f2020c32a856d0d56171c16f8467159219cc34a851f0c26194a079c065014203cc03280a101aa080c06a8065078e0ff41ff83fb07ea14e429a872b0d6a1d641b882a3021e18dc2d086f7069a1324071856f0aea151418c8749043f131c29842038eaa1af4396891106d6043c39d84790be6311431b856f0df103ce0798755026b14ec48840f38a7214d429d875880cb028406a828d001e0fec1fa80150e421b2c325820305521c54032844d0876016452a8aef0b920bb422885f701e61c7c09a859a81e70a341d28601053e04fc0638671043e03ca154c2030a760aa2030c06105790aa6050891108721c7a101c6a9021e192c050872101aa080c38f836d154a1c5a101c6cb0c960354348871703e6016421c871483e30f043b541a187a20f042828ac90235058628283c10a76046a09ac3b70d21028609a80a10e3e06840f880a101aa1d7c238850509aa058424886a88343028438b80d503e20aa418280a1026a06841018501078e0a3416483b50ce215c42fa88110e3a1a6c08686908553028409a871e84071a043ac83050d4604342f185f502ce07ac101873c83d70a3406380cb03d61d420f8c0a10c9506861548221003e0ff40f881e107ea12f4197415b820a056c0d042a9871204d405080d50036005432586e90b7a17a435480a9028a29b213cc77b1015097e14682a8826b028406a81350c96097c20186a884bf0f342de86e904420f1c146812b021e026c12f857b10220f04348811b0e3a13f418c83bb07360b2438b41358142035438b83390e3a19c434880cb003e003c06c801b0c96023417f8083086e2c14580871507b21772050c0a104f20e0409a82af187219b2157c13504f20f34240830101aa0a34007801f003600542de8811055e1bcc323824507761954376413581aa12041808279079a043c110828d001e007c00d80150b8a20441e0811b0a0a193c04d854f157a1cf43928365026917161e6810f044215bc2e284fd0782046a2e2c54f0592043c1e385730aee1a6c2e285d70982185c12283bd0b2a0a3414f80c7012618fa13cc481060209e406a866b0cee089c3ac467789e21404164810f078e1a6c2b9879b0cb119ae13c8736890309e405080d5090203d420187590a02))))) (q (q (q (ReplayFast.packedGroup 6 0x9b219cc0150a7223d44ef82450a810bee17d8840866b16544168a0711c6014418585c104d90cc607386d2824f043412281268653183409043218492041218ec5351089005600a89b886370c2400043178216043446d4315821a15e2180c80f017503b607680a302750bf6086855e858b025416242fb908614e44164015802a266a17bc53711f10bbe17b800685cf0bbc29b82e685df28242998a0a85cf282c29c8a4881ef0204090405193f201441778a2e80a3014451982fb146227e417389ab09a203dc41a80e1041e165444b8611079210e41898a1314520dcc26e82a30ab615743118167072a0e2c00d897485f70144519853513f103de56488eb01ee27e2028c53b11d601444fc42ef87aa0bbc17d40f780a228bc07b82fb8a6e28ca177ca2f0a72089c518405185de28c444b859500a228cc17389ab184a15dc2ab861108720be41898a131452026c432892c80a30bbc51887350e660142177c535146603de07b8637135503de2ca82fb106a03dc1778a3081ef0bec41a820f04b20bf407b8a2e85fb20d4095839f14520fac509814107c50bee17d8a2f0a7228c412c80f78ebe187423880f714510bee12c80e3112e202c1d48a31099a0e7c21c8a290726284a177c12b01e214d451985390b1628ba173c5350be228c2172c2e505ce2f1c0d78b2485cf06ac0d68b5485cb2d9c5e781a9182d0b7e0bd8bd6823309bc24583aa80a7046402942dd953e249208cc5390a6a24ea04ec119013908fe285823e83c3141c0f042d98316146a166c28f05220bbc00342c188c2146a15dc3b902c10abe2458007033101fe183807e855b12f448942a9852a0b7214fc3c30675040e0758103069a0812144c30b12610a165488c3108f109fe14a8307076509e613c88ab171509e613c8b9b02ee2e1a13cc17b02fe2e02136c0df06de01fa074c3f107f2164202ec0e900b9097e285802081430284406423395260a1a112c423003508862e988cf04a6237a10fc855043621da10bc1f30ffe08641068822841703bc13a87968407297c2e7859883f330d429541f383e620043ff880483e707cc48a8217124907ce10787ff123107c62928283134107ae4f58a150a6e285a0c3c187158d07761db859a839f291409f88f6830f061c5ee413781ce04fc09b4187830e2ea2018c275006100d601a822483430e741a3890a82db0d1c1a44073815a01ca099c13313fd058e10d8211115905861b286c2826b0ab43f3413386aa28e2039c04300da01ca096c285000d04761dc81f8821f0da42b240f7813604ca079c3c1128501f603e82cc81b7116400340d587720b6205ec3b50bf102e6271820a8153097453f40a180e201e203fc3b704f1007e0b982088037092454540158de21bcc29b8539137a26ec1f3875f09aa26ac2388487004e26cc17e838f1349001e003801f0036005406a869102161c7c38b864b06da2a92003c01b000e041421c850b0782007c06a80a10d2e160c03f851b0d1212b42338a5c814310e43258717013601fc208401f800e142c00d812b002a035400f83c1014210e408480a9016a0be4082824900c6193c3268329055d02d61e083e10b4e0e0c0a040a98a6a2d2c351401f802a007c29c8160803f2d2c003c01b025600540038701003e1c341e6853503e21c4a00fc0070e0214e400a401b800e02d438080a9000e02d400f870d002a006c05c868f0cde1c0410e86890a0a000c38486e5039e12b425440b98a6a1c4a05ac01f015202d400d80150e3e09ac34f867d00c21d24065873706ea1bdc05e855d02ce1b7412483a6816b03cc00d40a980360f4c00a84e701ce02a405a80b9070605b411940b9816a007c00a81610e3d02d629d801a8153006c00f80070e1a0e0c09f8163000e1c4c00a85350e01007e00f801a80c30f0c195401f802a139c09a401b800e1a9c35480150a6a2d2c3604015802a001c00d801f0d4d006e00d83c100c101fe17f82fb0c99018603080fb00fe001c380407f80c2006c2f8807e81430f3414883210782256203fc0610036001c06a807f0dca02845a586fc81431bb42a786eb0c8e097404d86170bb215ec346808d821604c203fc01b00c2001c06a80e304b2007c2a787050e06118c3244063849204b200fc01b01ee018200dc01501520184003870d0d6a006c3ac871f003e09b437b84f10d3e12c41d4867c803f02a4003870d00c2006c3138758803702a438f80a9002a1ad434f801f00361bda00fc0a9002a1ad4030801f023a19f200dc01b0e6d007e55085bc8037042c406857302ce2a5436e40158152018400380d5001e006c1e980b5002a1c3432c801f0cfa03d42de87590dee096c34f8737011a0bfc041826f16ba0a5c18b401f8152005403080f102921a7c0788659001e007c00d84f1064e032c06c8737011a254200ac0b500c2001c06a800f003e0e042f480db027e0ce406c807f002a018c1c085e901aa003c00d854f011a172c248828d0e7a0d5c0f5897280c71a042b1866e802b0e042f4813f00fe0ce4146800f0036005433786690cf2153c04686750ce60bfc041829501422d8200ac339070217a405c83810bd201fc007801f06720364146801b002a1bcc2a780cb011a1bb44aa86ea802b0e042f4807f01c2083c2688339078e003c00d80150a9e0234031810f0e6a1604394410f81c2083c26883c70632) (ReplayFast.packedGroup 6 0xf240cc808d11720eec18c80650eca209c41c810d048a140403c85670b5204a416381ff107901961dd80cb06d20194060810d0a02095c08382b30ace0a2c2d2814f01b903060468439033222e43dc89d313ae020c19080c0804b09141dd8319025200942b3831480e301c445c86bb0d6e1fec46f895b01bb10bc12b8501021a091408385670b4a08c422b8195045e129c2b581d104ce0eec1b482b3081e0f2425782930c3e133c22d82eb03a610a406e849680e322e403889e910961f5447f4199811a0664104c3830782169c28584a10a350666046810506420f040a388b90b0a012c1c68323096e06640a08b0c8333142c08a826f06562a145a781990a4a2d620a3c8b900e2023409987ed01060c9c21c83210096051c51341df811a22e4038884b01961fb40998083064203040ef41ff814e29e20fcc25b04ae264a0efc439144d04a61e384d2811b04a429b808d117209244c3408d825214dc04641c384ae097446f418d8216043446f408d83be051445c87e9038604a447d825d03f227944c3850102160f241dd831905fa02042b3856d188a16942d485c7011a1e6c11882c7012a28fc0c682f10c3622d451182f9055228d20fcc269173d07be18a8a3483bf22e409481c304d6279412b83bb063209d43f4826b13ca140408680ef05621d4c3aa83c9130e0bf42b385a504ce16a4118822f058e06340e682050402132427182eb031611c40ef81bb0279077e1d183ad08ca14520e1c1290a6e04a445c81c313ca26fc08688b90fd2096c1dd8987044a083449c41c3917226fc09487e904b628d43d2808311f6012c1378b4e828f05440a3406592b60192094c8b900e2077c03888b91496070c4f4810d0251070e0e180711172292c13588ff021604a609487ec838701c445c81c303bf09244c541c3917201c43f68a4b038627a40868129825228e20e1c8b900e21fb44e18a4b0386212c0ef88ff0f4a28e20efc363117201c41dd813301060c2c02281d9812a0cc20e1c0711172292c06581d9147103ee28584bd056a08b407d8449054210241d1846d093a2a14166858c82bf30940af81c2839312f40eb8323065d0246065809082e306b4586414d80b202e2090c44b062103060fc812080cb0f241b483190dc60384032820f09a2096c0e4855b0aba163c311828b081e18bc133844303fe053406081fa821f032c1dd81df09da04842b5858f03a201940b8810e83bf252c4b8822112f5075640c81d5010e08ca0ecc0e100ca083c0e4848d0aba0b4c4af41d5841e083440340c1885a03020b8c9b1052a269a092c50f00aa17ea048c5ab0502042c1dd81250ad6163c1b48091050630720b4c0e704ea081410481d902e21f92052c50b03bd00ce19880a7000e0294285826f022a173407380c5097a097c06981ef006605a2060c4a706d20f241dd8319052612bc27f861f05d6116c22981d5018216b207bc32101ee0412180c0a706610bee3da8c250f150b6613a894c813f153404f4191832214aa167c4d10792203411dc0e3188101961b480648443038410784f2842f141429483c11166124c48040718c6e085c1138221047604fc19082cf119e1ecc4d788bb073e26d200dc10b184a01c400d42cf8642088410b823b027e089c16782d90f4a1ce439d850285b31af435c8502859f19743308502822f0d9408b4221844e14ec082824916960884167810b05b226bc09487b285b3089c29d810504922d2c11082cf02160eec612857302ce2a5400d87d8859f23b446f810d02521e22110c53b044e04144df88fb021630942b98167152a28d2094c30b010604a20f6c2cf03da17ba10bc637044e088429d87fb104609646128c450b662d2c4138245042e0a1a110c53b0c6e089c4a28b4b044216ac46783af11bd0b3e288890283930eec48381c9021d0906297852d06ba25220edc273022a090206cc0d91041063e27a84450892063c28681da83db121c00340d9841a200a00ec159001a00740a980d903d9070e1068286828f0a545a841378c4a0e8c09b4067828e019c05dc53b0b15019e03380bb0386210c47b8a490216037c12e880b0ae6059c4c18a9500a1070e033831d017605042ca8067028e087421c80f30a6a23e451083eb147903e65488071184902ee03381470176210c5248439143e16541b9805701f227844c18249038609ac4dd41c381c2083c12d81c281f310e408682450b2a210c50f805700a20c244b6880f00f102ee033831d00ce051c2ca84390a6a288402b82cf130a020405d85550b1e03e413589bc817702cc05d809505f20c0c08c8a3c859f051c033853513c6165421c8a2100ae0c0408240b9862a0c242274067828e20b450480b90b1618dc4cd827b059e019c1d083ad069a0d742ee813d07ba27bc2ca809500a20be402b80f90106181a05cca090e3a1c6c416814714160f0417d83df069e0ce419d89cb0a160ac40eb80b905b10cee471862d0ae6059c028831502090ce641688e3021610e44f78a0b133609942be85750b1e03e42ca42fb85f609ac0a38105139610e44f7882d0b2a015c180c08100a20c54184830085f7051c504843913de20b42ca8057133603e42b08557038e02045078050828f0bec19c814705f714ec17d814706730cd429a82e7148d0cd6522853714910bee2ca8335169618dc17d8339148a23dc11080510616)) (q (ReplayFast.packedGroup 6 0xf041e6811b08720e7c2d088d511b2142446b823d052a148c28a40318062035c01880c100d6030c1dd8383004610e456485a706aa2384474831301060a544798433024d00c6060806b0026019c01887bb0ece032c086824508721f4403887da80630304082808100d6004c03383bb004610e401882fd0ada155c2e38095043a049204ac43900d6004c03383bb004620cc1aa82e906121b5c16d80b7107e0b1c04a8a78806301ac0098067004620a4065821d01ee13ec01840d795921e2a061cac911f1030628580c104e214b42478007046e140a060c0d700920e0c01180c10f160414040850b078210e42d385850a3623a41aa82f9095a030a06bc0c101a32d2c082832101a209ac276814110a50346190810500d610e40a8804b09da043c1748b50819309cc0f640c180d6004c033806b15922d2c47c4031806220a203bc0e704ea03b2035c37d0d120efc2ee85b100d60ddc1df83dd05f229cc01180c10422087440f8761103a131c041832100ed03062d8853b06ee0efc2ee80230192034426383330ba210540258105010e0302068c02d0fb503261bb83bf07ba008c2638a990666035c15b804b020a0204060cb4d09d22d1a053c0a70231029617f8100814314440ed40998a72008a009c4e70025024e241847f090e001c200408d8ebe11fc241861d000e05ba010c2370041019620382988063254c4ea402d8a6a008e0328013004600c403383830c120c8401880650026008c01680511376019c1ea81cf0f4a1652018c023005a004c2f582f914d610e45398321011a0df42638a9914be031c06b87fd020a03dc309808102ce16d40498031050e083c41c80771079024e4d7807713690236011843914d600b400987b30fb21f3c3dc83bd06fa2a643b280c706e600ee2f0853e8063094c0fc89e8805b0194009802d004618dc52480310256042c12e859500a202d404182f9062628ec04d869c80630194009802d0046019c3a5874d006223da016c023077e177401682750076001c035c3bf06ee131c54c85d101ae03441fb8963075a082a01dc0a709160c4c1d5402d80461a1c3004023805a00ec0098065076e008c4f0859500a20914086830b00f20b9c2b38167188a17d41eb833f044614ec47b402386fa008a01dc02306fa00ec290801300ca0cd201dc02306fa004c0328b4b149100b6009802300ca0df452240238026008c423806b0a6e004c016803b11f627941f6857302ce07bc082406b807600b401180650026019c52588ff13d2037c12a824504da04bc063846b144e0c1c51c403b802601945358066805b008c009884700ca004c033802314d60414124802d0a6e27a451c810d06de0edc18a828502ce290c2fa84ab0ae20c1c513402d8026008c525806500ce29ac4f28257021a041412481490fd2020401689bf04ea012c587402d8026083c11983bd146900ae2a184a101b5008e2828065002616bc033401d851e0a4417740138456008c00e837b187200ac01d83b710220a3401680c7044e004c12480930a6e0282015c03b00560fbc29b86be80770df4035814314d6089c01d85ed04fa2e62035c811051a1acc4e6401d80ca008c25e801300d6136461c8605004e072400e805106c20c5c1de8a950ace059c62285f5011a02641eb85371181026647a884107da277a046c4bd0c3a001c0c7406b802601ac028822705ee042c54a8567188a309400a406b849223d44dc893504b2057a030c25911dd00ee04680d8804708ac011403396b214945a7402380ca008c0198537007601841be89df06fa08b42258935143a26040a6805080c313c4030806b07321bd44e6406b93be210400a82450149018601d84f104b601ac030820f0132091401680c7020a0204194828681330f0c1bd84bd0e1613da035c25b13be21040868245041e260411283bd00a100ee27885950cae2732019c02300ca00cc01d806b0292093429b89b880d700ec0a485371082083c12d826f1731008e032802301820df4035802b10220a3404c406b805601ac4f340c18b2a12440288a4713c60ef4041812702ce17d42cd82971441008e032803b0b2a158c0288a470ac6008c4228301066228f404a8ab880470ef42b1802280c30df4408828d0cf6273201dc0610075029612b8275126a08645fb4099805a031c1bd83b71872026408682450a7e15ac2c780a104a602940ea883a814b0dbc2dd40a189760f0c1bd86fb09ed026625d83c306f61c4427b40238e9e161c13584bd137a0c8c204893708da008c2c68027144101ae51b83bd005a031c29f81670b6a09141bd884918722704129820f050d00ee2858115150a0f4c1e18115063e00b4408803b09760dec05287950ffa01ac20c858d088e1002011c307004502361078219122d01c61dd819080cb22e40cc8065031a02341dd8319028e0f240e18439016a0c4c03880c1048a140406e80790ace15ac62285a5025216a40e8814f045e23c43a18a190596058429580a10262129c06680c90132139206ec071011a019405a831305f222e44768a2b00c60412060c071011a019405a831305f210e40cc88b911be274c4eb89db01360a8c3014071811a019405a83130872051c45c8199031a1f3c32d865f0f721f7c3ec87890a020092032c08d1592023445c806502820664038809101e61d944138839107a091445d406583be) (ReplayFast.packedGroup 6 0x33a039c10500e6056a05dc1450aa501ce62581530812108425b82af019e05fc0be80d515ce2adc25180728167020405d84a3057202cc06ec4b517f5036e06d8ae0817702ec49e8bd6817702ec0bc8183177502ee561817715a5020605d808117fa05dc5e340db978a05e45ed40d995c22ab40568ab680e7000457280731559035660b8bef034e2d52059c0b3181e02cc06a40d7963e05ec5aa4081817605fc0bd8bba80a7014c16e4071817e01c40408bde817302cc60980b916ad03561698b5680e302fc0388181182e0b5c5aa40d197a62f7c596824f17b1033e5f28b4117fe093c5fc40c18182061a063cb7915fa06b45b640c5835a2d3a061c3e5037203a40ba40c1818205ec0c08ac281832f1c571817917b902fe6068adf03022f6205dcbdd175206145eb40b985a6303a059ca7505aa0b445a840a38a6e226204ec6a30a6e1a4204cc7f700ae225204bcaf5012e14e429b88a8812f229429a88a6812b1314204409190be216429c885c81030b5c5964079846a078203bc9110eb21c7c29a875480e32ab457282d715bd01b60b7858d09f20d2c21a406b851e0bba030c41d151100a603680ad05560b4c202802880bf1da43f7805710b501764fd8a07052a27c2028c27b09120902027c04f10f2220c12d8872809f21ec447826110e901363b1882b00b2200201ec779010a227201dc8af042a230a018cb411776067c5f2402d974a05c45c1402396822eec0d68bfe8037000c04080870f7d00565e58b59033e2fca009c0130f1e016c3de401380ae015448d40038132004c31b800302160054011801b0a6a041401689e707da01742b9402d802a000c06f804c8027006c00a80f10006004c01d809100ce131c01686f5009d00b6001803b184a09642ba858f0b2600c2001c099005a141431a801b00061acc016801501e2004c466803d11ba256c03384c7009f14142d0895d069a137c26d8530807b006c001802d0a42013a016c099005a000e00a80f10036008c00985390a6a0414124803d01de09d416c83a302120eb400187570eb20ac402f8067032a12b42ce801f00a1017e15884c712ba1674200801f89c6007a01ec53b0077041401185350a7200541ba821d01e2006c00989471382038402689e712b6094c03383c3098e0d541de83150076159c063862f007a2a340fd405d82ce2a541aa404d8046004c08282490a6a005410e80f114d6019c1aa80cb120e021c4b040318a0a00540118375043a03c400984cd01c218c42dd81fb00ce031c0e683c312ba131c235829f0b3a0a3414e800d013900b600d802d11f9005604c80230a6a0c8400a8637006100860f28408802b0054010801b00c21ec2018c01500361faa010c015009a006c3c340158036008443f80150c6e006c0188a7b0776008c010805d0536042c0828225043624ea00ac05d0042006c02f8061002a09544c8401580620df4085804d003605140118061002a0d9c1dd85a1135a020c03c82330ad613ac0e88aed0f39017e02e8021009a006c0a2802304fa02fc4e0405d8042013400d803111ba23f402e88cd01d61414072405d848a013400d8145004608445cb4021809a006c0a28031018a017407581d702ba09a41af82050eb2142c11c802080bb017402f82491696006c4c4405f9696006c01189c10f4a0d5202ec01b009a013e5a588fc809b008c29a80990062041429d801b0fd6006c3ac875700460204035827504d629ec4f383bb05fa15ac2b682ed0aae01340278a2500ba24ea026c27501ce034c067816900ee028c3f2835901fa013202ec54706a9013e073805d1876013c02f82c5016501ae124801b004627041088a7b077624344f3810d04a60892031c42b02d6162423b4031804614d404c801b0062212440a87f90492042c31b882101f220da018c0230a6a026400d853b1091006e01185350035009618980b48037006c0128637006204ac05a82f900d6165421c839f0b42132408283210216018c3d780f90fa5018e1dd802306ce0c6408580631522021c16485670ada31142e38c2505b60a543d5406387961eb43e58c2501c6253a012c06b00361654011836706320254018810b02560f0433186650f7610e412287d5016a1f443b382f906260e0c3f087db05920a8c0128071052a13f4063806308d2013c20d85c30b7e110c06a4063879604ac01184cb05f608ec3da401b803618dc190801b012a00c4085812b00d6008c21c80b505f20c4c1aa80791176159c2b58a3d13ba286c1318c4505da0d9c3ea8295022e202c41f80c706860e0c2fe846880370254018810b025601ac00d80b505f20414190806300c210e42c585a106260e0c1ae898f135226cc4d180b9012e045a030c0230422018200dc095006204ac05a82f9020a0c84031801b062626da00dc03100d6008c00d85410776278a04ac20900d6004c0688066806300b40184051898a062c28a4031818200c405d8383159201443be810d00d616541dd85a705f210e41cf877f0f061e04082829505922a54043862880a303040188095048a043428283c1079a02ec564811b0706169c02884e101d60ac4468821680a301ac05d8ac908720e7c0828023064a094402883bb044a084427788c51192231c275811c80a3008c02888cb077a084411240958062030405d8ac9070601ac01188db06ce1a942d382f90a0a))) (q (q (ReplayFast.packedGroup 6 0x27c04e80ad00061aa437480b30e46203462285f30242028a059c61d000d02b60558197013e001c34885370c3a1a8a04ec0ab032e027c07a809c815702ac07a813f013e0276013809c815704b40a240a189160b32048c149027502364e780031101020e36480030d0901d6103846880e701cc57c81af16dd01ce0d581a915fd017602e81ab03522c5202ecb07035e2e2201ac7e312ce00d2022c5f70b1e17d40b385f3188a042c06580df0c1e179c091402780ba2d2c022800300ba009c0398045000601d402e89ff004e076455c405d8156000c02e83d5014101d6055800300ea020c04680c88107000c02287c880eb02ac00187b680bb009c07d805c80e70c04502405d81560114001849113a10116013837d00ba009c03a80730a66000c50480ab139e0d8c18581c703b2011203ac533000627f402ec29700e614cc29083d50006024405b80830db217d422180ad1412017403a811f017902b605980ac816f02b4001853313fa02ce07d8026815b1484055802707aa000c37f87010326234a039c3d50a42019401380ab01f601ca055c3d500cf092c00740278a760f540018027015629ac0388067015a032c1e28064815f2684299899e815b20bc299883081570f5448780278006071c1ea8027001e091c46940278156000c0e383d5001e091c38086ff097a102419183ef08da272c2c689c70196009c13f89c48157000c0e383d501562092043c2ff010d00ee0b1803a80a30864028408980060222055c247001d028e1db809101460f5c36c80a9860e1ef2051c7bf03ba27aa050c53b11a5027e34f80030e3d0256428800311cd02461b18ad8811b05640ab80a10dfd0206040833d000d01161da80850089022610f820d0422217a02ac05500be01643f94087813614742a88085016d0156078805500bd020613b8138808f0e5c023407593fa27cc15d8a0880e71edc001876c80d71ef4001877080a303c42938213133d011e023881b1341011e0548a65118500be29381f2803b22243b782ff110d003e01781bb005e06f40aa8051003a011c061800f00c206c40dc806b00e612840828071009602145a9803f002a0bfc18583090a4a01d43628a4080eb288c512853513e10146025802f02aa003c2508051117201ce0328489003a0102035c0730459017602e806b13ea14cc4f9402980522fe2036c2ff06162802035c071052a0b9c02e402f801e1254007802f00da055c02085ef05220714035407181d204cc29a8537146901b600784a1005e06d40368061006e014445c806480db003c2378073005e117c0ab84a1059a01c403684f480e3041402980c100ea01bc038407580ea18ca039c49f001d00be45c802e80df025c001808701d100be007802f006e01bc00780610942127c62582bf083a0b340828153037e07f402980bf00e6052404b837d0006006c07280e912d60172037c00f005e00dc250806100a2054c015806581ca010e0018096808314242f2403f97862fac0cf8b4e806b1f8c586402f808606fc007849f0942041401f832500a6139c032808d006a30444b28bdb178a101c044802f00822b8201ac06f0d9e24bc1f7830905fe24a449982a505860e1401a831080df14dc144406592461e3c48e89270616301c2928c148087003c24f84a100862dc45bd8b6d16ea2ddc215840702f6018c001808d10ba14dc29c830507d216dc21e4063924601bc3c74043801e128424f803f010202340218be118322f2c60a8065061a0c24497404381222f6c5e28bed1822010c22a8407011214d4031409185c6024449986c5125e0c24494409185c614dc29c830d07d2185428b82290882152c5ee408d8c861e4429b802b0f250206491878f00de2f6c5e28bed1822010c20380890a66305422a806280df0c2c48e403f801e127c040400f801e06c401f4051811a036201fc00f037a01445f88c1b08aa0414007804b02b6024460b8b5700de06e40dd80bb012a25dc5bc812b15ca109401f80ab013e1862048cb570376128c5bc8c13015a128c0828c4b0172006c3b94051801e06f405781050096003c0ad80d5012a028c05d81bb00a2033c0c48090812b055452c8a8907e20fcc04a40af801e06ec00e804b02b6105c00781bb02aa04146258a8f037204e405184a3017202343eb87db0a6e1efa03fc36b00fd02460488b4081472ab40d38acc8123069c5f2408d811a2d4c0558b74811b02c40578afc80e703445c6407181ae2cb2007c07302ae012c204808d0842312c5448165097a003c03881b3027101c60298097000603a405c84a300e10236204807302ae012c05180b30a0a023428d809107620f0c0018923124a248448e836d0f1e0c2c1e28083019a2d5c5968b1f16a60114206814b09362d62059c0cf014701cc05980a3036617ba059c4990101028e02580db0146000c07684a5089602cc06e81eb0f7e0c344fd40a381662274051888681b7012c06d80ed8946020206dc0970006129407480b90572036c19b80ed02f22f2416a8b1e81db2b9416a8aac81d7039c09e40e993fe27ec29989fc81cb1f1c3e485330f8903465d18181157d01ce0258105017601cc29d80cf94c6014a039c04b02b6041462580d100e606fc0e080e5020a02ec082897702b6312c06884090a76079410080cf02fa07dc0f88ae680e704140ad8c4b00e6039654780d502fe) (ReplayFast.packedGroup 6 0x12844b280d10039008e0828023003600943b78085110d009608280070046006c0da8011008a00f2008c1050c6e1f0c0448010804706d4082815b094225940e08015037e001c01f852500460a0c0084023864a007e3e489ff01b60bfc1878a04801f2d945918b2f16c603240bd854880170f940004007800e1284000800f04ea03bc310846d08de007c158809e800f0414003815b001606cc0da8022801f127c08280b5028a003c01a80c3036606c4100827900c6000c12181d710ad008e23e80ea80330d341ac82bd0861005e17f830b00da28fc29a8a40801b031c00681af03562c82006c0c51785002e0a2802c800f05240164001820a00040ac8155003200340a981571172001c55d808301122ad40ad807f0dce07d424f8a4e800f023c008400191720094003802b0002012c2508105001606d40d9850b020a014c08a80a7022201f403b400b8022014c01380be8003001c23784a1093e00040018025020a012c0248017189601840b282bf0016035417081bf006e008c1218b4117f600a45b94023811a215c21d887c802f00440d98bf7168606a45de401180ae00c2003c025000e00441918b26802310240128001000e04142108a890006004402e83c108720114051802f0ef202640264011820a019c023853b0085001e082804b0045000600b8025020a001c00083c108720024009804b155600ec00d8058800314ec082806f093e1284237846d0096000454480110082066c0d981b50221000600082bf189601040d981b501220d3c1964001800202a4038406f820a017602581490175001e00b8025020a0174244800701420f04025804680bb041402e84a100a702d4029405d8096050405d4047828a02ea00bc105004a019c00b80471696014c01381b50661014e025814500de2c2a023c025001e041402580c100a605140498073173a06cc01580471731014e29d805c804f09bc4ab4017820a012c01280670076005c020832302ca2a2406980ff028a039c06580bf187602c406c80270181010602b800e802f0284082802500ce06cc0da81b1005e127c00b850b022214640a2804100a5005e236846f093e06c40da81b3036e066c005801702ca01e428c808b015a02f41a98351086901e6289807903d1019e1c183c10b4e012c01dc4a1013a00be011851b081210840b2850b00161182012c8b9005e0224012878f124a019c1c183c10b4e189448e831300762164052891e80cf041449180b90a66249c24480070bde06cc213402591720224017837d015e085450487c7111a019c1e08625004a27f447280a51405019e44683bb0f8e0c6450680cd06c623940858067139e2d2c50889fd059e099418583da815f22e4044802f10ea033c4ce8067015e2d2c4c640cf90ea1ea41e08625004a265c46180a5133102e60a280cf1245000600480130001027605c809d034e06bc5f2409d9666069404e40b997d22d240d18bfe812f1d8c001875c80bb009c04b405780ae068c05c403f807e2cdc0ce8b20802b005402e81a3033a2ca2070c4e306b610d202bc0571681037659481ab16b1031e5e68b5f0352302204ecbff034e2d02026c04d15a5024e5cb8b9103462c2a03fc07f012606a40d180b902fe2e9a049c0570126027205dcb9d00e72e5c0d78b0a806f2f9c5fe81a3033a2d1c01b8bbe804701cc01140b9975e2ccc0d48be481572da460d81a917a1021e57d8af9033a2bf203bc3c102da169a039c077169206a45e040579666067458e404f80e6031a024c5c1009d011621c8045017202ea022c5350006011444986930155011629a8003008a08ac44d40458a6a0114001822b1146054402b87f500922b244278025113e021c082405786ca0a5418c85350006011418483c900ae037443b84d101c2083c1a2889f0626301206ec04500ae03c414a800915be2b04140814104ea2ba2022c00301ba0e0431e83c1008a12cc25c84d700d1037e20e84170949037629a80030eed01a605980690a350126001825d04ae213c024808c80ab27b4001889080a3004c0018054805f07cc044802f00a220ba058cb4117f602c4569404d95b6069456540138026013206dc9ff061227d206cc887110a1dbc484885880b31dbc443888510b2016418d40d78626122c0da80d081ab2d0c56a8c03026a3002068c2f505e60d2c48240cf804e2162066c88d004e2832065c7c5004e1dba064c96503662d72061cba1162606a45c240a983c60c2c054405384f2014a060c87f0ad2222a05fc50b022a2b7411f40bd80f6072a05dc4c7040502e620f84c314bd029605286e0816f0b84160404183ce108454480fe800f001c02040b3800e062a056c007098902ae00384be8147001c28140a1800e0d02034c00700d1027e0038400813b05fc58b4093830a05ec595407f80fe061416f407f975205fc5dd4077835606bc58e405d976e06a459e402d80ba00b2022c0070812104c1e083810b45001e003829107fa0ffc1fa809d00ee15fc04985050bde167c128809f008a000c01386e90e2e1c5435480e300fd011602286a10a721a4203bc077013b001c18980a080ef01dc022c045025a027a022c045000e187439180030d45011629b80450d52009c3484045813a0dbc14685370c96204438e87170db20114348409d813a19c40018668813b02ac0cb828d10220e2400383cf0b7a)) (q (ReplayFast.packedGroup 4 0x240008383081210840f38a8908d1002621c800900020054251800702a60f0420482b1084201a40b9800b01c209d41ef40158002001c62584a501be18442d38409016a00641a781e50b2d00460a48552801f01d40dc8102801b01c400b806480170d341a585da800f012c00380110366003c09b80b5000e00440d9800f026e008c00680d70016000c08284a1009e0114450877901360252007c105000e002c00880d7001a003c00a8141005a128406140158022008c0d9800101de14f42ea83a3022602da007c003001d004600580030046001c082815b00221254250896501a2003e02288a10ef20bfc44e400b8046001c082801d0036002c0ad8087092a128400a896501a20b8c3e089f7061210e402a400b8016003631b80008017002c0d981b7020a001c00e801b003e00cc00381b70016007c0d98105003a006c007800d0a4a02ac0d58b28801f001c005800105f206cc01181a1079a02d41e080ef0a7a17541d6807a801706c40d981b7020a007400d800b004a091c013849f0942003a013c001036606dc01389d103ae11ea012cb1f169e2cb45a98b590942128c29282e502f6249a00ec023000e04143b78887010a00940db81b301ae0074013800b111d009e0828027001a149406e80aa804f04142508b650a4a0322012c15b092a) (q (ReplayFast.packedGroup 2 0x18415f841d0002054c0408039092a0ac405982ad09c605cc005843508d2169c1538003001a0012004c009036206cc003800100420802004c00f00120004242800702a60f04158832300d1000e0288013012e01ac001805b00bd0026004800f800e041400084090842079c0f289951512003c0084009800e) (ReplayFast.packedGroup 0 0xe312c00484a1093e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18993 : (runProg 6 (evenMask 217) (s18993,get4 s18993 0) p18993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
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
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18993 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4942 u84 84) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1407 u92 92),(R Z5769 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2521 113),(R Z7741 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩,⟨⟨Z261,(R Z5145 u78 78),Z261,Z261⟩,⟨(R u64 Z1629 64),(R (R Z6260 u16 16) u94 94),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u120 (R u87 Z2817 87) 120),Z4120⟩,⟨⟨(R Z614 u92 92),(R (R Z5315 u84 84) u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z2054,(R Z6901 u16 16),Z2054,Z2054⟩,(R u45 Z3121 45),(R Z4516 u96 96)⟩,⟨⟨Z999,(R Z5494 u86 86),Z999,Z999⟩,⟨(R u107 Z2274 107),(R (R Z7297 u16 16) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3498,(R (R Z4776 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4997,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1466,Z5806,Z1466,Z1466⟩,(R u113 Z2557 113),Z3843⟩,⟨⟨(R Z323 u23 23),(R Z5177 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1784,(R Z6588 u94 94),Z1784,Z1784⟩,(R u120 (R u88 Z2882 88) 120),(R Z4180 u78 78)⟩,⟨⟨(R Z692 u16 16),(R (R Z5376 u84 84) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6938,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3211,(R Z4580 u96 96)⟩,⟨⟨Z1102,(R Z5671 u96 96),Z1102,Z1102⟩,⟨(R u109 Z2316 109),(R (R Z7364 u16 16) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3572,(R (R Z4807 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5042,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1518,Z5846,Z1518,Z1518⟩,(R Z2653 u56 56),(R Z3984 u72 72)⟩,⟨⟨(R u1 Z423 1),Z5247,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1887,(R Z6772 u16 16),Z1887,Z1887⟩,(R u90 Z2988 90),Z4252⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z5444 u86 86) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R u43 Z2216 43),(R (R Z6992 u92 92) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3322,Z4656⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z5701,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7449 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3652,(R (R Z4861 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5090 u78 78) u86 86),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1585,(R Z6065 u94 94),Z1585,Z1585⟩,(R u113 Z2725 113),(R Z4040 u72 72)⟩,⟨⟨(R u43 Z522 43),Z5267,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1969,(R Z6850 u94 94),Z1969,Z1969⟩,(R u107 Z3044 107),(R Z4366 u86 86)⟩,⟨⟨(R Z907 u26 26),(R (R Z5467 u86 86) u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2242,Z7016,Z2242,Z2242⟩,Z3436,(R Z4739 u72 72)⟩,⟨⟨Z1306,Z5740,Z1306,Z1306⟩,⟨(R Z2485 u128 128),(R Z7536 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3716,(R Z4888 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4954 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1411 u92 92),(R Z5776 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2527 49),(R Z7772 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3795⟩,⟨⟨Z269,(R (R Z5150 u78 78) u96 96),Z269,Z269⟩,⟨Z1678,(R Z6316 u94 94),Z1678,Z1678⟩,(R u120 (R u87 Z2822 87) 120),(R (R Z4132 u78 78) u86 86)⟩,⟨⟨Z618,(R (R (R Z5319 u84 84) u86 86) u102 102),Z618,Z618⟩,⟨Z2062,(R Z6919 u16 16),Z2062,Z2062⟩,(R u126 (R u109 Z3139 109) 126),Z4532⟩,⟨⟨Z1009,(R Z5502 u86 86),Z1009,Z1009⟩,⟨(R u107 Z2278 107),(R Z7303 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3506,(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5011,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1471,(R Z5817 u102 102),Z1471,Z1471⟩,(R u49 Z2587 49),Z3861⟩,⟨⟨(R Z348 u72 72),(R Z5191 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1840,(R Z6715 u16 16),Z1840,Z1840⟩,(R u113 Z2934 113),(R Z4216 u96 96)⟩,⟨⟨(R Z697 u16 16),(R Z5385 u84 84),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z2175,Z6943,Z2175,Z2175⟩,(R Z3258 u128 128),Z4600⟩,⟨⟨Z1112,(R Z5680 u102 102),Z1112,Z1112⟩,⟨(R u109 Z2325 109),(R Z7402 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3598,(R (R Z4839 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5050,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1533,Z5861,Z1533,Z1533⟩,(R u120 Z2665 120),(R Z4008 u72 72)⟩,⟨⟨Z466,Z5251,Z466,Z466⟩,⟨(R u45 Z1892 45),Z6800,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2999,(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z5451 u86 86),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨(R u107 Z2227 107),(R Z6997 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3339,Z4676⟩,⟨⟨(R u87 Z1194 87),(R Z5710 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7457 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3660,(R (R Z4867 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R Z5094 u78 78) u86 86) u102 102),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u87 Z1609 87),Z6085,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R (R Z2756 u56 56) u62 62),(R Z4052 u78 78)⟩,⟨⟨(R u107 Z547 107),Z5284,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z2020,Z6856,Z2020,Z2020⟩,(R u64 Z3063 64),(R Z4476 u96 96)⟩,⟨⟨(R Z958 u23 23),(R (R Z5473 u86 86) u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z2246 43),Z7031,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3452,(R (R (R Z4752 u72 72) u78 78) u84 84)⟩,⟨⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5751,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u49 Z2495 49),(R Z7593 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3733,(R Z4895 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4958 u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1420,(R Z5787 u96 96),Z1420,Z1420⟩,⟨(R u49 Z2531 49),(R Z7782 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3818⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R Z5158 u78 78),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6364 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2867 120),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u109 Z657 109),(R (R Z5324 u84 84) u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u120 Z2081 120),(R Z6925 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u109 Z3147 109),Z4550⟩,⟨⟨(R Z1064 u23 23),Z5658,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z2301 45),(R (R Z7322 u16 16) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3521,(R (R Z4794 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5020 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1490,(R Z5825 u102 102),Z1490,Z1490⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨Z366,(R Z5211 u86 86),Z366,Z366⟩,⟨Z1859,Z6725,Z1859,Z1859⟩,(R (R Z2972 u26 26) u62 62),Z4232⟩,⟨⟨(R Z748 u16 16),(R (R Z5396 u84 84) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2201,Z6960,Z2201,Z2201⟩,Z3263,(R Z4624 u102 102)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R Z5686 u102 102),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2329,(R Z7414 u94 94),Z2329,Z2329⟩,Z3613,(R Z4844 u72 72)⟩⟩,⟨⟨⟨Z146,(R Z5072 u78 78),Z146,Z146⟩,⟨Z1572,(R Z5991 u92 92),Z1572,Z1572⟩,(R u49 Z2688 49),(R Z4024 u72 72)⟩,⟨⟨(R u90 Z495 90),Z5257,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1955,Z6833,Z1955,Z1955⟩,(R u43 Z3018 43),(R Z4296 u84 84)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5456 u86 86) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z2232 107),(R Z7002 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3392,Z4692⟩,⟨⟨(R Z1276 u26 26),(R Z5716 u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7483,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3680,(R Z4875 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5101 u78 78) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1613 87),(R Z6136 u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2787,(R Z4084 u96 96)⟩,⟨⟨Z565,Z5295,Z565,Z565⟩,⟨Z2044,Z6869,Z2044,Z2044⟩,Z3076,Z4490⟩,⟨⟨(R u87 Z979 87),(R Z5480 u86 86),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z2250 43),(R Z7086 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3460,(R (R Z4759 u72 72) u78 78)⟩,⟨⟨Z1360,(R Z5756 u96 96),Z1360,Z1360⟩,⟨(R u113 Z2506 113),(R Z7601 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3756,(R (R Z4906 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4965 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1430,Z5799,Z1430,Z1430⟩,⟨(R u113 Z2553 113),(R Z7788 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3824⟩,⟨⟨Z305,(R (R Z5167 u78 78) u102 102),Z305,Z305⟩,⟨Z1754,Z6440,Z1754,Z1754⟩,(R u120 (R u88 Z2873 88) 120),(R Z4164 u78 78)⟩,⟨⟨(R u109 Z664 109),(R Z5360 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6933,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z4564 u96 96)⟩,⟨⟨(R u87 Z1082 87),(R Z5665 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z2310 45),(R (R Z7354 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3555,(R (R (R Z4803 u72 72) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5033 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1514 u94 94),(R Z5836 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2644,Z3962⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5215 u86 86),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1879,Z6742,Z1879,Z1879⟩,(R u126 Z2983 126),Z4242⟩,⟨⟨Z774,(R Z5409 u84 84),Z774,Z774⟩,⟨Z2205,Z6965,Z2205,Z2205⟩,(R u64 Z3283 64),(R Z4638 u102 102)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z5693,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u45 Z2334 45),(R Z7435 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3617,(R Z4856 u72 72)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5078 u78 78) u84 84) u96 96),Z160,Z160⟩,⟨Z1578,Z6032,Z1578,Z1578⟩,(R u113 Z2708 113),(R Z4032 u72 72)⟩,⟨⟨(R Z507 u78 78),Z5261,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1964,(R Z6843 u92 92),Z1964,Z1964⟩,(R u107 Z3035 107),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5463 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z2238 107),(R Z7006 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3399,Z4708⟩,⟨⟨(R u90 Z1283 90),(R Z5731 u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2476,(R Z7532 u94 94),Z2476,Z2476⟩,Z3688,(R (R Z4880 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5137 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1617,(R Z6236 u16 16),Z1617,Z1617⟩,(R (R Z2810 u23 23) u56 56),Z4100⟩,⟨⟨(R Z590 u16 16),Z5302,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z2049,Z6886,Z2049,Z2049⟩,(R (R Z3103 u92 92) u128 128),Z4504⟩,⟨⟨Z992,(R (R Z5485 u86 86) u102 102),Z992,Z992⟩,⟨(R u107 Z2270 107),(R Z7141 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3465,(R (R Z4767 u72 72) u78 78)⟩,⟨⟨Z1371,(R (R Z5762 u96 96) u102 102),Z1371,Z1371⟩,⟨(R u113 Z2511 113),(R (R Z7734 u92 92) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3761,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4947 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1408 u92 92),(R Z5771 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2524 49),(R Z7742 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3774⟩,⟨⟨Z262,(R Z5147 u78 78),Z262,Z262⟩,⟨(R u64 Z1632 64),(R Z6280 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u120 Z2818 120),(R Z4124 u78 78)⟩,⟨⟨(R Z615 u92 92),(R (R Z5316 u84 84) u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z2056,Z6910,Z2056,Z2056⟩,(R u45 Z3124 45),Z4520⟩,⟨⟨Z1003,(R Z5496 u86 86),Z1003,Z1003⟩,⟨(R u107 Z2275 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3500,(R Z4777 u72 72)⟩⟩,⟨⟨⟨Z35,Z4999,Z35,Z35⟩,⟨Z1467,Z5808,Z1467,Z1467⟩,(R u113 Z2558 113),Z3845⟩,⟨⟨(R u87 Z340 87),(R Z5180 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u43 Z1789 43),(R Z6592 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 (R u88 Z2885 88) 120),(R Z4188 u78 78)⟩,⟨⟨(R Z693 u16 16),(R (R Z5377 u84 84) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6940,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3213 64),(R Z4588 u96 96)⟩,⟨⟨Z1103,Z5673,Z1103,Z1103⟩,⟨(R u109 Z2317 109),(R (R Z7365 u16 16) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575,(R (R Z4808 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5044,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1521,Z5851,Z1521,Z1521⟩,(R Z2654 u56 56),(R (R Z3986 u72 72) u84 84)⟩,⟨⟨(R u65 Z437 65),(R Z5248 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1888,(R Z6784 u94 94),Z1888,Z1888⟩,(R u126 Z2989 126),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5446 u86 86) u102 102),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u43 Z2223 43),(R Z6993 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3325,Z4663⟩,⟨⟨(R u87 Z1186 87),Z5706,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7453 u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3653,(R (R Z4862 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5091 u78 78) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1588,(R Z6068 u94 94),Z1588,Z1588⟩,(R u113 Z2726 113),(R Z4045 u72 72)⟩,⟨⟨(R u43 Z531 43),(R Z5271 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2006,(R Z6851 u94 94),Z2006,Z2006⟩,(R u107 Z3045 107),(R Z4368 u86 86)⟩,⟨⟨(R Z908 u26 26),(R (R Z5468 u86 86) u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u43 Z2243 43),Z7022,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3437,(R (R Z4741 u72 72) u96 96)⟩,⟨⟨(R u90 Z1341 90),Z5742,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2486 u128 128),(R Z7579 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3719,(R Z4889 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4955 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1412,(R Z5778 u96 96),Z1412,Z1412⟩,⟨(R u49 Z2528 49),(R Z7776 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3800⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z5152 u78 78) u96 96),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6320,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 (R u87 Z2823 87) 120),(R Z4142 u78 78)⟩,⟨⟨(R u45 Z622 45),(R (R Z5320 u84 84) u86 86),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2064,(R (R Z6922 u16 16) u92 92),Z2064,Z2064⟩,(R u126 (R u109 Z3141 109) 126),Z4534⟩,⟨⟨(R Z1015 u24 24),(R Z5507 u86 86),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u45 Z2298 45),(R (R Z7310 u16 16) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3510,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5012 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1473,(R Z5820 u102 102),Z1473,Z1473⟩,(R u49 Z2588 49),Z3863⟩,⟨⟨Z354,(R (R Z5193 u84 84) u86 86),Z354,Z354⟩,⟨Z1849,(R Z6721 u92 92),Z1849,Z1849⟩,Z2942,Z4220⟩,⟨⟨Z724,(R Z5389 u84 84),Z724,Z724⟩,⟨Z2176,(R Z6949 u92 92),Z2176,Z2176⟩,(R Z3260 u128 128),Z4604⟩,⟨⟨Z1113,(R Z5681 u102 102),Z1113,Z1113⟩,⟨(R u109 Z2326 109),Z7406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3601,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5055,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1540 u26 26),Z5867,(R Z1540 u26 26),(R Z1540 u26 26)⟩,(R u120 Z2671 120),(R (R Z4012 u72 72) u96 96)⟩,⟨⟨Z472,Z5252,Z472,Z472⟩,⟨(R u45 Z1899 45),(R Z6808 u92 92),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u43 Z3005 43),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5453 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z2228 107),(R Z6998 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3375,Z4682⟩,⟨⟨(R u87 Z1200 87),(R Z5711 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7458 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3671,(R (R Z4868 u72 72) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5095 u78 78) u86 86),Z194,Z194⟩,⟨Z1610,Z6088,Z1610,Z1610⟩,(R Z2757 u56 56),Z4056⟩,⟨⟨(R u107 Z548 107),(R Z5286 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z2021,Z6857,Z2021,Z2021⟩,(R u64 Z3065 64),Z4480⟩,⟨⟨(R Z959 u23 23),(R Z5474 u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z2247 43),(R Z7062 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3454,(R (R (R Z4753 u72 72) u78 78) u86 86)⟩,⟨⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z5753 u96 96) u102 102),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u49 Z2496 49),(R Z7597 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3735,(R Z4897 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4960 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1421,(R Z5790 u102 102),Z1421,Z1421⟩,⟨(R u113 Z2549 113),(R Z7783 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3820⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R Z5162 u78 78),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1731,Z6372,Z1731,Z1731⟩,(R u120 Z2869 120),(R Z4154 u78 78)⟩,⟨⟨(R u109 Z659 109),(R (R Z5326 u84 84) u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u120 Z2083 120),(R Z6926 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u126 Z3189 126),Z4552⟩,⟨⟨(R Z1065 u23 23),Z5660,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z2306 45),(R (R Z7323 u16 16) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3522,(R (R Z4798 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5028,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1492,(R Z5827 u102 102),Z1492,Z1492⟩,(R u113 Z2605 113),Z3880⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5212 u86 86) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1862,Z6726,Z1862,Z1862⟩,(R u126 Z2973 126),Z4234⟩,⟨⟨(R Z749 u16 16),(R Z5398 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2202,(R Z6961 u92 92),Z2202,Z2202⟩,(R u64 Z3270 64),(R Z4626 u102 102)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z5687,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u45 Z2330 45),Z7417,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3614,(R Z4846 u72 72)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5073 u78 78) u84 84) u86 86),Z152,Z152⟩,⟨Z1573,Z6000,Z1573,Z1573⟩,(R u49 Z2693 49),(R Z4026 u72 72)⟩,⟨⟨(R u90 Z499 90),(R Z5258 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1956,(R (R Z6839 u92 92) u94 94),Z1956,Z1956⟩,(R u107 Z3028 107),(R (R Z4329 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5457 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z2233 107),(R Z7003 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3393,Z4698⟩,⟨⟨(R Z1278 u26 26),Z5722,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7492 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3682,(R (R Z4876 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5127 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1614,Z6140,Z1614,Z1614⟩,Z2801,Z4088⟩,⟨⟨(R Z586 u16 16),Z5297,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z2046,Z6870,Z2046,Z2046⟩,(R Z3099 u128 128),Z4492⟩,⟨⟨(R u87 Z980 87),(R (R Z5481 u86 86) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z2251 43),(R (R Z7128 u92 92) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3462,(R (R (R Z4760 u72 72) u78 78) u102 102)⟩,⟨⟨Z1361,(R Z5758 u96 96),Z1361,Z1361⟩,⟨(R u113 Z2507 113),(R Z7602 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3758,(R Z4912 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4992 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1431,Z5801,Z1431,Z1431⟩,⟨(R u113 Z2554 113),(R Z7791 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3825⟩,⟨⟨Z309,(R (R Z5169 u78 78) u102 102),Z309,Z309⟩,⟨(R Z1778 u102 102),(R Z6540 u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u120 (R u88 Z2876 88) 120),(R Z4166 u78 78)⟩,⟨⟨(R Z665 u78 78),(R (R Z5373 u84 84) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6935,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z4566 u96 96)⟩,⟨⟨(R Z1093 u86 86),(R Z5666 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u45 Z2312 45),(R (R Z7357 u16 16) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3557,(R (R Z4804 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5035 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1515 u94 94),Z5840,(R Z1515 u94 94),(R Z1515 u94 94)⟩,Z2648,(R Z3976 u72 72)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5217 u86 86),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1884,Z6758,Z1884,Z1884⟩,(R u126 Z2984 126),Z4243⟩,⟨⟨Z775,(R Z5411 u84 84),Z775,Z775⟩,⟨Z2206,Z6967,Z2206,Z2206⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z4640 u102 102)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z5695,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u45 Z2336 45),(R (R Z7444 u92 92) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3618,(R Z4858 u72 72)⟩⟩,⟨⟨⟨Z161,(R (R Z5079 u78 78) u84 84),Z161,Z161⟩,⟨Z1579,(R Z6037 u16 16),Z1579,Z1579⟩,(R u113 Z2712 113),(R Z4037 u72 72)⟩,⟨⟨Z512,Z5262,Z512,Z512⟩,⟨Z1965,(R Z6844 u92 92),Z1965,Z1965⟩,(R u107 Z3037 107),(R Z4350 u86 86)⟩,⟨⟨Z883,(R (R Z5464 u86 86) u96 96),Z883,Z883⟩,⟨(R u107 Z2239 107),Z7009,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3432,Z4728⟩,⟨⟨(R u90 Z1284 90),Z5735,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2479,(R Z7533 u94 94),Z2479,Z2479⟩,Z3708,(R (R Z4882 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5138 u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1618 87),(R Z6240 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R (R Z2811 u23 23) u56 56),Z4102⟩,⟨⟨(R Z591 u16 16),Z5304,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z2050,Z6888,Z2050,Z2050⟩,(R (R Z3104 u92 92) u128 128),Z4510⟩,⟨⟨Z993,(R (R Z5487 u86 86) u102 102),Z993,Z993⟩,⟨(R u107 Z2271 107),(R Z7142 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3467,(R (R Z4769 u72 72) u86 86)⟩,⟨⟨Z1383,(R (R Z5763 u96 96) u102 102),Z1383,Z1383⟩,⟨(R u113 Z2513 113),(R (R Z7735 u92 92) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3762,Z4934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4949 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1409 u92 92),(R Z5773 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2525 49),(R Z7748 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3793⟩,⟨⟨Z263,(R (R Z5148 u78 78) u96 96),Z263,Z263⟩,⟨(R u64 Z1638 64),Z6296,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u120 (R u87 Z2820 87) 120),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5317 u84 84) u86 86) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z2058,Z6911,Z2058,Z2058⟩,(R u126 (R u109 Z3134 109) 126),(R Z4524 u102 102)⟩,⟨⟨Z1004,(R Z5498 u86 86),Z1004,Z1004⟩,⟨(R u107 Z2276 107),(R Z7301 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3501,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5002 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1468,Z5810,Z1468,Z1468⟩,(R u49 Z2576 49),Z3854⟩,⟨⟨(R u87 Z343 87),(R Z5184 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u107 Z1815 107),Z6612,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R u120 Z2887 120) u128 128),Z4210⟩,⟨⟨(R Z694 u16 16),(R (R Z5379 u84 84) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6941,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3220 64),(R Z4592 u102 102)⟩,⟨⟨Z1104,Z5674,Z1104,Z1104⟩,⟨(R u109 Z2320 109),(R (R Z7366 u16 16) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3589,(R (R Z4810 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5046,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1522,Z5854,Z1522,Z1522⟩,(R u120 Z2659 120),(R (R Z3992 u72 72) u86 86)⟩,⟨⟨Z455,Z5249,Z455,Z455⟩,⟨Z1889,Z6787,Z1889,Z1889⟩,(R u126 (R u90 Z2990 90) 126),(R (R Z4256 u84 84) u86 86)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z5447 u86 86),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R u43 Z2225 43),(R Z6995 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3327,Z4664⟩,⟨⟨(R u87 Z1188 87),(R Z5708 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7455 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3654,(R (R Z4863 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5092 u78 78) u86 86) u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1591,Z6072,Z1591,Z1591⟩,Z2731,(R Z4047 u72 72)⟩,⟨⟨(R u107 Z542 107),(R Z5274 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z2017,(R Z6852 u94 94),Z2017,Z2017⟩,Z3047,Z4472⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5470 u86 86) u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u43 Z2244 43),Z7024,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3439,(R Z4748 u72 72)⟩,⟨⟨(R u90 Z1342 90),Z5744,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u49 Z2490 49),(R (R Z7588 u92 92) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3721,(R Z4891 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4956 u86 86) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1418,(R Z5780 u96 96),Z1418,Z1418⟩,⟨(R u49 Z2529 49),(R Z7777 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3810⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z5154 u78 78) u96 96),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6332,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u87 Z2828 87),(R Z4144 u78 78)⟩,⟨⟨(R u45 Z628 45),(R (R Z5321 u84 84) u86 86),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2067,(R (R Z6923 u16 16) u94 94),Z2067,Z2067⟩,(R u109 Z3143 109),Z4536⟩,⟨⟨Z1042,(R Z5653 u96 96),Z1042,Z1042⟩,⟨(R u45 Z2299 45),(R (R Z7311 u16 16) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3517,(R (R (R Z4784 u72 72) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5015 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1477,(R Z5822 u102 102),Z1477,Z1477⟩,(R u49 Z2591 49),Z3866⟩,⟨⟨Z357,(R Z5196 u84 84),Z357,Z357⟩,⟨Z1850,(R Z6722 u94 94),Z1850,Z1850⟩,Z2946,(R Z4224 u102 102)⟩,⟨⟨(R Z746 u16 16),(R (R Z5391 u84 84) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2177,(R Z6950 u94 94),Z2177,Z2177⟩,(R Z3261 u128 128),Z4612⟩,⟨⟨Z1114,(R Z5682 u102 102),Z1114,Z1114⟩,⟨(R u109 Z2327 109),Z7412,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3608,(R (R Z4841 u72 72) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z5058 u78 78) u86 86),Z139,Z139⟩,⟨(R (R Z1541 u26 26) u62 62),Z5953,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,(R Z2678 u84 84),(R Z4016 u72 72)⟩,⟨⟨Z477,Z5253,Z477,Z477⟩,⟨(R Z1939 u102 102),(R Z6809 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u43 Z3009 43),(R Z4280 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5454 u86 86) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z2229 107),(R Z6999 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3388,Z4684⟩,⟨⟨Z1254,(R Z5712 u96 96),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7464,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3672,(R Z4870 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5097 u78 78) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1611,(R Z6108 u16 16),Z1611,Z1611⟩,(R u126 (R u120 Z2762 120) 126),Z4076⟩,⟨⟨(R u107 Z551 107),(R Z5289 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2032,Z6863,Z2032,Z2032⟩,Z3067,(R Z4484 u102 102)⟩,⟨⟨Z960,(R Z5476 u86 86),Z960,Z960⟩,⟨(R u43 Z2248 43),(R Z7073 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3455,(R (R Z4757 u72 72) u78 78)⟩,⟨⟨(R (R u90 Z1357 90) u92 92),(R Z5754 u96 96),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u49 Z2499 49),(R Z7599 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3737,(R Z4902 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4961 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1422,(R Z5791 u102 102),Z1422,Z1422⟩,⟨(R u113 Z2551 113),(R Z7784 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3821⟩,⟨⟨Z300,(R Z5164 u78 78),Z300,Z300⟩,⟨Z1742,Z6384,Z1742,Z1742⟩,(R u120 (R u88 Z2870 88) 120),(R Z4156 u78 78)⟩,⟨⟨(R u109 Z660 109),(R (R Z5353 u84 84) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u120 Z2092 120),(R Z6928 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R (R u126 Z3205 126) u128 128),(R Z4556 u96 96)⟩,⟨⟨Z1067,Z5662,Z1067,Z1067⟩,⟨(R u45 Z2308 45),(R Z7328 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3524,(R (R Z4801 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5030 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1510,(R Z5829 u102 102),Z1510,Z1510⟩,Z2626,Z3881⟩,⟨⟨(R Z375 u16 16),(R Z5213 u86 86),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1863,Z6728,Z1863,Z1863⟩,(R u90 Z2976 90),Z4236⟩,⟨⟨Z750,(R Z5403 u84 84),Z750,Z750⟩,⟨Z2203,(R Z6962 u94 94),Z2203,Z2203⟩,(R u64 Z3271 64),(R Z4628 u102 102)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z5690,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u45 Z2331 45),Z7419,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3615,(R Z4848 u72 72)⟩⟩,⟨⟨⟨Z158,(R (R Z5076 u78 78) u84 84),Z158,Z158⟩,⟨Z1575,Z6006,Z1575,Z1575⟩,(R u49 Z2694 49),(R Z4028 u72 72)⟩,⟨⟨(R u90 Z501 90),Z5259,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1959,(R Z6840 u92 92),Z1959,Z1959⟩,(R u107 Z3031 107),(R (R Z4330 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5459 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z2236 107),(R Z7004 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3394,Z4700⟩,⟨⟨(R Z1279 u26 26),Z5724,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2435,Z7496,Z2435,Z2435⟩,Z3683,(R (R Z4877 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5128 u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1615 87),Z6156,(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2804,(R Z4092 u102 102)⟩,⟨⟨(R Z587 u16 16),Z5298,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z2047,Z6871,Z2047,Z2047⟩,(R (R Z3100 u92 92) u128 128),Z4494⟩,⟨⟨(R Z986 u84 84),(R (R Z5482 u86 86) u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u43 Z2252 43),(R Z7139 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3463,(R (R Z4762 u72 72) u78 78)⟩,⟨⟨Z1362,(R Z5760 u96 96),Z1362,Z1362⟩,⟨(R u113 Z2509 113),Z7608,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759,(R Z4918 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4994 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1432,Z5802,Z1432,Z1432⟩,(R u113 Z2555 113),Z3830⟩,⟨⟨Z318,(R (R Z5171 u78 78) u102 102),Z318,Z318⟩,⟨(R Z1780 u102 102),(R Z6552 u92 92),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u120 Z2878 120),(R Z4168 u78 78)⟩,⟨⟨Z677,(R (R (R Z5374 u84 84) u96 96) u102 102),Z677,Z677⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6936 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u126 (R Z3209 u94 94) 126),(R Z4568 u96 96)⟩,⟨⟨Z1100,(R Z5667 u96 96),Z1100,Z1100⟩,⟨(R u109 Z2314 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3559,(R (R (R Z4805 u72 72) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5039,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1516 u94 94),Z5842,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R Z2650 u56 56),(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u1 Z408 1),(R Z5219 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1885,(R (R Z6769 u16 16) u92 92),Z1885,Z1885⟩,(R u126 (R u90 Z2985 90) 126),Z4244⟩,⟨⟨Z776,(R Z5416 u84 84),Z776,Z776⟩,⟨(R u43 Z2212 43),Z6968,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3318,(R Z4648 u102 102)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z5697,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u45 Z2338 45),(R Z7445 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620,(R (R Z4859 u72 72) u96 96)⟩⟩,⟨⟨⟨Z176,(R (R Z5083 u78 78) u84 84),Z176,Z176⟩,⟨Z1582,(R Z6040 u16 16),Z1582,Z1582⟩,(R u113 Z2713 113),(R Z4038 u72 72)⟩,⟨⟨(R u43 Z516 43),Z5263,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1966,(R Z6845 u92 92),Z1966,Z1966⟩,(R u107 Z3041 107),(R Z4352 u86 86)⟩,⟨⟨(R Z904 u26 26),(R (R (R Z5465 u86 86) u96 96) u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z2240 107),Z7010,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3433,(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R u90 Z1286 90),Z5737,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2482 u128 128),(R Z7534 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3710,(R Z4883 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5139 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1621 u96 96),(R Z6244 u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R (R Z2812 u23 23) u56 56),Z4104⟩,⟨⟨Z602,Z5306,Z602,Z602⟩,⟨Z2051,(R Z6892 u94 94),Z2051,Z2051⟩,Z3105,Z4512⟩,⟨⟨Z997,(R Z5491 u86 86),Z997,Z997⟩,⟨(R u107 Z2272 107),(R Z7293 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3488,(R Z4773 u72 72)⟩,⟨⟨Z1384,(R (R Z5765 u96 96) u102 102),Z1384,Z1384⟩,⟨(R u113 Z2518 113),(R (R Z7736 u92 92) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763,(R (R Z4937 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4951 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1410 u92 92),(R Z5774 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2526 49),(R Z7770 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3794⟩,⟨⟨Z267,(R (R (R Z5149 u78 78) u96 96) u102 102),Z267,Z267⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6312 u92 92),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u120 Z2821 120),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R Z617 u92 92),(R (R Z5318 u84 84) u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z2060,(R Z6917 u16 16),Z2060,Z2060⟩,(R u126 (R u109 Z3137 109) 126),Z4528⟩,⟨⟨Z1005,(R Z5500 u86 86),Z1005,Z1005⟩,⟨(R u107 Z2277 107),(R Z7302 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3503,(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5009,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1470,Z5815,Z1470,Z1470⟩,(R u49 Z2579 49),Z3860⟩,⟨⟨(R u87 Z346 87),(R Z5186 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u107 Z1827 107),Z6616,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2902 49),Z4212⟩,⟨⟨(R Z695 u16 16),(R (R Z5381 u84 84) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2155,Z6942,Z2155,Z2155⟩,Z3237,Z4596⟩,⟨⟨Z1105,Z5679,Z1105,Z1105⟩,⟨(R u109 Z2321 109),Z7398,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596,(R (R Z4812 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1527,Z5856,Z1527,Z1527⟩,Z2662,(R Z4004 u72 72)⟩,⟨⟨Z459,(R Z5250 u102 102),Z459,Z459⟩,⟨Z1890,(R Z6797 u94 94),Z1890,Z1890⟩,(R u126 (R u90 Z2991 90) 126),(R Z4268 u84 84)⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z5449 u86 86),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨(R u107 Z2226 107),(R Z6996 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3328,Z4672⟩,⟨⟨(R u87 Z1190 87),(R (R Z5709 u96 96) u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7456 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3656,(R (R Z4865 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5093 u78 78) u86 86),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1594 u23 23),Z6073,(R Z1594 u23 23),(R Z1594 u23 23)⟩,Z2734,(R Z4048 u72 72)⟩,⟨⟨(R u107 Z545 107),(R Z5276 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z2018,(R Z6853 u94 94),Z2018,Z2018⟩,Z3052,(R Z4474 u96 96)⟩,⟨⟨(R Z957 u23 23),(R (R Z5472 u86 86) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z2245 43),Z7027,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3451,(R Z4750 u72 72)⟩,⟨⟨(R u90 Z1353 90),Z5746,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u49 Z2491 49),(R Z7592 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3724,(R Z4893 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4957 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1419,(R Z5782 u96 96),Z1419,Z1419⟩,⟨(R u49 Z2530 49),(R Z7778 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3814⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z5156 u78 78) u96 96),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6336,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u87 Z2833 87),(R Z4148 u78 78)⟩,⟨⟨(R u45 Z634 45),(R (R Z5322 u84 84) u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2080,(R Z6924 u16 16),Z2080,Z2080⟩,(R u109 Z3145 109),Z4544⟩,⟨⟨(R Z1063 u23 23),Z5656,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 Z2300 45),(R Z7315 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3519,(R (R (R Z4789 u72 72) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5018 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1489,(R Z5823 u102 102),Z1489,Z1489⟩,(R u113 Z2602 113),Z3868⟩,⟨⟨Z360,(R (R Z5198 u84 84) u96 96),Z360,Z360⟩,⟨Z1858,Z6724,Z1858,Z1858⟩,(R (R Z2968 u26 26) u62 62),Z4228⟩,⟨⟨(R Z747 u16 16),(R (R Z5392 u84 84) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2178,Z6953,Z2178,Z2178⟩,(R Z3262 u128 128),Z4620⟩,⟨⟨Z1115,(R Z5684 u102 102),Z1115,Z1115⟩,⟨(R u109 Z2328 109),(R Z7413 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3609,(R Z4842 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5070 u78 78),Z141,Z141⟩,⟨(R (R Z1542 u26 26) u62 62),(R Z5989 u92 92),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,(R u49 Z2682 49),(R (R Z4020 u72 72) u102 102)⟩,⟨⟨(R u90 Z488 90),Z5255,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1950,Z6812,Z1950,Z1950⟩,(R u43 Z3016 43),(R Z4294 u84 84)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5455 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z2230 107),(R Z7001 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3390,Z4690⟩,⟨⟨(R Z1275 u26 26),(R Z5714 u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7479,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3675,(R Z4873 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5099 u78 78) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1612 87),Z6112,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u126 (R u120 Z2771 120) 126),Z4080⟩,⟨⟨(R u107 Z557 107),(R Z5291 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z2043,Z6864,Z2043,Z2043⟩,(R u64 Z3070 64),Z4488⟩,⟨⟨(R Z962 u23 23),(R Z5478 u86 86),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u43 Z2249 43),Z7078,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3458,(R (R (R Z4758 u72 72) u78 78) u96 96)⟩,⟨⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5755 u96 96),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(R Z7600 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3741,(R (R Z4905 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4963 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1423,(R Z5795 u102 102),Z1423,Z1423⟩,⟨(R u113 Z2552 113),(R Z7787 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3823⟩,⟨⟨Z304,(R (R Z5166 u78 78) u102 102),Z304,Z304⟩,⟨Z1748,Z6420,Z1748,Z1748⟩,(R u120 Z2872 120),(R (R Z4160 u78 78) u102 102)⟩,⟨⟨(R u109 Z663 109),(R Z5358 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6932,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R Z4560 u96 96) u102 102)⟩,⟨⟨(R Z1068 u23 23),(R (R Z5664 u96 96) u102 102),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z2309 45),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3553,(R (R Z4802 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5031 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1513 u94 94),(R Z5831 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,Z2628,Z3890⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5214 u86 86) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1875,(R Z6739 u94 94),Z1875,Z1875⟩,(R u126 (R u90 Z2979 90) 126),Z4241⟩,⟨⟨Z773,(R Z5407 u84 84),Z773,Z773⟩,⟨Z2204,Z6963,Z2204,Z2204⟩,(R u64 Z3274 64),(R Z4632 u102 102)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z5692,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u45 Z2333 45),Z7420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3616,(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z5077 u78 78) u84 84),Z159,Z159⟩,⟨Z1576,Z6008,Z1576,Z1576⟩,(R u49 Z2700 49),(R Z4030 u72 72)⟩,⟨⟨(R u90 Z505 90),(R Z5260 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1962,(R Z6842 u92 92),Z1962,Z1962⟩,(R u107 Z3033 107),(R (R Z4331 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5461 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z2237 107),(R Z7005 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3395,Z4706⟩,⟨⟨(R u90 Z1281 90),(R Z5729 u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2457 u16 16),(R (R Z7522 u92 92) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3684,(R (R Z4878 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5135 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1616 87),Z6160,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R (R Z2809 u23 23) u56 56),Z4096⟩,⟨⟨(R Z588 u16 16),Z5300,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z2048,Z6872,Z2048,Z2048⟩,(R (R Z3101 u92 92) u128 128),Z4496⟩,⟨⟨Z991,(R (R Z5483 u86 86) u102 102),Z991,Z991⟩,⟨(R u107 Z2269 107),(R Z7140 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3464,(R (R Z4765 u72 72) u78 78)⟩,⟨⟨Z1365,(R (R Z5761 u96 96) u102 102),Z1365,Z1365⟩,⟨(R u113 Z2510 113),(R (R Z7733 u92 92) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3760,(R Z4920 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4995,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1433,Z5804,Z1433,Z1433⟩,(R u113 Z2556 113),Z3842⟩,⟨⟨(R Z321 u23 23),(R Z5175 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1782 u102 102),(R Z6572 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u120 (R u88 Z2879 88) 120),(R Z4172 u78 78)⟩,⟨⟨Z688,(R (R Z5375 u84 84) u96 96),Z688,Z688⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6937 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4572 u96 96)⟩,⟨⟨Z1101,(R Z5669 u96 96),Z1101,Z1101⟩,⟨(R u109 Z2315 109),(R (R Z7362 u16 16) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3560,(R (R Z4806 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5041,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1517 u94 94),Z5844,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2651 u56 56),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u1 Z414 1),(R Z5221 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1886,(R (R Z6770 u16 16) u94 94),Z1886,Z1886⟩,(R u90 Z2987 90),Z4250⟩,⟨⟨Z810,(R Z5443 u86 86),Z810,Z810⟩,⟨(R u43 Z2214 43),(R Z6983 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3320,Z4652⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z5699,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 Z2356 109),(R Z7448 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635,(R (R (R Z4860 u72 72) u96 96) u102 102)⟩⟩,⟨⟨⟨Z182,(R (R Z5085 u78 78) u84 84),Z182,Z182⟩,⟨Z1584,Z6044,Z1584,Z1584⟩,(R u113 Z2714 113),(R Z4039 u72 72)⟩,⟨⟨(R u43 Z519 43),Z5265,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1967,(R Z6849 u94 94),Z1967,Z1967⟩,(R u107 Z3042 107),(R Z4360 u86 86)⟩,⟨⟨(R Z905 u26 26),(R (R Z5466 u86 86) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z2241 107),Z7012,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3434,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨(R u90 Z1287 90),Z5738,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2484 u128 128),(R Z7535 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3712,(R Z4886 u72 72)⟩⟩,⟨⟨⟨Z256,(R Z5143 u78 78),Z256,Z256⟩,⟨Z1626,(R (R Z6256 u16 16) u92 92),Z1626,Z1626⟩,(R u120 Z2815 120),Z4112⟩,⟨⟨(R Z612 u92 92),Z5311,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z2053,Z6897,Z2053,Z2053⟩,(R u45 Z3119 45),(R Z4514 u96 96)⟩,⟨⟨Z998,(R Z5493 u86 86),Z998,Z998⟩,⟨(R u107 Z2273 107),(R Z7294 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3491,(R Z4775 u72 72)⟩,⟨⟨Z1385,(R (R Z5767 u96 96) u102 102),Z1385,Z1385⟩,⟨(R u113 Z2520 113),(R (R Z7737 u92 92) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3764,(R Z4940 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18993 ok18993)
