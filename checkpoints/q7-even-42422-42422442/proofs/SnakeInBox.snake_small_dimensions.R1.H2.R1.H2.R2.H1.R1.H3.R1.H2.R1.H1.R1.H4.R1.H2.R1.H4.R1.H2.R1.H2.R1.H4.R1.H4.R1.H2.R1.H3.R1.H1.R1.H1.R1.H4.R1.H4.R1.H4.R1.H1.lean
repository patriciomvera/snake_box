import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s41848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 1062963872007028816) (lf 57349)) (node (lf 119307817394325) (lf 10939760704) (lf 119307817394325) (lf 119307817394325)) (node (lf 1405158271937314840) (lf 900819985864589366) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1777815) (lf 6494001586253917896712) (lf 1777815) (lf 1777815))) (node (node (lf 9740205143286557491204) (lf 3473729) (lf 8560172049193664806954) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 927825091356753944) (lf 12148121765) (lf 12148121765)) (node (lf 35738356228145) (lf 927853680941187148) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 936836692819181580) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3342709) (lf 8707908145663846449220) (lf 1171471)) (node (lf 97318390292645) (lf 927840484519739420) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 1071972719723921428) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 855771899660582926) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 13087146012) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 900806791725056030) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 134154579509304) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781798452) (lf 936830091722686484) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1335435) (lf 3359007) (lf 8560081973902582349860) (lf 1335435)) (node (lf 3959644179) (lf 711647907975233552) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078618) (lf 927843783054721082) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 7674638242969750470664) (lf 14564270233) (lf 14564270233))) (node (node (lf 13490135177) (lf 3408207) (lf 1062946276330897456) (lf 13490135177)) (node (lf 11879637157) (lf 7379517368183718068248) (lf 11879637157) (lf 11879637157)) (node (lf 125907840344261) (lf 950356287525617672) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 7674593209172499939340) (lf 7315726437) (lf 7315726437))) (node (node (lf 711647915559436422) (lf 89619861864464) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288686631) (lf 918836583665713180) (lf 3288686631) (lf 3288686631)) (node (lf 1679437) (lf 134154579869812) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 8560036925811680657422) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83417800140907063963435012) (lf 89620801880094) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7852171315) (lf 810742495222071340) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395977) (lf 1099008065611399276) (lf 53331750395977) (lf 53331750395977)) (node (lf 16376463576) (lf 1062939682751217700) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 8707745998485074772004) (lf 9463472261)) (node (lf 88521357615247) (lf 774698309066784784) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389140533) (lf 918844280247222336) (lf 8389140533) (lf 8389140533)) (node (lf 2056395) (lf 7674728314962298044424) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3408225) (lf 9003056039848619868208) (lf 13624270987)) (node (lf 1400875) (lf 954846690329395224) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 950350790235832332) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 7231916387398939181068) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398537) (lf 107212585271320) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228177935) (lf 109957605818396) (lf 4228177935) (lf 4228177935)) (node (lf 130306155323595) (lf 1071972720931880998) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584211047) (lf 7674728318260832927758) (lf 7584211047) (lf 7584211047))) (node (node (lf 954862087250813060) (lf 878304194132918326) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134152566751396) (lf 7600977387255553949740) (lf 134152566751396) (lf 134152566751396)) (node (lf 114912791199888) (lf 6124958618387998687240) (lf 114912791199888) (lf 114912791199888)) (node (lf 1958079) (lf 1044928582776586282) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 8707908129171172032550) (lf 10134560903)) (node (lf 10805821584) (lf 900799097828081680) (lf 10805821584) (lf 10805821584)) (node (lf 35738356244511) (lf 116555749425216) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832795852) (lf 7674485122781442850828) (lf 14832795852) (lf 14832795852))) (node (node (lf 81000834017453136398098442) (lf 3195245) (lf 1071971067906097208) (lf 81000834017453136398098442)) (node (lf 3020251173) (lf 810742494416699420) (lf 3020251173) (lf 3020251173)) (node (lf 99135164195684672269221896) (lf 116008006647822) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454227529) (lf 8781532961585907662860) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 88520417976457) (lf 4496818204) (lf 88520417976457) (lf 88520417976457)) (node (lf 62125695672337) (lf 8322285596) (lf 62125695672337) (lf 62125695672337)) (node (lf 8117504253868195217548) (lf 1044951123838697520) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992464) (lf 936836693356052500) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546503) (lf 102262903357475) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 918833285130879028) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771093) (lf 855771899257929736) (lf 134704738771093) (lf 134704738771093)) (node (lf 3547567) (lf 1062947379332612146) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424531) (lf 1071984265401319528) (lf 155659)) (node (lf 7969714099905612644488) (lf 109964249923656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840811) (lf 100062001102902) (lf 3959840811) (lf 3959840811)) (node (lf 118761350283414) (lf 8781397851398063046664) (lf 118761350283414) (lf 118761350283414))) (node (node (lf 10268778631) (lf 3178821) (lf 8781587021274110623786) (lf 10268778631)) (node (lf 15369412773) (lf 83571205439512) (lf 15369412773) (lf 15369412773)) (node (lf 614467) (lf 112158508449868) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1098966279404814348) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3219847) (lf 8781695128555888640080) (lf 43432789811215)) (node (lf 130303739125925) (lf 98964368424988) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 116009886548010) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1062937482520002574) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 13087244316) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 86867861569566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071971074416623758) (lf 1044951124778221630) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443662549) (lf 8707800032884510294036) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 8781451909986754379812) (lf 7158066364012550996100)) (node (lf 12550627475) (lf 837748699420655632) (lf 12550627475) (lf 12550627475)) (node (lf 4362559541) (lf 102262903406650) (lf 4362559541) (lf 4362559541)) (node (lf 761883) (lf 801715504221143048) (lf 761883) (lf 761883))) (node (node (lf 1812045835) (lf 3391829) (lf 8707718983484380266544) (lf 1812045835)) (node (lf 15637815463) (lf 7379535382582227583000) (lf 15637815463) (lf 15637815463)) (node (lf 125908377247941) (lf 74773166489608) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 6494019602851450667020) (lf 7852630117) (lf 7852630117))) (node (node (lf 927828394321764486) (lf 107212048400400) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228259879) (lf 102262098051100) (lf 4228259879) (lf 4228259879)) (node (lf 59928820162629) (lf 950357388916310052) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 8560054940210190172174) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190675) (lf 94562496806956) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852204085) (lf 7527091331768779194412) (lf 7852204085) (lf 7852204085)) (node (lf 53331750395921) (lf 6124949611188743929864) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056435) (lf 792724804620124198) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 9002947946860493013028) (lf 10000375941)) (node (lf 105014166282383) (lf 819734301314039824) (lf 105014166282383) (lf 105014166282383)) (node (lf 3557138461) (lf 109958679560256) (lf 3557138461) (lf 3557138461)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3514795) (lf 1071954575231483954) (lf 1155085)) (node (lf 129205167038635) (lf 774706000279355420) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 116007872430092) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 8781442889593360089100) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750792) (lf 94562496643100) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11142328842870677880846) (lf 954875276826345500) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130305886871693) (lf 950363986388828202) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 8781587005880947834894) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910023) (lf 107214598045750) (lf 1677910023) (lf 1677910023)) (node (lf 134152566636692) (lf 918828890305691692) (lf 134152566636692) (lf 134152566636692)) (node (lf 679955) (lf 7231763262812585050120) (lf 679955) (lf 679955)) (node (lf 3187075) (lf 801737501433020464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 7010555475006696325162) (lf 11208351879)) (node (lf 352291) (lf 954842294161932304) (lf 352291) (lf 352291)) (node (lf 4228341815) (lf 8322416704) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517712) (lf 720657313635139596) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3162479) (lf 1071986461069115448) (lf 112709673787531)) (node (lf 7315234859) (lf 900814488306286620) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147973) (lf 116009215361044) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 8707908114877520871436) (lf 15638257865) (lf 15638257865))) (node (node (lf 114909770817677) (lf 112161125400604) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879678096) (lf 774706005648179230) (lf 11879678096) (lf 11879678096)) (node (lf 8707854109071898083468) (lf 950363986925699122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312604388730732592) (lf 6567779561946705330196) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 109962102112320) (lf 1253401) (lf 1253401)) (node (lf 104465887019158) (lf 98963563216948) (lf 104465887019158) (lf 104465887019158)) (node (lf 134704470204565) (lf 1062937482117349384) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227913) (lf 127554087092280) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 6494019616045590200356) (lf 1204357)) (node (lf 972865490711117960) (lf 116561319690324) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276699) (lf 900819989354315830) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 7231889363602151653384) (lf 5973385241) (lf 5973385241))) (node (node (lf 9731907717) (lf 3293509) (lf 8781713122063677227050) (lf 9731907717)) (node (lf 8412526040113556504708) (lf 7822131139562495524888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 116556554829908) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 738667308461096972) (lf 1892547) (lf 1892547))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 130304007577741) (lf 918834384642424860) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291179273090748661770) (lf 116011631378500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 6272631653468280750094) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 86865915412510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 900806795214782494) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 1062965523690389572) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547829) (lf 765702107344224292) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 1062939679261130788) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 927820693310242832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3959857197) (lf 918836586081779770) (lf 3959857197) (lf 3959857197)) (node (lf 104576584825608356753915930) (lf 936823494652919816) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2885902347) (lf 3359063) (lf 8707746005082144538672) (lf 2885902347)) (node (lf 15637717129) (lf 900803493190172696) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172896167502018) (lf 936823495659749384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 7231889365801174908940) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 878288798956634136) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449600049) (lf 113254932676636) (lf 7449600049) (lf 7449600049)) (node (lf 59928551661581) (lf 1071972720797663268) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 7674638246268285353998) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117108257235077) (lf 107213927350316) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852171301) (lf 900814488306450476) (lf 7852171301) (lf 7852171301)) (node (lf 62127843385361) (lf 7010393326728413020168) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846250171) (lf 1071947981517602854) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 6494019617145101828134) (lf 13221666949)) (node (lf 855771900802187414) (lf 900799095143661584) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11658630516849915559964) (lf 112156629106752) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 6510321693) (lf 8707908112678497615880) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217674763) (lf 3309923) (lf 8781713126461723738162) (lf 42334217674763)) (node (lf 1053944578930204834) (lf 86865713807388) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1646665) (lf 1071972719187050508) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 855760899175546892) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015053) (lf 100066497314844) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477613) (lf 954876376337989660) (lf 4362477613) (lf 4362477613)) (node (lf 130306960662733) (lf 1062965521945559082) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856946225) (lf 8781713106670514438158) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563207) (lf 102258876825635) (lf 2080563207) (lf 2080563207)) (node (lf 65424767508531) (lf 94566322405420) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728659) (lf 8781289765007005958152) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 936845490254381104) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3195197) (lf 8707655929791062081578) (lf 7305658333200028598407)) (node (lf 1400995) (lf 711652306021744664) (lf 1400995) (lf 1400995)) (node (lf 11732417495893935570974) (lf 7822347338732888768584) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457315920) (lf 7231790286609372577804) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552868493) (lf 3457393) (lf 8560226103384309628990) (lf 112711552868493)) (node (lf 59926672416805) (lf 94564442800156) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 950356288330924052) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908965) (lf 720657313769357326) (lf 1908965) (lf 1908965))) (node (node (lf 114910844690577) (lf 116559171977244) (lf 114910844690577) (lf 114910844690577)) (node (lf 92487031319406406334308386) (lf 810734802667208734) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100948774286038799349235726) (lf 1071972721737187378) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 9002749779680795328532) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573011789929414664) (lf 113262784528448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 927840487606960180) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 6493992579054663139336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 936853186835775550) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 8707628904894762926116) (lf 1204359)) (node (lf 3959660571) (lf 684626310076760080) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 100063880413238) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 8781415865796572561416) (lf 14564368585) (lf 14564368585))) (node (node (lf 13490004101) (lf 3162443) (lf 855780690384846896) (lf 13490004101)) (node (lf 15503646887) (lf 810731500105793560) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 950340894362599432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 8560027917512914272268) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431687) (lf 878288798419763216) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707655931444491223180) (lf 100063074762780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772278987) (lf 129753110380627) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478797) (lf 7674584203072756809742) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 29139004497941) (lf 954870333990141982) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 954849990743326750) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 1071972723750453328) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986798647) (lf 855774099891798052) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 7674701308757696561188) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 79173158928400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389091373) (lf 954865383906115642) (lf 8389091373) (lf 8389091373)) (node (lf 1810587) (lf 1098953083654176776) (lf 1810587) (lf 1810587))) (node (node (lf 11476770955) (lf 3440987) (lf 8781587024572645507120) (lf 11476770955)) (node (lf 1044931881714614408) (lf 83570400428056) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 1098994316682887176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 8781415867995595816972) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398543) (lf 89620398735384) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449436199) (lf 8322023452) (lf 7449436199) (lf 7449436199)) (node (lf 100344827885064449117683724) (lf 950363986120392742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 7674647253467540111374) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954846693886673028) (lf 98960341893155) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573477) (lf 94564442964012) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 8707493781512778776584) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389501021) (lf 93469226237994) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1006706695) (lf 3227955) (lf 936839987327336486) (lf 1006706695)) (node (lf 88521357598865) (lf 79172353916944) (lf 88521357598865) (lf 88521357598865)) (node (lf 11658900736126092673052) (lf 113256140750912) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 8389369933) (lf 6051171644292049518604) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217805837) (lf 3228009) (lf 1098982770468175928) (lf 42334217805837)) (node (lf 1417261) (lf 954849988058529820) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 87970460459022) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7674701295563557027852) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 102259078152220) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583834161) (lf 116554675683356) (lf 7583834161) (lf 7583834161)) (node (lf 121509793800333) (lf 116010288349232) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 792721505279934484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 900827140340645946) (lf 10268893319) (lf 10268893319)) (node (lf 65424767508519) (lf 837768491032854580) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 738678308946083848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3318163) (lf 1098975076840013872) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 3277119) (lf 855777391849963562) (lf 40133852209157)) (node (lf 10773348927599370608674) (lf 837753097467166744) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 954873080487510088) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 792721504743063564) (lf 876647) (lf 876647))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 8781713133058793504830) (lf 7527046280383705464964)) (node (lf 3020201997) (lf 837768490630152220) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013001) (lf 950367283447365652) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 747685508603494414) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638256168252850316) (lf 13087014940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617462112403) (lf 819742001921966110) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967751) (lf 116012436029496) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 8707655917696434176020) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 13087014976) (lf 88520954929301) (lf 88520954929301)) (node (lf 11511056563710617616408) (lf 98964368916532) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 974871) (lf 7674584199774221926408) (lf 974871) (lf 974871)) (node (lf 3326221) (lf 936856485370658884) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 1071971071261786192) (lf 90117)) (node (lf 119307280490633) (lf 8322048064) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 918834384642506806) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 747672308692598792) (lf 1728711) (lf 1728711))) (node (node (lf 84122371432583) (lf 3506497) (lf 8781532978078582079530) (lf 84122371432583)) (node (lf 11611185285) (lf 954846689523630104) (lf 11611185285) (lf 11611185285)) (node (lf 4362543153) (lf 954875279510765644) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 1044923083876270092) (lf 1892581) (lf 1892581))) (node (node (lf 1140973579) (lf 3252619) (lf 8781695121958818873412) (lf 1140973579)) (node (lf 97318390292621) (lf 954862082686615580) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 1098994317488193556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 882793497424855054) (lf 16846266603) (lf 16846266603))) (node (node (lf 82814444134824463330082835) (lf 8321785884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133603213631667) (lf 918821190502973470) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656582) (lf 950367286265937982) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13724904574675183108148) (lf 1098959680723943444) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597579) (lf 3408159) (lf 8707655926492527198244) (lf 1597579)) (node (lf 10671579283) (lf 774698303697944592) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998013082) (lf 954865381221597242) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777817) (lf 8560081958509419560968) (lf 1777817) (lf 1777817))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 1071953475719856176) (lf 7379382255801213173892)) (node (lf 11208532105) (lf 7527091320773662916632) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342661) (lf 950357387037261832) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 8560036924712169029644) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600770206283894702214) (lf 107212047908880) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228259883) (lf 927843783054671900) (lf 4228259883) (lf 4228259883)) (node (lf 59928551710789) (lf 950350791846445092) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 8707610878401625505806) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 107212987924510) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 7527082324569524437036) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418185) (lf 5239505895649074839560) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056315) (lf 1071946882005975076) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 8781532974780047196196) (lf 10000343173)) (node (lf 105014166282395) (lf 6715425569931664982032) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362444829) (lf 927851479636181056) (lf 4362444829) (lf 4362444829)) (node (lf 1663131) (lf 8560172030501967134728) (lf 1663131) (lf 1663131))) (node (node (lf 11476885643) (lf 3440993) (lf 8781713125362212110384) (lf 11476885643)) (node (lf 3959791659) (lf 954846692208443416) (lf 3959791659) (lf 3959791659)) (node (lf 13893181639) (lf 950352989259120652) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 7674638245168773726220) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035244958226898321416) (lf 107212987154460) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449600039) (lf 109958679560220) (lf 7449600039) (lf 7449600039)) (node (lf 114912724082829) (lf 950356289807319082) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 8560172033800502018062) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 100059853537315) (lf 1237015) (lf 1237015)) (node (lf 134152566751380) (lf 7822338316140471222316) (lf 134152566751380) (lf 134152566751380)) (node (lf 114912791167120) (lf 6272532570977943535624) (lf 114912791167120) (lf 114912791167120)) (node (lf 16846282943) (lf 1062942981286101034) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 8781695105466144456742) (lf 11208302727)) (node (lf 10805772432) (lf 918813495263854608) (lf 10805772432) (lf 10805772432)) (node (lf 4362592311) (lf 116556554731584) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 8559928838321111941132) (lf 794719) (lf 794719))) (node (node (lf 81000834017453136196747268) (lf 3244397) (lf 1098992666072973368) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 819749693805658140) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 936826793389326350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621357445551800420) (lf 8560226075896518934540) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 97316510998665) (lf 13086752796) (lf 97316510998665) (lf 97316510998665)) (node (lf 62126769446929) (lf 8322416668) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707800064226900869260) (lf 1062965522348212272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 1044923084413141012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282224791) (lf 102265521143866) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 927840484519837748) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206597) (lf 882793497022201864) (lf 134705007206597) (lf 134705007206597)) (node (lf 3383707) (lf 1098976176351641650) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522835) (lf 1071986464424575084) (lf 77978150488493595035746308)) (node (lf 972865490711134356) (lf 112163273179212) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3959775259) (lf 100063074844726) (lf 3959775259) (lf 3959775259)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753))) (node (node (lf 110511187370119) (lf 3195205) (lf 9002947950159027896362) (lf 110511187370119)) (node (lf 99517413499013) (lf 6641539518842936737816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 954876378217087054) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 6125057699778824273932) (lf 1876131) (lf 1876131))) (node (node (lf 5301739535) (lf 3391869) (lf 8781713142954398154832) (lf 5301739535)) (node (lf 130303739125901) (lf 837769590141796380) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 116010289201200) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1071944681774759950) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403111059) (lf 878304192522305566) (lf 10403111059) (lf 10403111059)) (node (lf 8929061901273753084066) (lf 86868935311390) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071970524325265550) (lf 1062965523287736382) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662517) (lf 9003056024455457079316) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1089541) (lf 3178789) (lf 9002812838871671652388) (lf 1089541)) (node (lf 12550627467) (lf 79169132396560) (lf 12550627467) (lf 12550627467)) (node (lf 4362559533) (lf 7527172404258653405242) (lf 4362559533) (lf 4362559533)) (node (lf 1007691) (lf 7674647250169005228040) (lf 1007691) (lf 1007691))) (node (node (lf 2885787659) (lf 3424597) (lf 8781505959779352690736) (lf 2885787659)) (node (lf 15637733513) (lf 7527109335172172431384) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289221) (lf 950367282642059272) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 6567806579146423091212) (lf 7315693637) (lf 7315693637))) (node (node (lf 927828394254614662) (lf 89620398440472) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288653839) (lf 102262903357468) (lf 3288653839) (lf 3288653839)) (node (lf 44535388872717) (lf 116009483042852) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 8707628892800135020558) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108257235091) (lf 107213926957100) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 819749698503360556) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 6272523563778688778248) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056427) (lf 801732003874881574) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 105014032031887) (lf 819734305340571664) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389042221) (lf 109959484866624) (lf 8389042221) (lf 8389042221)) (node (lf 6510321749) (lf 8707800026287440527368) (lf 6510321749) (lf 6510321749))) (node (node (lf 15944059559947) (lf 3539297) (lf 1098976173398360114) (lf 15944059559947)) (node (lf 129204227498123) (lf 810734797835190300) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893165191) (lf 950367282910494732) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 9002803818478277361676) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605734408) (lf 107213926793244) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11142328850567661961230) (lf 112156629106716) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 121510062301381) (lf 950367284923760682) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407344877774) (lf 9002947934765865107470) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691192343) (lf 900827140072210486) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 954857687324721196) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 7674485120582419595272) (lf 1745107) (lf 1745107)) (node (lf 3195139) (lf 96767761121328) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3309881) (lf 7231916403891613597738) (lf 13355835527)) (node (lf 417827) (lf 79172354179088) (lf 417827) (lf 417827)) (node (lf 34638576148511) (lf 7600977402648716738632) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 6051198665889813790732) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3285391) (lf 1099008059235991608) (lf 112711552835723)) (node (lf 59926403964941) (lf 918828887084204060) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 950349691261059092) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908967) (lf 8781695091172493295628) (lf 1908967) (lf 1908967))) (node (node (lf 114910844559501) (lf 112163272884252) (lf 114910844559501) (lf 114910844559501)) (node (lf 1466419) (lf 810734798640676894) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 950367285460631602) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 738671706507608084) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301641) (lf 109964249595968) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617260679318) (lf 98964368523316) (lf 100617260679318) (lf 100617260679318)) (node (lf 9003002018649834406084) (lf 1071944681372106760) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 129753110380600) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 765702100364902436) (lf 1335429)) (node (lf 1269787) (lf 10939760736) (lf 1269787) (lf 1269787)) (node (lf 138001528610995) (lf 918834387863830582) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288969) (lf 7674611221371986198536) (lf 6510288969) (lf 6510288969))) (node (node (lf 110510650499205) (lf 3342661) (lf 7674647272159237783600) (lf 110510650499205)) (node (lf 1368103) (lf 711652312329994264) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 116556554960980) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 7010501415318493364236) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 878285499884830736) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 927841584031383580) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 114359947386960) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 6493992582353198022670) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 107212987432990) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 918821193724297246) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 1071972722945146948) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443416757) (lf 792723705108496420) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 1071946878650089508) (lf 4630585349)) (node (lf 1302559) (lf 954842291477118992) (lf 1302559) (lf 1302559)) (node (lf 3959857181) (lf 918836586887086138) (lf 3959857181) (lf 3959857181)) (node (lf 1810643) (lf 1044909887320424456) (lf 1810643) (lf 1810643))) (node (node (lf 5033517067) (lf 3424599) (lf 8781532981377116962864) (lf 5033517067)) (node (lf 15637815433) (lf 918817891968090136) (lf 15637815433) (lf 15637815433)) (node (lf 7822338331541218279556) (lf 1044951121154342920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 7674611223571009454092) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 878300893584719896) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449485327) (lf 116553870213148) (lf 7449485327) (lf 7449485327)) (node (lf 59929625468941) (lf 950352991003951142) (lf 59929625468941) (lf 59929625468941)) (node (lf 130307833233580) (lf 8560081961807954444302) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136316053) (lf 94568939749420) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852171285) (lf 918828887084367916) (lf 7852171285) (lf 7852171285)) (node (lf 62128917192721) (lf 7231754255613330292744) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615733) (lf 1098969579281874982) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 8707655927592038826022) (lf 13221798021)) (node (lf 855771900802187406) (lf 927820693310537744) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11658900736126495391788) (lf 112157702848576) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6241820749) (lf 8781695088973470040072) (lf 6241820749) (lf 6241820749))) (node (node (lf 15944059559941) (lf 3342691) (lf 936853181466918968) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 900806791724777500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 40136939708425) (lf 1098994316951322636) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 936825693676175372) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059469) (lf 107214597963804) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288702993) (lf 113256140750876) (lf 3288702993) (lf 3288702993)) (node (lf 121510062301325) (lf 1071972721200316458) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 738678309751390228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 102265520652346) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930791) (lf 819754092523339828) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 720657313366704136) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 1044931881311469616) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3244349) (lf 8781442906086034505770) (lf 1122313)) (node (lf 1466531) (lf 774702701744455704) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 927851480844189768) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 738678309214519308) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3482023) (lf 9002947961154144174142) (lf 112711552835717)) (node (lf 3288702989) (lf 94565516541980) (lf 3288702989) (lf 3288702989)) (node (lf 114912455598217) (lf 950357387842568212) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 7674512145478718750734) (lf 15638241481) (lf 15638241481))) (node (node (lf 6493974569610265067656) (lf 116553870237724) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 92487031301390908245950482) (lf 6863008537417445982238) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 1098994319501459506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 6494019607249497178132) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 116559171977280) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 954862083492184116) (lf 31339772813337) (lf 31339772813337)) (node (lf 729159) (lf 738665109437841416) (lf 729159) (lf 729159)) (node (lf 3244301) (lf 1044939577892864062) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 8781415881189735350308) (lf 1335431)) (node (lf 2080595987) (lf 684626312492679184) (lf 2080595987) (lf 2080595987)) (node (lf 138001260109995) (lf 100063880544310) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777877) (lf 792708304966385672) (lf 1777877) (lf 1777877))) (node (node (lf 10268844169) (lf 3391821) (lf 882802288551723056) (lf 10268844169)) (node (lf 15503515783) (lf 7822230218754297856024) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 116009215262728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8707601870102859120652) (lf 1990819) (lf 1990819))) (node (node (lf 113810124972175) (lf 878300893047848976) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062946280693907596) (lf 100063880069148) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893197963) (lf 129756533358700) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 8781388847497343172622) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 89620801650718) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 86868935573534) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192783) (lf 1062977069569114216) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007273) (lf 882795697656070180) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 8707718976887310499876) (lf 2483200005)) (node (lf 10551960982613777367054) (lf 711647910256951312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389091357) (lf 102262098362426) (lf 8389091357) (lf 8389091357)) (node (lf 1728715) (lf 7231979435594699227144) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3473755) (lf 9002947953457562779696) (lf 13624254603)) (node (lf 127554490237064) (lf 83571205734424) (lf 127554490237064) (lf 127554490237064)) (node (lf 1630279) (lf 950340894631034892) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 9002776796880513089548) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175837705) (lf 107212584779800) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228210703) (lf 918844280247222300) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939109294114947084) (lf 950367284655325222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307430383788) (lf 9002812826777043746830) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 954862087250813074) (lf 98966985769012) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573461) (lf 94565516705836) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 8781280757807751200776) (lf 114912724066449) (lf 114912724066449)) (node (lf 14020088513050675347548) (lf 855777398426681386) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 7674701309857208188966) (lf 2617319431)) (node (lf 88521290481808) (lf 79173159223312) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 113257214492736) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 6124958620587021942796) (lf 6241755165) (lf 6241755165))) (node (node (lf 80999653353768227677749252) (lf 3260777) (lf 936856480001851448) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 86867861291036) (lf 3288703019) (lf 3288703019)) (node (lf 57729259970569) (lf 950349690858405902) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166769830) (lf 8707718963693170966540) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 97317584773263) (lf 107214866432028) (lf 97317584773263) (lf 97317584773263)) (node (lf 7583703057) (lf 116555749425180) (lf 7583703057) (lf 7583703057)) (node (lf 130305886822541) (lf 950363986791481392) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695729) (lf 801728704534691860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 918841538850160698) (lf 12282175639) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 837768493180338228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 765699906710355976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326211) (lf 97867272749106) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 936842186350592042) (lf 40133852274697)) (node (lf 10773348923200854310916) (lf 83567178907672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015844192414) (lf 109958679756872) (lf 105015844192414) (lf 105015844192414)) (node (lf 942183) (lf 87970325921804) (lf 942183) (lf 942183))) (node (node (lf 918828891648401546) (lf 3195253) (lf 8707800059272789360708) (lf 918828891648401546)) (node (lf 7315234853) (lf 98960341893148) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035209) (lf 950373880517230612) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 765699907113009166) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638256168252850312) (lf 7516479516) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133602945179827) (lf 837756396404949022) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 127557509644344) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329415253) (lf 9002803822876323872788) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84122774184073) (lf 10939662400) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937331252) (lf 837769590544482358) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103367511432038938879508502) (lf 8707601867903835865096) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3375377) (lf 1044942876427747396) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 1098992669026058320) (lf 90119)) (node (lf 119307817394313) (lf 13087244352) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341811) (lf 927841584031465526) (lf 4228341811) (lf 4228341811)) (node (lf 1728663) (lf 7010510420318724866056) (lf 1728663) (lf 1728663))) (node (node (lf 9731907719) (lf 3522881) (lf 8560226092389193351210) (lf 9731907719)) (node (lf 15369347237) (lf 83569326391320) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047669808) (lf 112157703012428) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 1062937482385784844) (lf 1925349) (lf 1925349))) (node (node (lf 1140973575) (lf 3449251) (lf 8781713136357328388164) (lf 1140973575)) (node (lf 130304007577771) (lf 98962489376796) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 116009483894820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 936836692953399310) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 10939760668) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 927828389891932190) (lf 133602945163411) (lf 133602945163411)) (node (lf 936862535504150670) (lf 936853181668393022) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 112434676543674628493180980) (lf 7674701299961603538964) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1335443) (lf 3440927) (lf 8781442902787499622436) (lf 1335443)) (node (lf 10671579275) (lf 810727101253779472) (lf 10671579275) (lf 10671579275)) (node (lf 1126002723126591642) (lf 102261024358458) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761931) (lf 8707655911099364409352) (lf 761931) (lf 761931))) (node (node (lf 1138699) (lf 3490127) (lf 7674701315354766327856) (lf 1138699)) (node (lf 15637733541) (lf 819738703387082776) (lf 15637733541) (lf 15637733541)) (node (lf 117111478853765) (lf 74772361183240) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 8707610877302113878028) (lf 7047258181) (lf 7047258181))) (node (node (lf 927820697673220230) (lf 918841536031588368) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686607) (lf 954865381221548060) (lf 3288686607) (lf 3288686607)) (node (lf 42336231399437) (lf 950352990869733412) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 6494019603950962294798) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 83418980840616371454885892) (lf 94562295316515) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639461) (lf 810742499248603180) (lf 3825639461) (lf 3825639461)) (node (lf 44535388905489) (lf 720652915320127496) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389615675) (lf 1098968479770247204) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074084997) (lf 3260715) (lf 8707800041680603316260) (lf 11074084997)) (node (lf 88521357582479) (lf 810727102059282448) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389140525) (lf 954873077803057216) (lf 8389140525) (lf 8389140525)) (node (lf 2056347) (lf 8707745983091911983112) (lf 2056347) (lf 2056347))) (node (node (lf 13624500363) (lf 3473761) (lf 9003074054247129382960) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 83571205996568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 950356287794053132) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 8560081960708442816524) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429028706310520840) (lf 94560953065500) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7449403407) (lf 109959484866588) (lf 7449403407) (lf 7449403407)) (node (lf 130305886871749) (lf 950357389318963242) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666995278) (lf 8560226076996030562318) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1677910035) (lf 100066497396790) (lf 1677910035) (lf 1677910035)) (node (lf 1098977826827436180) (lf 918828888426643500) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912656949392) (lf 6493893499862860808200) (lf 114912656949392) (lf 114912656949392)) (node (lf 16779165886) (lf 1071950180540858410) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 8781713119864653971494) (lf 13355786375)) (node (lf 303139) (lf 918813496337596432) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 7516979264) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 8707502790911056789516) (lf 778319) (lf 778319))) (node (node (lf 81000834017453136398098436) (lf 3309933) (lf 1062977062656868408) (lf 81000834017453136398098436)) (node (lf 59926403964965) (lf 837764092583575580) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 1062965520066510862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040712) (lf 8707800028486463782924) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114908697043081) (lf 109962102112284) (lf 114908697043081) (lf 114908697043081)) (node (lf 11216124835161333661712) (lf 774706001621647390) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8707854109071898132620) (lf 1071972721602969648) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 1062937482922655764) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282159239) (lf 102262903431226) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 954862082686713908) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 936836692550746120) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 104464342564920) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1099008062188847212) (lf 1106053)) (node (lf 972861642219094152) (lf 112163273277516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8254873643) (lf 100063880151094) (lf 8254873643) (lf 8254873643)) (node (lf 6510288981) (lf 765686707202113544) (lf 6510288981) (lf 6510288981))) (node (node (lf 13490004103) (lf 3227973) (lf 8707908131370195288106) (lf 13490004103)) (node (lf 125906229502117) (lf 6862900447727854010392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 954876379022393422) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351))) (node (node (lf 2080497675) (lf 3416479) (lf 9003083079038570184784) (lf 2080497675)) (node (lf 97318390243469) (lf 100059853537308) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181295691) (lf 14161281080) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 1098966279539032078) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 86865713848350) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 86869740617758) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1071972722542493758) (lf 1712209) (lf 1712209)) (node (lf 134706483601589) (lf 9003074038853966594068) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 872488965) (lf 3195173) (lf 855774093315080228) (lf 872488965)) (node (lf 837756402512576650) (lf 900799095143366672) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362559517) (lf 900822188377571386) (lf 4362559517) (lf 4362559517)) (node (lf 614427) (lf 855758700152291336) (lf 614427) (lf 614427))) (node (node (lf 5033271307) (lf 3473749) (lf 7674728336952530599984) (lf 5033271307)) (node (lf 11879620745) (lf 7822257240352062128152) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311429) (lf 936823494854443016) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 765688906225369100) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 107212584484888) (lf 1187857) (lf 1187857)) (node (lf 7449485351) (lf 109955995140124) (lf 7449485351) (lf 7449485351)) (node (lf 59928820162573) (lf 950363985986175012) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 8781415869095107444750) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 918828892922937388) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 837764092986343468) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 6493884492663606050824) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056379) (lf 936839992696242214) (lf 2056379) (lf 2056379)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 8781713118765142343716) (lf 13221601413)) (node (lf 105014031999119) (lf 837748699823554576) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389042205) (lf 927853678659469376) (lf 8389042205) (lf 8389042205)) (node (lf 6510321741) (lf 8781587002582412951560) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888523) (lf 3162467) (lf 8707746006181656166450) (lf 24740957888523)) (node (lf 129205167022219) (lf 819741997224149020) (lf 129205167022219) (lf 129205167022219)) (node (lf 15503777927) (lf 950373879980359692) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 8560090967907697573900) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724190736521) (lf 98966985670684) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567661928462) (lf 112157702848540) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130306155323589) (lf 950373881993625642) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 8707908115977032499214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563219) (lf 918841538581725238) (lf 2080563219) (lf 2080563219)) (node (lf 34638441930803) (lf 94565516967980) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 8559928836122088685576) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 855780696961564720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3326265) (lf 7674638261661448142890) (lf 11208417415)) (node (lf 1351843) (lf 79173159485456) (lf 1351843) (lf 1351843)) (node (lf 4228341791) (lf 918844281589432392) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348696) (lf 6272559594774731063308) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95117487743109) (lf 3375473) (lf 7674728344649111994430) (lf 95117487743109)) (node (lf 3288703013) (lf 927836086473162780) (lf 3288703013) (lf 3288703013)) (node (lf 114912455614601) (lf 950350790772703252) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 8781713105571002810380) (lf 15638257865) (lf 15638257865))) (node (node (lf 97317584773257) (lf 113262784528412) (lf 97317584773257) (lf 97317584773257)) (node (lf 32439284424723) (lf 810734800788160542) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028331806735) (lf 1044951123972915250) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679219) (lf 7231862348601457147924) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 112161125400640) (lf 31337759285257) (lf 31337759285257)) (node (lf 104465886920854) (lf 900818889842688052) (lf 104465886920854) (lf 104465886920854)) (node (lf 8117540287063797563540) (lf 1098966279136378888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326217) (lf 130852622024760) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 7674611236765148987428) (lf 1597573)) (node (lf 2080612379) (lf 13087244384) (lf 2080612379) (lf 2080612379)) (node (lf 105015911211163) (lf 927841587118587958) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 8560054936911655288840) (lf 6510288921) (lf 6510288921))) (node (node (lf 10268778629) (lf 3408201) (lf 8560090987698906873904) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 774702703086764056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042054213) (lf 8322416736) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 7231862344203410636812) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431691) (lf 89619861569552) (lf 113809185431691) (lf 113809185431691)) (node (lf 792728653582860428) (lf 954863182198259740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772262603) (lf 116012436684880) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 7010501416418004992014) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 900827138461597726) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825639475) (lf 927828392979054622) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412361) (lf 1098994320709419076) (lf 53331750412361) (lf 53331750412361)) (node (lf 1103514964915290292) (lf 801730904363253796) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1098968476816965668) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 79171279880208) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389091381) (lf 927843786141843514) (lf 8389091381) (lf 8389091381)) (node (lf 1810635) (lf 1062924286098341896) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 3359067) (lf 8560226095687728234544) (lf 9597722763)) (node (lf 96768164659336) (lf 954846689523925016) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412634141899923931268) (lf 1062965519663857672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 8560054939110678544396) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 878301993096364056) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228210727) (lf 6442975260) (lf 4228210727) (lf 4228210727)) (node (lf 100344827939109294114947140) (lf 950356289538883622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 8707655914397899292686) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 107213927448620) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 927836086473326636) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 7674476113383164837896) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389615725) (lf 792727003643379754) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 8781442903887011250214) (lf 7231862348606289805445)) (node (lf 855771900802154638) (lf 954842291477413904) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11658900736126495391772) (lf 112158508154944) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 8389369941) (lf 8781713103371979554824) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957921293) (lf 3178857) (lf 1044939574134423608) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 918821190502694940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259986953) (lf 87970460360718) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1062926485121597452) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417992841) (lf 102258473984028) (lf 88520417992841) (lf 88520417992841)) (node (lf 7583703085) (lf 113257214492700) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323533) (lf 1098994318964588586) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 747685509006147604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893331) (lf 102259078201402) (lf 10268893331) (lf 10268893331)) (node (lf 65425170178103) (lf 7822239241346715402292) (lf 65425170178103) (lf 65425170178103)) (node (lf 64327135043605) (lf 666607515399782408) (lf 64327135043605) (lf 64327135043605)) (node (lf 3285391) (lf 1062946279820984368) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338247) (lf 3277117) (lf 9002803834970951778346) (lf 40133315338247)) (node (lf 1351717) (lf 810731499300290584) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 927851481917931592) (lf 12819325111) (lf 12819325111)) (node (lf 876645) (lf 747685508469276684) (lf 876645) (lf 876645))) (node (node (lf 774698310208405636) (lf 3506545) (lf 8707908142365311565886) (lf 774698310208405636)) (node (lf 7315267629) (lf 94566321848348) (lf 7315267629) (lf 7315267629)) (node (lf 128107668906181) (lf 116008409301012) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908937) (lf 9002677718788222386190) (lf 1908937) (lf 1908937))) (node (node (lf 7674566190327676371080) (lf 116561319460892) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 92487031319405306755432466) (lf 819741997895434270) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 116011227922488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 7674638249566820237332) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988168) (lf 116561319460928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 954862085371232308) (lf 35737953558553) (lf 35737953558553)) (node (lf 729111) (lf 7010501413119470108680) (lf 729111) (lf 729111)) (node (lf 3260685) (lf 1062953976402378814) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 7231916400593078714404) (lf 1597575)) (node (lf 2080595979) (lf 684626315713904656) (lf 2080595979) (lf 2080595979)) (node (lf 855786745484361882) (lf 900822184887844922) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 7010555456314998652936) (lf 14564368537) (lf 14564368537))) (node (node (lf 110511187435657) (lf 3457357) (lf 936845484885475376) (lf 110511187435657)) (node (lf 127005875298439) (lf 810731504132325400) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 950350789967396872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 8781388846397831544844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 878301992559493136) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062944631225090188) (lf 102258876825628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 130856044986478) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 6494001589552452780046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801155093) (lf 107212987695134) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187621) (lf 86869740879902) (lf 3557187621) (lf 3557187621)) (node (lf 53331750412305) (lf 1071984268823871592) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007257) (lf 936838893184614436) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 9002866882067200196644) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 711647914283483152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362510381) (lf 102262903668794) (lf 4362510381) (lf 4362510381)) (node (lf 2056403) (lf 7674701293364533772296) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 3318163) (lf 8707908134668730171440) (lf 10403045515)) (node (lf 127555161342088) (lf 7527172385566955733016) (lf 127555161342088) (lf 127555161342088)) (node (lf 5302198343) (lf 116009215295500) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 6567833600744187363340) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 954870333587488792) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449600043) (lf 927851479636181020) (lf 7449600043) (lf 7449600043)) (node (lf 100344827939109294114897932) (lf 950373881725190182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 855761998687174670) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 98960543318068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 94566322012204) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912791199944) (lf 720654014831771656) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056431) (lf 882798996190953514) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 8707800042780114944038) (lf 2617368583)) (node (lf 88521290481808) (lf 7527172381168909221904) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738356244535) (lf 113258019799104) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369885) (lf 6272532573176966791180) (lf 8389369885) (lf 8389369885))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 1044949469739221048) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 86868935032860) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 950352989393338382) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7674728317161321299980) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817679) (lf 4295254044) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737416605713) (lf 116556554731548) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629901) (lf 950367285326413872) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722499121) (lf 87970862792724) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546515) (lf 954870335869190202) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855654) (lf 837768495059386420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 792721504474628104) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3350935) (lf 855781796473192498) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 8707718980185845383210) (lf 9739988966106397196292)) (node (lf 10773348927598900822020) (lf 900803493189877784) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592313) (lf 109959485063240) (lf 4362592313) (lf 4362592313)) (node (lf 942187) (lf 855771899526365196) (lf 942187) (lf 942187))) (node (node (lf 918828891447050372) (lf 3228021) (lf 8781587035567761784900) (lf 918828891447050372)) (node (lf 59926403915789) (lf 900818886352863260) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 1044951121959649300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960523) (lf 792721504877281294) (lf 7449960523) (lf 7449960523))) (node (node (lf 7674638256168252833928) (lf 10939662364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816485367955) (lf 837756398552432670) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967695) (lf 129756532932664) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329300565) (lf 801722101290909716) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88520954929289) (lf 13087146048) (lf 88520954929289) (lf 88520954929289)) (node (lf 11511056563710617616408) (lf 837769592691966006) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777875) (lf 8781388844198808289288) (lf 1777875) (lf 1777875)) (node (lf 3408145) (lf 1062957274937262148) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155655) (lf 3391763) (lf 1062977066146562152) (lf 155655)) (node (lf 720660063086346376) (lf 954873085252239432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341803) (lf 954863182198341686) (lf 4228341803) (lf 4228341803)) (node (lf 1630359) (lf 7674593206973476683784) (lf 1630359) (lf 1630359))) (node (node (lf 110510650499207) (lf 3547567) (lf 8707800044979138199594) (lf 110510650499207)) (node (lf 12148056197) (lf 83570400133144) (lf 12148056197) (lf 12148056197)) (node (lf 565315) (lf 112158508318796) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1071944681640542220) (lf 1990885) (lf 1990885))) (node (node (lf 2080514063) (lf 3187075) (lf 8707908152260916215888) (lf 2080514063)) (node (lf 95119232770189) (lf 98963563118620) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 116009618112550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1044923084010487822) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 8322048028) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 954849988058808350) (lf 133603213598867) (lf 133603213598867)) (node (lf 1071971074416656526) (lf 950373883335802942) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13724936101521842143284) (lf 8560226080294565445652) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1597587) (lf 3473695) (lf 801730897383931940) (lf 1597587)) (node (lf 12550660251) (lf 819734300642738192) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 102262098100282) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 8781442887394336833544) (lf 1007709) (lf 1007709))) (node (node (lf 1006739467) (lf 3539279) (lf 8560145030894435418160) (lf 1006739467)) (node (lf 11879637129) (lf 837753097870065688) (lf 11879637129) (lf 11879637129)) (node (lf 125907571875973) (lf 116007603994632) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 8781397853597086302220) (lf 7047258149) (lf 7047258149))) (node (node (lf 927828394321764490) (lf 107212048302096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449485355) (lf 102261024309276) (lf 7449485355) (lf 7449485355)) (node (lf 59928551710733) (lf 950356289404665892) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630956) (lf 7674611224670521081870) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 83418980840616371656237060) (lf 94568939257900) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639445) (lf 819749694476828716) (lf 3825639445) (lf 3825639445)) (node (lf 62128917192781) (lf 6051162634893771505672) (lf 62128917192781) (lf 62128917192781)) (node (lf 8255332411) (lf 765703206855852070) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 8781587017975575740452) (lf 13221568645)) (node (lf 105014166282391) (lf 810727106085814288) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389140509) (lf 109957605818432) (lf 8389140509) (lf 8389140509)) (node (lf 1126020867216195738) (lf 8781532959386884407304) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 855781789896474674) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 83571206127640) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 950357387305697292) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 8707655913298387664908) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 94568939094044) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449600015) (lf 927853678659469340) (lf 7449600015) (lf 7449600015)) (node (lf 112713566560397) (lf 116009885696042) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 8707800029585975410702) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080579607) (lf 100060054945846) (lf 2080579607) (lf 2080579607)) (node (lf 1098977826827436180) (lf 918828889500385324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 639585917635510280) (lf 696403) (lf 696403)) (node (lf 3162371) (lf 1098971778305130538) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3227961) (lf 6567833617236861780010) (lf 10134610055)) (node (lf 319523) (lf 918813497142902800) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 8322285632) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 8781289767206029213708) (lf 778271) (lf 778271))) (node (node (lf 95117487743115) (lf 3342701) (lf 1071984262045827128) (lf 95117487743115)) (node (lf 3020251149) (lf 94562295316508) (lf 3020251149) (lf 3020251149)) (node (lf 114912455614661) (lf 1071972719321268238) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 8781587004781436207116) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 97317584773261) (lf 109964249595932) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879686289) (lf 7527046288075924013086) (lf 11879686289) (lf 11879686289)) (node (lf 8707854107422429315212) (lf 1098994319367241776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488242360368) (lf 1098966279941685268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6715326495144419672198) (lf 107214866972730) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465887019174) (lf 98962489475124) (lf 104465887019174) (lf 104465887019174)) (node (lf 134705007206549) (lf 1044923083607834632) (lf 134705007206549) (lf 134705007206549)) (node (lf 3211529) (lf 114359947362360) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7674593222366639472676) (lf 1138821)) (node (lf 972865490711134344) (lf 113262784905294) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276715) (lf 7527172402059630149686) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 7010528434717234380808) (lf 5973385289) (lf 5973385289))) (node (node (lf 84122371432581) (lf 3260741) (lf 8781695107665167712298) (lf 84122371432581)) (node (lf 125905692565637) (lf 711652308303462424) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 113257214640206) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 6493992581253686394892) (lf 1990887) (lf 1990887))) (node (node (lf 2080497671) (lf 3506557) (lf 8781713156148537688168) (lf 2080497671)) (node (lf 130304007577765) (lf 900819985864507420) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214667) (lf 116011228725310) (lf 5302214667) (lf 5302214667)) (node (lf 16846250155) (lf 6125057700878335901710) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 89620801388574) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 7527172388865490616350) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523156041) (lf 950373883738456132) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547861) (lf 747687708834709540) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 936838887815708708) (lf 1409359877)) (node (lf 1946329101) (lf 918813493921284112) (lf 1946329101) (lf 1946329101)) (node (lf 8389140539) (lf 7600977394952135344186) (lf 8389140539) (lf 8389140539)) (node (lf 1007643) (lf 882780298319167496) (lf 1007643) (lf 1007643))) (node (node (lf 2885804043) (lf 3539285) (lf 8560172052492199690288) (lf 2885804043)) (node (lf 15637815461) (lf 837753101896597528) (lf 15637815461) (lf 15637815461)) (node (lf 125908377182341) (lf 950373879711924232) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 7010528436916257636364) (lf 7852564549) (lf 7852564549))) (node (node (lf 9346855575561) (lf 734173610880778264) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228259855) (lf 112155286831132) (lf 4228259855) (lf 4228259855)) (node (lf 59929625468997) (lf 1062965521542905892) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307497500845) (lf 7231916388498450808846) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190661) (lf 918841537910636588) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557072917) (lf 837764097012875308) (lf 3557072917) (lf 3557072917)) (node (lf 53331750363153) (lf 630578718380752904) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315707) (lf 1062940782262845478) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 720663361889681550) (lf 837748703850086416) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8388976669) (lf 954875276826345536) (lf 8388976669) (lf 8388976669)) (node (lf 8389402717) (lf 9002947931467330224136) (lf 8389402717) (lf 8389402717))) (node (node (lf 42333143932939) (lf 3260771) (lf 8781532982476628590642) (lf 42333143932939)) (node (lf 837764100167843978) (lf 837756396002066460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8486430125394151096454) (lf 1062965519932293132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 8781451896792614846476) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417992845) (lf 107214463729692) (lf 88520417992845) (lf 88520417992845)) (node (lf 1450033) (lf 112158508154908) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1044951123436044330) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 8781695092272004923406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691175955) (lf 954870335600754742) (lf 3691175955) (lf 3691175955)) (node (lf 31339772796967) (lf 94566322274348) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 8707502788712033533960) (lf 1990867) (lf 1990867)) (node (lf 3227907) (lf 882802294725836848) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 8560081977201117233194) (lf 13356032135)) (node (lf 1368227) (lf 79173159616528) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 918844282663174216) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 6493920523659648335884) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112709673787525) (lf 3408241) (lf 8560172060188781084734) (lf 112709673787525)) (node (lf 26941055082509) (lf 954857684640038940) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013061) (lf 950352989795991572) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241481) (lf 9003083041655174840332) (lf 15638241481) (lf 15638241481))) (node (node (lf 114909770817673) (lf 116553869975580) (lf 114909770817673) (lf 114909770817673)) (node (lf 92484965266054652776169490) (lf 810734801861902366) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 1062965522482430002) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255332403) (lf 7674584206371291693076) (lf 8255332403) (lf 8255332403))) (node (node (lf 10330428896601853558792) (lf 112163272884288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855784546461073558) (lf 918833287546896436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406036) (lf 6125057697579801018376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 134151156957240) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 8560054952304818077732) (lf 1138823)) (node (lf 1946378259) (lf 13087244400) (lf 1946378259) (lf 1946378259)) (node (lf 138001528610987) (lf 954863184882860086) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 8707628889501600137224) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187370117) (lf 3424585) (lf 8781451916583824146480) (lf 110511187370117)) (node (lf 12282290311) (lf 774702707113295896) (lf 12282290311) (lf 12282290311)) (node (lf 46734143692805) (lf 950336496316022792) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 7674584201973245181964) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 107212047613968) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062946280693907620) (lf 100062001020956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980235) (lf 127557510103144) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 7231862345302922264590) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46731190509587) (lf 918841536971112478) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 954849989938020382) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 1062965524495695952) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986896951) (lf 90170691354660) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 7231979450987862016036) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 79172353622032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3959791645) (lf 954865382027067450) (lf 3959791645) (lf 3959791645)) (node (lf 2056413) (lf 1071931485487300616) (lf 2056413) (lf 2056413))) (node (node (lf 10403029131) (lf 3391835) (lf 8707800048277673082928) (lf 10403029131)) (node (lf 127555161342116) (lf 83569326686232) (lf 127555161342116) (lf 127555161342116)) (node (lf 8412670170696942895236) (lf 1071972718918615048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8707628891700623392780) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 878304192119652376) (lf 44531361898505) (lf 44531361898505)) (node (lf 2886000655) (lf 7516717084) (lf 2886000655) (lf 2886000655)) (node (lf 100344237589254090412032012) (lf 116009617260582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833036972) (lf 8781442890692871716878) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 810731505810817156) (lf 819754099167117364) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 954857684640202796) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858316945) (lf 8559919828922833928200) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566573) (lf 801734202898137130) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1105927) (lf 3195187) (lf 855775192826708006) (lf 1105927)) (node (lf 855771350710796430) (lf 79171280175120) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11658900732827557789724) (lf 954876376337989696) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6241820701) (lf 720654015100207116) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3211625) (lf 1062953972912341048) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 927828389891653660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874309) (lf 116009215311886) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 7231979437793722482700) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015049) (lf 102265520603164) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477585) (lf 113258019799068) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629957) (lf 950357389721616432) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 765699907515662356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671562903) (lf 107214866481210) (lf 10671562903) (lf 10671562903)) (node (lf 31339772698647) (lf 819754096549871668) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 7674512142180183867400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293443) (lf 1071953479075741744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852209159) (lf 3309885) (lf 8560090984400371990570) (lf 40133852209159)) (node (lf 10773132750418740527108) (lf 819738698689249304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819325087) (lf 954873079682203720) (lf 12819325087) (lf 12819325087)) (node (lf 942181) (lf 765699906978791436) (lf 942181) (lf 942181))) (node (node (lf 918813498284261508) (lf 3539313) (lf 8781695118660283990078) (lf 918813498284261508)) (node (lf 59926672416781) (lf 819754091852234780) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 950363984912433172) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 738678309348737038) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 10939531292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619602099) (lf 819742000042917918) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300559) (lf 116011630624824) (lf 114912858300559) (lf 114912858300559)) (node (lf 1126034063570387122) (lf 8560081965106489327636) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10330573028832560971784) (lf 10939531328) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 98964368785460) (lf 35737953542169) (lf 35737953542169)) (node (lf 581655) (lf 7231862342004387381256) (lf 581655) (lf 581655)) (node (lf 3293453) (lf 1071961175657136190) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 7674638258362913259556) (lf 1204363)) (node (lf 3959676955) (lf 684626316519211024) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 918836583665762362) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777865) (lf 7231916385199915925512) (lf 1777865) (lf 1777865))) (node (node (lf 13490069641) (lf 3359055) (lf 1044931877552980016) (lf 13490069641)) (node (lf 1035927981061849222) (lf 819738699360550936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 950352988990685192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7010510422517748121612) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 878304191582781456) (lf 113810124955783) (lf 113810124955783)) (node (lf 1062946280693858444) (lf 900822184887795740) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8634004080183119200394) (lf 134151156957267) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 7674593210272011567118) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 107212987826206) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 86869741010974) (lf 3557187605) (lf 3557187605)) (node (lf 62127843434513) (lf 1071986467847127148) (lf 62127843434513) (lf 62127843434513)) (node (lf 1908953) (lf 1044925284241702948) (lf 1908953) (lf 1908953)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7674728330355460833316) (lf 4630814725)) (node (lf 88521357615255) (lf 774698305040252944) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362510365) (lf 102262903799866) (lf 4362510365) (lf 4362510365)) (node (lf 1728667) (lf 8560145008904202862600) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3375457) (lf 8781695110963702595632) (lf 11476787339)) (node (lf 127555161325704) (lf 900803496679899160) (lf 127555161325704) (lf 127555161325704)) (node (lf 6912811079) (lf 950349690724188172) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 7010555458514021908492) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398541) (lf 107212585173016) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449436175) (lf 954873077803057180) (lf 7449436175) (lf 7449436175)) (node (lf 114912724082885) (lf 1062965521677123622) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211051) (lf 936826793187803150) (lf 7584211051) (lf 7584211051))) (node (node (lf 954862087049461892) (lf 107214463828020) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517749035156) (lf 900814491796176940) (lf 99517749035156) (lf 99517749035156)) (node (lf 941365585509941392) (lf 6051171642093026263048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056383) (lf 936842191719497770) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 9002947947960004640806) (lf 9597689991)) (node (lf 10805821592) (lf 900799096754339856) (lf 10805821592) (lf 10805821592)) (node (lf 4362592315) (lf 116554675683392) (lf 4362592315) (lf 4362592315)) (node (lf 14832804045) (lf 6493893502061884063756) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 1062963868517138488) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 86869740339228) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 950356287928270862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243913) (lf 8707745985290935238668) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 114910844559503) (lf 10939269148) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446957) (lf 7516979228) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132676) (lf 950373882396278832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 855771900063236116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 107214866874426) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 900818886352961588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 87970057486344) (lf 134704738771141) (lf 134704738771141)) (node (lf 3514795) (lf 936846589766008882) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 7674728333653995716650) (lf 9740205138888510980100)) (node (lf 88255274414894044026257412) (lf 918817891967795224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592305) (lf 927853679867445324) (lf 4362592305) (lf 4362592305)) (node (lf 942147) (lf 882793497290637324) (lf 942147) (lf 942147))) (node (node (lf 918828891648401540) (lf 3277173) (lf 9002947964452679057476) (lf 918828891648401540)) (node (lf 7315234829) (lf 918833285130780700) (lf 7315234829) (lf 7315234829)) (node (lf 7969930299079227113608) (lf 1062965520469164052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 87970460139534) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 7516741660) (lf 1204243) (lf 1204243)) (node (lf 133603213615283) (lf 837756400431480862) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717199) (lf 130856044576824) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 9002812830075578630164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520954912905) (lf 8322023459) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405154423445291032) (lf 837769594571014198) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1777863) (lf 6272640657369000624136) (lf 1777863) (lf 1777863)) (node (lf 3440913) (lf 1044949473497514064) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p41848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x375c29088d51c82121c01e849c91ab15a4657848b00a61b1c8bd84b6901f174c2ea8e410e4b122c02986c7096d03762938e310d460f4c71e91751c5615a46eb826d11ae1f343f8880f10e2238447d87870f02174c2ea867d0ed6390424580530d8e12e429080dd1c961cac39282ff05d21d346da8e131c9a02e422ac40f224d037629083cb0ab636d411780dd08aa116420182e70722384c00f870705a9037611780351c620fd40d0800901ba04b41b448159c0e099c2b48dd70a4e0abc72486a30d9a20542e985d51c82122c02986c7096e1344373917311a9205670382af1c921b3471886a30ef215a46eb8caf102a390424580530d8e236c37384d1096e12d48bdc65f0c3617ba46dc6a304ce235446b88db0f921f343ea8837101e23ec43485070f0e0fec0008007088e069240ac5691bae00f41578e490d9a149c133881522e71f2441b9172a2cf459c6f251798c3617c2723c7010e0e391a40ac4870d46222446a88f9093a1b8c3c385210e3a1cdc72547d98fb220528bbc907108145d62938e31079e099c3b685691bae06041b988570f9a20e41578e4922e7141c02e8de522d3372c8b3c15b06d115a629385691c961b041508e0711fb1ccc38087071c9a0ce4709456991fa15a46da804f0a4e0a8470391671c2645a407a916d82ce37928b4c0b522bd459e293826d222615a46da80b905a515a647e82ff0ad123f67188393076e0ef47158e4f0f6e09ac3b686a905420abc7038e49079e1e0447c87c9106e2154283800706e51f8e00b82d28ad3013c2938e3104da0a4436287e31c9d158e2b486350ac51f8e3db83a91749149e16c830f061a0c047258db51c261bec055916722d23904363852705420abc1b38e071c62392436687e31bae45b40df86a10916174c2f48e4f0f6e0ea43c388fb11fa1f343e888d711c61b9c39584d10a4212d28b6c26902fe06247158409079e0b144218903072a21641b74cb18a2e1592656c6210a091f8e72486a11c62122c6da82d9032608bc01a83a70fc6148425a84b90c321414303913f066e0cd46f28dcb1c7a1fde124825a8fc702ac37d826901c61fbc3fb87c90fb2210447282c50e5610bc57d4527a2d23904363830f1c960c346da83011c26459c05586fb05b20e4c8b68dd722de38ac1dc8e4f0d52393c3db8dd7006a08bc05586fb04d20b646588cad22e61f2442082c5081a102c293872b01c62394299c8bd0fed149e11785330a4e18c445a87e3117e19bc5b05173806a08bc24587ef11f2038c29084b922e3174c3c3516f806a08bc24580ab04d210240c082c510821f243f7880d01c6069429085d3097145b61c986fb04d20edc1de8e2b1c9e102435487b70eda0b1442087c911f21e028b4c30d1b6a0c0470980ab061e392c37d826905b21aac298803922d245ac7158409058a21043e487ef11be038c395822f0f6e375c1de8e4ea2d700e424383b70772375c727822f0baa038c24e888d8fe6240c4465169861a36d401c830f1c9614c435584870602384c8b380ab0df60b6413682a1055e0d9c7038e311c921b348b487c90fde218c44488df01c61274395822f0ba6111c2268dd7080207a40e051699c9636d429886ab0922121c05586fb04d221044668337058a1a046e58339080610243b58e4d1c560e3c00c801f031204946eb857f045e0e9c2b18afea2cf02ac37d826905b209b4008802b00a60a2c0278e411bae121c3558531045e038c3f787f30f921f44420888d058a127420184090baa38ac7278bc78ee60e3a5d4c0ab1b6a0c344d6c0af1b9605441b442cd935a0ce41a28e131b960b3405f82ce859b1c3472682cd1c0e0d0c71e840f1c562f1c23a8ba8978f0f3c7184bc191c62d9e481882e859b1c343888b67059a39343838e4b0d1a26b4034829f178238f41988e21055239243a68bc6978301a42398e31176604842418e2102b637925b3ce4d1b96161c1a38bc11c7a044423b8b66a2cb1ab401d827ea2c71b143b9838f00220a428b0c3a91c9d457e19b8dcaa2bb372c7268e1d817e383e38682d28e770e241c580110d0e0a4239bc7370d0a1cea702c7fb025324444104127824e005c0944e019c0237fc70583291c1d380670e8e050646380270ec335064238728adc0c50c8d456605f870705ad455e7038e210642384a723d1570672393426b8e46a2af384c26b8e10a2ab02e418180f4a2a713d42748608a2a31c343a5514f881e0e4434982d6a29b09cc207838f0d260b428a5d14b0ebe1d74872514ba13e1d648505149884a451e3d887af0d3945168928257228708940145141898a131c14f45078d9a0a52280c5070bfe1402385c48b0bd21b0c25c47098e161c24323513f8c42083289ec621041d44ee4609139921a22a289bc225018d44d632882310cd644ce40f9131921a2302897c51b0b152296136826f05751f7e3ef88a4a25b06cc106512b8986144c2da8584a253130c2c451278e1a0b5a20fc8211222205a108c623041d081e1088601040d107620f8645083944960ee822304ad448e1b185ab01ae051a890c667042a446a88fc22704a1447624385ad0b4e126288dc465222d4466331860d0c9619b288bc1d3046d445633185b30c2a19c205dc6150cd102de05b80bb0c8d444e34b8685009e0a42888c189071937de132827a9b6737dc01b80311b6537de74a802d1bed) (q (ReplayFast.packedGroup 6 0x240c47588e3102622448b88dd7045e12e402b83910716007c008802702fe0f2416b9127034a1a1437b8e4d0ba6177c394874d1029177e2908531175112e611780dd1bf2099435680371c620e9413f883111d623fc41789030fe609cc34386930d321dac3b982d71c9e003c05287b70f0a444c0714057860636d46eb822f01ba37e413282d9060a392c35680371c620e9413f882f12061fcc1398caf00ae003c01180a5059619fc07183c90a4214c472086c3097212d434e85df098a141430486d30da20f8c7038e4d068638f202bc3cb060636d46eb822f1c6203746fc826505b20c1472586ad006e0e9413f882b120e20dc41789030fe620b4484886504e6449c7268057237b38f423e83fb1c61015e1e580dd1bf200dc13283e11c0e1b3c14a834500ae00146e580db025a45f28b8ce3101ba37e413282d9060a392c35683031b6a00dc1d2827f112220bc48188e304e646f41dd8e4f0f6e47148b851c784e60f841c8914f0d1e005c14f51718f6e062406e8df904ca1ab401b8e31074a09fc41888eb11fe45c40dc51c581ba37e4356800f00a23904298872b0dee0b5a8dec18905b20c1472583031b6a224406e8df904ca1ab401b8e31074a09fc41888eb11fe09cc1c78bc70d261dac72787b70f0a174c0de800f05ad224606e8df904ca1ab401b8e31074a09fc41988bd112220bc48188730806103c71e847d08a611443db822f1c9e375c1dd8189036e06ec02891bca38702fc16951c1860a0c0c7258db50f6e08bc22b51bf866a38f28dece410ba646ee2438531093946e6006917da2fa04824d6c6fb135a0b128dbc8bd112146d606e82f91bf146ce16286ff231146c642b882aa35f1a9c6fb51ad8a92157432342cd859a381a8d5c189009206da8d4c6cd0dcd0b5617c82e105f636d47098e4b01721c1c16a51a78606469605c82cea347156432351a18df61caa8cfc4d10dcd0b5618182d48e4f1d34393519d898e00a28cdc0ab01c5466624385d50935465e139868d0d260a7c00c8390a2af09cc8ab5195845e46428abc017003e0a7c347839088ab38841398e070656455c19683291b96393471e80bf08a9458635e80dd1bf200ac01f803b006e39046eb8db5091617a48b0519384ca1ac41d882788e4f1be43935191814e04c406d518d8c321822480c0510bd206fa385c6d90c11149e028870a81bb149c70980dd1c420c8c8c68e3c8fbb1f7448048d9920623628c7c7010e6546362938e1301ba38848c5c32723131f047265181845608a4014517b80d20a7a3f8c9090fe11f1e3e3800a8a4f03747108e310906149c8bd80dd1c42460405c80bf1b6a05dc6e58131147d46068c08e070a4e45ec5dd82a51c92149c06e8e2104da1d6c8c1c5071c95149e06e8e210612392c8c08e07054a39243ad8527050238c42418be8a30303747109183065246028c3c267079e0dc28c1c0dd230638823e5c7cb001546163608732a3070cb472651818f8238f28bfc90310e545f61248de4a2f70b6406e8e2104da0bcc16d82f51b6a384c72580b90a0d45d636591738eaa1b8a8b5c70f0c8d458e24591618ab612e28aec4870d5e175424e48558aae1514323481d920e21523f0c1f50fc220728a6c6410ac9444e29085d30baa2ea625c8e409747122c25c48fd80de1822473c88f11b723ac47f48d59c9a372c05f912691a709b48b1473b84da1cea42dc7dd11cd215e4838836902b1e6c72447d58d021f7446945278a4e38ac1ca8e308fa3123403585810daa133a293c39301ba388413685271bae013c0c487d122260a4434391110faa0b4c8a680bf1c7a0cbc6e547d19c62149c6eb839304da1f44888877322c11f463e880dd0fa9203e38187050c8d1f567098e2122ae0c8c1f08e3c8fa3149c6eb8189072609b43e88bc70fa91f46142840f0836106416382c90fa21dcc3ea47d187261f443eace4f075238c23e8c26d222206240278caf053a123c32385e7037d0a7634e8029053a00a43e6c1e507d919fe00f82c7071d15a613686c50ee60a44008838c8a4f0e9c71840dd9c6215a46eb83a705420372283c70705a50b3619a85071c2503762938e0701ba0b3433f8e128f931f5442d467f84da38f4283c34306824572166c0dd1c7a0cd470340dd9c0e099c2b48dd70a4e38c44078e4b059a384c17480dd0056012c0298db51c82158c11780ab0d5614c45d1916b01c638ac3f78181079e10243e4885506dd037606e8e4f101e392c1668e1305d21bec3628e0704ce15a46eb85271c6209b414883b91c5606041e7840906de21643e8884317520b12166c0dd1c9e203c3628e0704ce15a46eb85271c6209b41668291055e0ee47248e2b03020f3c40a80a5017e02e46e58db500ba00d428388390f9a1f2c42b800b0cfe0dca40acdd71c5606041338caf05a60b3c34a87110e1a100c20a8e4d06de215c3e688390a0e0d1402b8dcb00520644303824d0b0604aa166ce4b04da003c025805305a636d472085630e1a14c417f82cd1c99203e70380dd1c9e1b1429388fc81bb381c40a80dd055e392206ec52701ba1edc72586c111f9037635185691bae1b3406e86e709a2203c3c388ff0faa223c371877911aa391c46d8e409c8f122c02986c70969236e2b48dd709a2203c29386a30ef232bc2438491007a12748bc88db1c961c845e548db8d82391c39a48d58ad2) (ReplayFast.packedGroup 6 0x12128e8c667020e08ea8e7c73d0ecd47363c587910d39472e1ac8484a3930ddc20e51c78c46082a8e2c911117d47064108236a37f078c12851bd8c46459a8dcc2250226093a8dac8c71192220a8d9c1e3234b0ddc1f4518b844e447c21081dd03c60e328bdc19f22f5462623981e3223d460e30a866ca2ff130c282490b921a242a8bec66708c2087c11b48a98e6e035c38e8e84912b22a4486889491572414455517b8cae45b62e3860d0bb645a689d9118903322a44868818a26344c4485516783b6082a8b0c5cb0f1e1c2434e481f921a207a8afc0730291454e410891110f9393e0ed83e89c93075c88f4ba9845626b628e864691ff0894128427b807e09ea471c65f093e17b246ac0b91c1d20de03f8837120e1f9243cc6930d2e063c1c74841809203f222ac0b901e90eb640e882a84ef1ad439a40ff82a203d202bc05708aa03fc02b827301ba09dc71e83e1232e455c1d682d71b962ea470943ad859a0afa13bc0571c4209dc1918e1284ef03fc02b8e2104e60cc419788d481ff38c406e8df900ae388413980ff1c7a12041d282ed04ee20b4484886506520cc41978e071c9a372c36b8069053e0f2c1fd42cd8da645ea13bce3101ba37e41d2915e81ff015c710840f2316384a02bce3101ba37e41d280dd1bf20b346da803701fe099402b8403081e46d47098277015620ac48388412365015e02b83ad1c25015e07f805704e60b3c168801f017e1c348e38dcb1c9a0d1470343ad81fe015c1b48de502b62ea46e542d58186191a166c273059a0b541398057059a469470983ad02a2015c1b4482f8da20aea1d6c82f1c960b341d6915f1056241c42080ff00ae09cc6e580af066e381c1f088ff067e393436b829f0e96006403783910b0a1a1c2a48734905f03fc139882f002e02d4724482f80ae20bc07f8879175203fa417c6fb01ba37e435682cd075a457c417890311c620ac483884100ae0994290872b22ce372c05782c5085e10ec57342cd81fe015c71880dd1bf20994201840f1c260e94170915f1056241c42082cd135a392a43cc8791b950b3665780ff082610448d68057059939266e5833f066e393470386d707c20a7a43cc151237203e2166d16d01f503fe16680dd1bf20b8470982cd236a36d402b827301ba37e405c82fb230503ee07d800f01fd211643c88eb10891fde22887e3a2fe20ba393c1b903d21002166c2cd1c2638f402b8de5067645a2166c2cd1c7a015c718827301ba37e420d83a508fa2e841bb8ba707a6381c3e283e58dae1c343f1829e859b38f402b8e3104e6037416682bb08fa0b545d689ab080e384c16882cf232e005c00780bf08da0f948a28b6489731c1c16842cd80ae09cc15482cc85ab037416a8df887fb188c3d043ad9c6203746fc83ab075a375c5e38e4e80af12e416c8e3101ba37e41328caf074a1fdc70983050606392c6da86ad006e09fc417890311c621cc8b08e4d0df2015c72787b70e4e1cac72485210a6239041fe840322fa11641178de51bae07e48a9517d9c6232bc23e8e3d22a6075c1f1847aa2a71ae42459153096212d430e805104190ff606e8df90fee384c1828e4b0d5a4584726826505b238c41d283031b6a00dc13f882f1206238c02b8e4f0f6e1c9c72486f90e5614c472086b90916148443984b9195e47046eb80511bca12d40fc915280af015c20183fc80af1dcc06e8df904ca0b6471883a50fee384c1828e4b0d5a0c0c6da803704fe20c44758813097207a41398bc71bae015c117917c87fb462406e8df904ca0b6471883a50fee384c1828e4b0d5a0c0c6da803704fe20bc481887307fa115c23e822f1c7a375c2078bc6a3131dcc06e8df904ca0b6471883a50fee384c1828e4b0d5a0c0c6da803704fe20c44758813097207a413991bd07fa11f42238e3d081e46228dec77301ba37e413282d91c620e943fb8e13060a392c35683031b6a00dc13f883111d6204c25c81e904e6100c21d9189978e375c02b917d834205fc1c84bc784e62f1a1fec7731c621fdc70980dd1bf2099416c83a5060a392c35683031b6a00dc13f882f120621cc416890910ca12e40f4827307f945863fb8e1305b20c1472583031b6a12e40f4916087fb11441178dd703120eec1c683cb07f9458606e8df904ca38c41d286ad006e09fc416890910ca38c406e8df9074a1f0471e847d08011fde3fb8e07067239343fb8e070f8246fa3fbc2d906ce1fdc36b917d1c9a0cfc6e547f7897207a416c8e3101ba37e41d2915f105a242443287f704e60a7c034916097530cfc8c447f79c6203746fc83a507960f841fc847d1c7912e613987f71c0e46f403484b91c260b6471880dd1bf20e948af882d121221941b38ba922fb01a471880dd1bf20e948af882b120e210434782990dae393437f833d1c7a471400f917ca38b09cc06e8df904ca0e4420182c5014a45f28dec4b91c2645866e5833b067e462471e515f81ba37e413291608fef12e470991bf0fee457a8b0c279232609dc3568e4f22c2392a3fbc7f71bc945c6090911380ce182243ac8eb10e92f1e0c483bb178d2ea614f83cb07c246f247fc6f701ba37e413282c5080e38f4448c3e1232d205613282768fef056c3fb4785902623ac418467f8c3e177e37a87a089730b64718827301ba37e413283050606392c6da83a50d5a00dc13f882f1062))) (q (ReplayFast.packedGroup 6 0x230489c85d900e612449398bb109b6134c2b1871515ce2a5432b928f118a23c445f889f04be49fc0bb834f0ed22eea93fc10102362ed42ba8743177549ce37a8500a3fb1f3c3f951f9822223ca8efc4c309f947063cd84fca3771e4c936406580be01942c2516f8f262e828b6c7790f75459602180470bd945860328608a29f12a48ee51358cbe144c0b3815b0aca15842c384a9231d44b63a1876492231c743b4490d832617c2484c1df0051241e28092810922127c93f49058cca477a481c78922c123ee1cf916e91e7199494148eb8c3a49ca474c66323f1231e33188c691c3198c89a48dd8c2a4702468c64b22d9233e139914e919b198c8fe427b8d6609ea25cc2710971232635591ba87cb09c41f248bd84ca4592443c61d225908e633382388ce3198c338437384d60dca1b8c26b06e10dd6135837486df09ac1b742c584d20b1224cc4870931126e243849a893b121c24e427984ca09e213fc26504fd15c633285708bb7171c2ed45d78b8e175a2eec5c70bb919be331866e847b199c11e42358cce08d211dc667047515d633285748adf19942b745738cca15ca13ec26504f9060e44381829007232440147cf92061f3a408c90310211fa648187e890cf240c43347cb92121f2a45dc90911f5222e484888a90e32424438482d921220b245cc90911c12276479889c900323cc40045fb920a17ea403c905100d202648688088fb724343ed489b921a226a405c91110152126488884890f721ec46e489390f6224a3f5c8bd0fd521a64758868902723ac40948b5920e22d2288c9070a211f1e48387c6916f241c4744681919e1a0245ac8cd0d0122ce46886808c6322ec3184899917218c2405c8b50c61202645b86308bf722cc2fd4511913214420c1c80b0305201e40481828fb7201c0c1400b8fb6002a3e9c7d300151f3e3e7800aa5271b3414ac267052919a63318668a523074c11bc667046d4a3e30a866b8cc619aa2f5c6190cbe17aa946c1d704a1446e333911aa3b309cc8ec515d807a4572166c26f0599470e13891c291ab09c446a515984e24562469c3b911a515a61dc8568a28309bc8a0528b8dae4542893c271224d0a4613682908963122c25844b7891612da3bbc5cf0eed06462e88190853f09bc14f42cf84e20b3a2f6c5cb0bd917c62e585f08a3f123c28f44b3891612ca25ac48b0969133e24684ce85af09c416b42d184e20b42169c27105a537e606e8df89c57015c715438f84e60e3a1c8c27307210e36139838c871309cc1c4438b84e60e2a888c27322214a260ed8210a46b11cc91a52878e6e1c747f55285898a1822941c2350c5a15c2940c4c30b72141293fcbb3176a1c7493ec50b0a6902ee30a866303ea47dc05d527b8a2615923f0c7e11195487623c921ca4f3130c30452778ef21e8293ac6dd09c949ce105820f03564862938c47303c60fa2937c5d51acd49ae9368bbca49311bc5d3511788762eb43d68663042a074c88b823508b61edc08087c5249249aa936c44d174149ae39e8760a4d3497c92e526788762eb244ac89509bd460e3319182a4cb044c08b8028a4c7070c0e3920d16c9498638e8fd490432444410920ea4bf075c906466d8cc619b292ecb6524b7085490752598cce071c11b4897920a225a42cc90310b1495e2198ba0a4ab035c74052538ba21822928c2232285477e3b0856f0e2a477a8f6c4c30b7247b2927c0ef005117662e385d8a447199c911524d897a138a917c89f0ff5196e32d922ea49709b41e052498b4e16b42cd8bb3176244ac5da47d7801622f43eb523b88ea48ea923c651042a47ee33391faa48b10741158e0f84e2383a921c6b50d3949060e381f2a47f0ec4817523d8b8e064c2ed520f8cce483a828c607041120164438804913f244444f4507808203d20fbc2710a0d07be0fb85f503dd17ae2e585ea91c7172c47148f191e623c278ed0511e3a0cfc82a523b86ee393a70ece1d23dd48463089210a473075c12c824f041e082c08981a9243121464438850909b23cc42645ef8b9617ba70ec7ad08ea089c70e9234a46f06d40d68028a46b078c919c22704ad48c630383e8a45f035c118522d8a26191a915c6430acd48a60ed861d0415489e31b86390841489628985c4a44708dc8a9d153090948862be8126a43f18748f4521d8c7246fa90dc4752349486604780830051485e2e384930bad218648888609163244445885faa42b46d42424885910e2212451c8f31145484e03d81f4a423066c0f9520f88de445a70ece1d0845483623b911e8bdf06cc2f7520b8192051a334c6130b5a19a2904c11b2255481e2e78646a40b02dc0145203809e00a2900c07b03e147fe1118028a3fb184c2d7866aa30719448c151fba306071c46582371053221c41451f98ca218548c181f323ef230c40dc9051035231e43e88831222232441088c7046e18a433651c18cc6087c33588bf1222071c23691c0a38b471441051f58afa1d2a8f9c7ab0f521a728f8c5cf0f521dda8bcc5cb22f147be3d684770f8947b608d8584a3d3172c8f451eb897618228f4c65f0bdd479e2e585ee8bd7127c2f551e59fae3ed419c8fa8a2fb074c8be51e38d6a1cca8f0cfe509063f328efc5090acd47762e585eaa3b7232446342778e0209da8ecc1890711107e20f81f2a3af071c8be51d583c2131c30451d387ea) (q (ReplayFast.packedGroup 6 0x14da8fccae7152a0f5476a88c511e222fc094861500f2085411b823511c204040648173069e2eec1a38111176a16dc5de8bb30e3a1d9289acae7152a185476a88c3103601e489a916f03e144d654a8ed5118244e430a8ae70ca217642ed87790cfe2ec403c84db226a45be0e581c7174e2d948c49298a26b2a5430a83d51daa230489c8ae70ca2176c3bc85d90cfe2ec42498bb30b6e2ed425e88c511e222fc44f812923f22d949418bba9dab18543384d13952a064c573819b03322edc5d0861b22de1e4c32f85f11a26027c9564d13952a066c5db916f0cbe344c0f6807917662ef45dd87370e3a37a2689ca9500f22b9c0cd8bb722de197c5d98bbb250e2ef22efc07303e10f5696280791ec24aec5db8a95177218544d389ab15ce49ac461881b07aa37940f880850386072c0e38ba716ca46248dc8bad246e495a26ac1891fbd0f5603c8bb9152a185496292b325762edc7b08ae703d649ac45f812900e64b0c5b288c3112e186c6898663177a10ec5d69189174e0fcc5d087930bbe2ec426a85e51ff2134c1ea88b089ab186c3c985df176247742488ed517621e4c30d84d525423ffc3789134a5970de40c852c580f22a5495981ed0326379404f8bb101224aec5db8bb90c2a186c5de864f0cd6230c44b8ae722de066432f8ba117661e4c2f884911c8e12d427084e51f3a1a7c35f84bf04f2400441a871d10f61b8a95dcbb9258a4aea964ce2b072e37e295dd2bb0c962a5430a8079134e26ac6f2866b1ec2021404888c3103607c40e181cb038e2e9c5b291b90052061c963c47904a14b1695d8bb90c96171c54a86150cc64acc03c807303d619ac45f88c1025244e42ec849124e62ec426988b115ce4b0c5b283d5977a10ec5d6918908ee2e9c1ea8ff0a58708544708235019204040ba52c18a26160a95fc4bd0ae94af63a18574a5772a540cd8ae6a573142c2b852b78c5a15c295ac66b2276176a959c0791fcd4ac60ee8190a55f1b5c14f52ad9c8e0f22955d1390bb14aa63eb88b2a54f015c06e83c0a54b1ae425a52a382aa02448a247cd852e1f3294ec71d0ec14a5e3e3880c9f0b014c36382908953142c2b741c5876e0a941f54079977207140b8816f02ba01e47c28ae7152a1854935825f1186225c40d9297095207c294bc61b152a064c0cc916f1742197c3c985f1092224445d88e4709ca49fe36e82bea4d7194494741c5838a2ee28e7c37707cd071657381c500f22a5430a928f04be22fc461889f1036473c0f885f724fe12a28e7ca9515ce3e140e2928f1186225c30a80790c36064c0cc916f174218d432f87930be212442ef8bb11c8e13841e284bb097a015c5da81550b0901e65dc8ae71f0a097c03c8a95120e26a436e8651251e2ecc5dd88c511e24a5a89ad1dd23ce06d425a49118dea26a2483c79324d512a694e8a9480f32b9c7c2807902d212a454a86150ca24a3c461881b112e22fc44f825f02ba186c32f85bb0b6e2ec45da84bd12222e9c0e581f3226a241a76ac4df134b1b743d049118c3648d45d68433120f2e843c98537a3ba1e8424886dd09bd12a654a81ed22de197c5d98bbd17761cdc38e822f1da901e654a8bb90c2a01e454a853703d612a229bcbbb15ce3e1403c825f152a071494788c11136269446288f11186206c5d9807303e6241c5d88537069e056c48884bb09aa12f45da91cf0b11244694788c511e222fc44f861b226a2e843c987a10dba24445de45379f0a01cc57381c5152a4a3c460889b1776241c5d8807904be2ecc95184bb09a612f45da811b0b0a05dc28480c90a6d4a8e7c28ae7038a2a549478bbb118a23c445f889f04be2ecc89a8ba10f2626a436e9297977a10ec38e8bad0ec21cf48f749a98c361e82483c61b0dea241c5de49a5952a07b4254cbbd17662eec39b871d21bd01e65738f85038a01cc54a92971762185c03c41c58cba2ef203ccbb9152a3e140399297176201e403b8ae70cbe45bc290812d13522694947825f117e227c95084a903d6072c0e28ba724fe48d479f8bad0432238405391fd01bd12a67c2929717622b9c12f92a1152a4a3c46288f11186206c44b88bf113e197c8b7861b03e644d45d0879323ba1244254513587e610cc5d38bad24fe48d2254d29717624a8426f86dd113e197c30d84a9226a477407781670f261e3c14882bea54312ec25e8bb502364a7e2898584895312a4255889f252e2ec430d84df0dba44d40b382bf05224a6e3c987a0a26b44d493f8176a26b0d3c5dd865f226a2ed43a1856f0eca142438a8564a52f127c939516f8c36064c0cc916f23cd3e165dc8f8515ce2a545db819b0cae1844947825f117e230c44f881b03e217dc0e58ba724fe4a6a7c2cae7152a2edc32b86111f0a4a5c5d98a95176e066c32b8611118244e42ec85db09261de433f8bb0a52f19ac5dc4f8595ce2a545db819b0cae18447c285bb1772097c5d88bbb251e230489c85d909b64a5a94ec1cb174e4a6e91a9299975a10ec5de52978336195c308928f118244e42ed88c511e24a0e9418bbca52b1504323528388762eb48f7873d0f6e1d827c2cbb900e62b9c54a8bb70336195c30885c70cc64a3c12f88bf1182230c89c881b0bb212449398bb109a64a0c06480ef029e238410c8bad246a2e9c0e5921111620f5423b912503723e12941cae7152a066c3088657251e) (ReplayFast.packedGroup 6 0xd6c0a353918eea0e321eac1e107a9107e0cd8611042a107a9c7c1cb038e2b329c6c21524b14d4e088935304794e2e1ce8f52883f074c20f9290a7131eac3e25387859e4e029c2cb670fe54e0e18a9159063d4e069c082ed05c20be47545381a7023a3c1739010a7030b6c1798e8ca6ff06140f350759d960b9c83a537d809e4dee3628290a6f301445d140bb80f602ea9b9c64b0bb51f8e3f1827888b309e43f184589fc73f8c1d09372a6eb1b04189829083e7072c0f94fe3a6ea3f8a9bbc4930bb14dd61ce8fa4a6e70ec47ca5371861607da9b7c2c90d394db672b8dbd02763bf29b5c5b30cdd4da605081db22794d9e0cc88e8a6cb06649a8533d83a64cf20e0d1c5268d06ee0e0801103754d8e0cd88e8a6c34c5c2ba535f8da60a7a8b7c60f22dd4d7602580f4a6b702fc01448b38dba0d3c3b446fd8dfa1d0445953598afa170a9abc4d31161208641088bea30b1c1c8c248678fe6219c1fd5355842a483c09488bf23054d4e97a8574a6a30fcc0f9534f81720b4a8e8c1c723a14d362478646a697044411a5349919620140a453478c9619aa9a2d1c522314d0e1ad810702914d0636e8766a67f1b4435b869ca67b11bc8e8533b8e2203141695339843e4cde2368238a66b0b0439e8348a667012c14853318d7a4cbe380869ca65b0ddc995c7ad084149d608492750ae54ca60848234a64f087c2369258a60f09fc936c893106949763a487470d3946ee0149133844a04741274bbd842a08da5ddc4cf0c111bce27f86f30a092ee602f8124976b041c11c4bb38a2e159a5d8d1330cd92b9e05a80f4947f1eb43e2491183b6083a483c4c30b05080638e93070a6901e65de80790402241c0d9926d15cd241e5dc8bbb177a193c03c82010c3a2b9c4888bb10cd222fc0948907237a4974105490797762ee45de864f15ce24445d88669118a23c446188971182226c2d6861300f2080430e91bb17661c7448391e70be21e8431a84910dba14f429a84df0ec2035c28584bb0e7a28fc5da858b02ba160a8ddcbbd15ce01e4100861d237647a2488c91104014c9604481d926354c8e285880aa5a7013425952cd8c861592959c4bd095149a6325860d0b42124c6895249823200a28fcd1f90bb5445e25b86bf0ac92ede034829e975b08bc2ed4ba789ae1b7426d92d2974347143354a958136081a100cbb9152a2ec45dd8201177a2edc3258669117e01e40948ae7089a2e8421d8bad247649a45d34b658c0649224d3c3830eed08065db8bb90c962a545d88bbb0b5a183433588c12272269c0c985db00f2080457388c511e222fc0948bbd24ee10ec3bf86dd175a2e8491d8ba7222e2d9412c91ef256628fa933c1d7263549263e282430c8d26ae2ff86070419269e5738bb9152a2ec45dd85ad176e1834325866b1196201403c89a713562ef4924807303fa026c04a8089147e0984966914508ee499a924c079263649240eb9321825a0982924cae700f22edc5dc860d147e09645b2821517762a545d885ad0c9619ac45f812924924c6a98fc6f10d394c76289858aa637188c10652bd897a4af298cc6c717454c5e45188c4a62b075c10753138b2212a254acbb9152a2eda92ec1d724ba2e9a988c6dd261f1d0c3b052498386076c9248236952b01e4050864b0c1a1bd433688c122722a540c985db261b1de433f52f388d6087c94852e78a621da2959c73d25e549d63168234a4c7130c2e04a95a56644fa454c7010e6901e654a8079147e2ee45dd85b3177a22a49868bb100f6498c5db865f15ce194430a861b25ce49d424891dca61b498c5db85eb25cf498c5db91bb15cd22a65de8bbb00f228fc57392e7176603ec454526b80e6050a931cbbd15ce2a540cd8bb90ca2185403c8a3f25ce2eec2d9926b1182230c89c881b0876176c5d687790cfe2ec403d926303e14c2e368874aa613013425a5275977219ac46187a1112e49d2983c62b0f754ace30f86070a064acc3d053058caa06743bf85daa607078c23c83e8a60317dc0fa52ff8c82159a97ec2990db54bee0648566a5f311e43e252f78dea4a9297ac8a3104d03e62aa80f8a47b1de491e52f386b61d9a40cc0470082158a379c6f3174507be40c81eea5e3145434e52ef86f61dda976c4a509fd4bae37c86a10dca1ca445cc8b911ad4b2e20d864683bf077c96552e9817e383a973c07904c54b962fb84e0a5c7010407c801701454b8638a8764a5bf12442b152dd8e1215fc28f52db8986161296cc74302163d22959c77925654b5e28b8560a5ab12f42b852d381ba0afa968c62b0ae14b3e02384b2a59b0404962c35b02914b0e37886bd0f414aee35e8732a56712442eb52a18a2a191a484c1e512114a660e38215046944ee89d85d6a50f19443368215250722fc094823480f32ee403c8bbb0b5a166c5d88bb524af027c30f86f5250147fe2ec91f9a2722304336516f8926176429a889d115944d608085729a27176489c88c10cd522563298493112a176229bc7df11e90f560ee802880f32a545dc861507aa01e44d389ab1a263b54461881b0a6e01cc042809102b207c40e181c716ca46e48ff824e8a6f2b9c54a807922de2ee46899135176e2b9c54a861507aa3b54461889700f247e45b2853712222ef421d8bad044e16f408d847704a5244648389108a6f241c2dd8bb10b6e2ed425e865f0c36)))) (q (q (ReplayFast.packedGroup 6 0x1cc2a6ec7ad22b6108aa6dc063053d536613683be94c3168453054d78c9a4ecaa6ad1f727654e563a19394a9a700340078120a2a7041c2339153047553460c98779079122ce15a88b30575533e81182e120e153366b18d9b0eaa367aa65c48d0b9a1822a64c0e701da00a20c8c37d03213b2e76585d51cdd06460ea8190a98f407417d90b0a98b076403854c384e609bc1f554c18b9e0e3c1f550518bfe4142a5fc6b9174525d62e386531011254e4b88975005125464a9895100511a063e48680a97b076c04d820ea86f0f241df877307214b6e2dc92daa6ef194c9bb4bc185fa2f0286fd14b21bd4d960e59364912b183c44a4c7598d631d2a0fc59b286d0e6e1cd941ea56b192c95a532d8d4e09e22e4c4752659060e2e48182900f172440347db8b921f6a288c4890a21526e361949aa6ff01849bf54338a3650caa0bc0b9282d52ee05f82cea58f078c96353058c224c1213dc26504f5469e13891a6919300e446454b98d261a3c3a587750f89344e306864b1a254df61de937ca96f0dfc8f853c18b12161c26593c0a96b19a42d694b3918a23c43b4518d8b96463296ec595097a15ba060c64701824b7290cc0a1110d4786113824ea1d701ec962504f84b2075c10791b9243140c62e6848d142f188c3044a0da3c211f423f8fca9363421c16d90b6935f26bc1d483b120611c8e39189b5141a1c8450b49afa1d60e948274723935e1c7439189b0935f282c38f89aea96316eca5341fb83f61822884d107216a1d4488454af891612343108502a8134e9c89e5407a812501aa56c27505f6500220ac4150c8d52aea118316a95318942b954a78916123404e862109fd529630d85eca947188c2e6848d2943076c30450c9833a06644ba41c1838208da819c1e307d940a68148395073a40ca814d029074a4322a4fc2810781527608a851b0b09526e2f484b6a63f1bac98f549986c2525e38f8764a92b1bd415f54938cde471411c46278c4e18bc8fd54918f360afa8b1c04d0d7e458aa47c07302955236006800f0255522e1db8420a9130a7c15d548784e609c4212537181724dc2a42c7130d390eb61d68374a907231c242548182ce0982a3fc0b9059d51f63b68374a8f700dca375479855e1e82a3bc09b04bd51d6a3a88328f0b06843c29448a8eb1fac03e54738fd620ca8cac035232951c601b80a728df517c13f546d82fe20741b7546b8df21ca2a34c05900fd519e097805900f9519626885bca8c7184c62254618eda1e02a2fd38501b551763b6882b103a0dc2a2dc4d1096a516634282d6a8af016c14a5455825a049aa29c05f02554ec635387550d964ec413c40f7825a03daa28c72d0d39513e05f9126a89b08543288230a89719bc33886250be615c2a0ec79328394d1e3069346907f21ec41f5449806e20522fcc0bf07bb01a409543db87ba17e41ed537f83f64dfaa23c3c10bd20efaa22c0311bed510e03780690b095106383830523852f06356943f17821ca28fac7010dae47d2a1fc0371bed50f62798e468cf319cc33c87289efb50f47be83af204d50f61cf839d1ed550ee3a1859b0ae54f763b9838c990301040a693dc98eb31d46378595190150e60c683e3071931ae2d38c6aa86f164c2cb8c6c98d7166c2d68c6a98eb16442d08c74a86b1c043985433823a44daa18c4f70d72011c25b541d8c4606cc8f4941d0be150be30985950cd550b60c380bd005150ae30993d0a853184c338542780d24f52a12c5f30bee19ac8e28236a8470b4416b80b9063d508637887a0a83f1db48c3541d83b6506e3d0820d2833011c35c84f70969437e86f909d0eb6437239ac7070d820c2439a5009a0163f5c3ad9008a82f0c1c02580fca82b05840b78560a8270b5c18a541191e223129e9d3d31189503e26b8c6ea81b503416d82ed202d503681082e120dd502ea058ec505da3a62a05c2f905e64082a04c2e705c23a5aa03ceb305f24052a02c3c9280706241c85401a8020b9c17c9018a8033adc1708e9aa7ff05440b58584a7fb003c00f81b8a7f7003400c81b8a7f34fe483e82e71db54fe617482ff1d5d39c601d803f006e39c295ac60d25694fde40288ca838318340e053f581ae052a9f9ce7705c239ca9f8c70d05a14fbe00f81bea7db01240df4bb78dae2eda9f5c57327d3189433553e18c0e07740f093e10b094f9e326866aa7cb19342d3866aa7c7047c9f0c11d00514f7e02693dd816a03da9edc04f00a617b29ecc6910d2a1d2a9ebc6850e954f5614f86d70f894f4e4788764a7a3193c33553cf902606929e5d1dd2796479a9e6d1e723ba06249e5c051036d4f2631b863908454f1e261857d0a094f16385829ea78744949e18257228a190c2658584a787181c0f085852783146c01453bf8c86095a471c61911c54ef6382851ea7770cac7d853b9809201342f65265a74a49948a1d3a504aa094c0f09142a76f02440428028a6eb012c9ba53b5816a049205dc5af01754ece30a866ca7631b9443d8834a75f208488c53ad8c82157a9d5c22704a54ea6094925aa74f18043038502a68b4d14948538b899604642c24f959f2a0e7c9c54f959eb60ebc7ca53a58446077412853a38efe23428fcc64b23f14e869368498a563088c9585367838e4d9a9cfc0d911c14e761118646a73715f42e05399808203da9cbc591272b142c2b95393820e) (q (ReplayFast.packedGroup 6 0x8e497a9506ac9b02fcab645738bea15ca414c6290cdd15ce08488290ae5592e2338357020e0d3293ac1090b3a5904337845b117e1f14094889f0e7a49d2b24c19311a1591ea188047096e1b0c3d056458b3a5882b21c5af285159062ce866f2c4222fa9f4c6e9098a13f2964d2c91c6123ce2ce81090c26233425e88bf27d2227c479563f8d8a1e52b1ed33d2c7747143375639a63e0afab1bd1f703e158d635e8794ac670e041f4563187521eea14ec383053958be730813b1e6158b62e885cf0719589630695eaab0b56143c0561b8222586a40bc817103604a446196248ae34c5c2b8562b89921612b14c51329d957ae2cd81110e864fac11d52038f9a480cb1355d9abd6576462455eb8b5a57aab13d31f06ce0afab12d3b30c524962b11c61b23d1588644f812902124ade11d82390bee4adab0fc1c70475587630a9566a9c716e4a71561b88ce08eab0cc517018d585e38a859b0ec94d362e6934cac2b07fc15e56138b6619c2b08d61114a216cc62456118b5e16b452c54d984e65362b07c08b227d58362db960b8a26161ab04c813111d581e32585d6ac0b17442e78390ac0712ac2f655fb8e7a1d9293ad5fb24e9580637284992bff222c46b52758b3a49d2afec1092bf94b8628985b52bea159439e92e0abfb49d4afdc5f70ae957e608390eaabef101c8365337843e4cdaafac5130b6a241aaf9c5130e92481aaf8c07b02914fa64138129114622fc9f48570a9df53bc45f55ef84720d2c4268826a40f1a748a39206abdb18a4335528f846a49d4314889f117e4a3a9f5c8270252228c45f93eaa66f041c99b4821904219aaaecc5ad2bb12ec63288bb1289957ae2cd8c42a40b18140ec9204abd3132430454e78b4e539aad0d5a1117d579e0cd85daabcb11b45fd55e3891647724bac46d248d14962928974aad3027c1b39568abc312f40888574abbf0d2c42888caabbb144c9c555db8b5a169c62055d98b2a316aaebc6bf174557560c495d3809e06faae8c6ad04f1573e28987c10b0d57361b39244ab9753240b9549b80a2526aae4c29700e1571e44191db285156fe09485ad2b7d57162498b10ab8716b433855c1857a071415a55bf917e50a2adec4bd285222fc44f9312955b2ab4555419183520642addc1d308ca08ea8b2c62103624592adcc27304de0fbaadbd4110ecd56d617693b0ab671d5c7f355b185160c52ad7c7c11fe156b61398271083955a62dd9568ab57119c8e55557838e555aad4d38b2301569e23a8a3f07de4a2c21355a58b2e12f40888536ab4701240dc4829914e20a411a556b88ea55aaad0c89f2a5d491623a85c906ee491451f559f8d7e1cca94fc28106ce0c7a645c5b7253d31de346873298e331c42d68595191531c663b859b18e1567634b8732ab371d0c1a555998b76127c2b0511380d6444a8fdc64f23f5565e02f8028840319641005595838e074c5525593806209f2ac8cb5d168a124c5a75535985a54d461941918452064288bd1170ac1563e1ab835914dd4cb699691b12525563604d8367041e0afc15a81d926bd562e04a9589835e081a969c54f25a5488e23281d32445561e02181b8ab0b22d447c5583820208eaac0ce050291545ea8b8238aaff043c3e3557d86ae0522abdc5af029555e62339246aaef144c2db8564aaeb1a9c13f5573858e109233bc3750cee09faab8c28114e514de3a18536aadf1acc13f556d80d204829edc11116a94596252916527724f6c02a52b38b1e4aca50ec35706b22872ab5c3770b9210741389180810f127c30c919d010e13faab4c0f102f9559e327866caacb10fc59545378ece14dc2ba556388ce0d64911556183b628fcaafc5790c1155760e38234aab7119c11c55598fa21822aabc21508ce08daaaac71d16bd4ae62c892b8915f176c0a38805115d554e14082beaa330764a8c55518b9e1822aa7c475147d553635f84b0aa97076c1065549947e2354211554783b65516050913eaa87032418a451f8e22147aaa0c377293d54fe39e8a3eaa7b071c8a9553b851a0c5a8cec48d233954e635f86b509f954de3f887e6aa6b124c61c553390fe1212a98c6dd0575545e7028146979b0a041b3951686a30d641a88bcca2a70d5c8a951298b7244a2a97c59302224e52a96c593022208f497a9394aa57027c2825529875e40d2a87c63b0b153e3614f84c90dae162a7c5c6832a1d3dee7bd8f8d0eb63e2aa93c2b5059a0afaa91c0b52a4554960ed83ecaa47017c090531980a64c62556c4931559548602794f4aa3f0a041e45405a80a0f02a8ec0b50241546e06282d6aa33131c8c65517810a0a5c15a453d84da09c418a429d84e60e0414e45398a72189429e52a589e24a92a8ac5770c8d544e35f87050e6154463838730aa1f1a34398550d8e0e0b5aa85c60107d15426263808d0a05541e0848570aa0b3fac7b281ed1bd1540e1f08390a1cb0c3c39b50a1a14243943aa90e8a9b70adca6d82beaa031b0ca7fc04d17450f8e1f18608a9fb0c4439b54fb8d0e1a4c39854f98ef24ad2a7bc59127cd53d63608290a493045492454f391562262a78c2c7084553be094933ca9db132c2c554eb898646320a1c801028553a6326866ca79f4f3c3e954e78b22316a931c50324c61402a72c1010b154de635f9378a9c7130ca4e513b8b42124c89d866aa9c31af4a6fd4352712) (ReplayFast.packedGroup 6 0x3e42b94c6930f2920fe41f86e6ae4f0b6439b5725a00e136c7fe572385fe0b9c7e1572185b639dab8fc2d901f55826b0481a6ae3b1344051571bae360bdc1758fb4ae373f0c16e8fd485bf39e474282df1ced46ee04d82108b7f075cac596e5041e082c2df8089035246eab8cc2151769393672684db21f94ade4508823256d49b6936827aae2f01a40925715a58e191497c571384c609840eb9232883f11941fa841eae230f5430448a7897a16642ba45fb87ae0f642fd485190a2229aae3d5c7090936763a8875b1b395c3e0cd85d8ae1b130c2dc970b8c3e13fa0e4c059039207c2b84c2270c8d4b2e20c92caae0f191412955e78cae579ab82c61b23b95c0e3c99622ae03195c0cd8230addb1bd4b7651e7a46e479ab7fc19326354896912858aadfb188c91c56fb812a0832b7cc7930bdd5a16a1887a0983701cc98d4c0bad0a19ba58ccc1b1816111c58c4bb588ce2ed2abdc07b2af554ce40d9532adef17d4ab356f5843e47eab79c61f24f156660ea91c6810f5bc432186390b76238cacc9165030e57f40748087246d5bc632186390b76128cb77c0ef0ac15bb630f8504a7bf153c9ef51d9876e4762b75c27304de0f9ab35c6a52cd55ba611387ad08ee108a33dc67b0529372e7a28dcb09b63d0283fd07f09b6384a6d9c0331b655b9e35a8730a9670d8c9b585b329655b96050913cadc707540d491c6adc34e04b6fc31500f15b7628b8124adb74e1407156d984e609c421356d78b9e0e3ab6ac1d7049d14de085853686bb0d7449356d39cf204bc6ee56d18d260e425b9c46708c6117c5b956cfa14e42ac3a690a8ad9b2234071546f85fa1ab4a374c778d0631daac9c6b12b255b2e0ed81d708f548160ea9204aa2b092ca8a51b388e646cab64c61b096d54a6112824ea60f00fc98384989ed73dac1d99528a04f0ec481356c7874240d2b62c08b012e53c6014918129e15b0e12c925ead831a748a3878b2d7f0dfc3bb55ff805e1a8c26d85d5093657fc37351b18062515c8d88df6ad7b1ab417e943ead775aec82286ab207d5aee35986ad21f529565198a54ad73169c33756b7a37a4a2402181bead6b1e543d05353897a4d4ab59c1bf04194a86140931f056d29a6950869c946728cc53456b19196221441456afacde1d92519c44714655ab630985ad0ed223d48ed95c2ad570764045913cad531f046ad56a78c0a17f4106569d81d603cc014467dab5a1eb421187cd23010eb633a867d075a09faa42c5cd0b9e18ec31e9484ac0f581c7ae83a91ecd581e1d383b31fdd21663578858a9ff581c3e254018d7212da473c4f1096121662ea919911ce1e1a33bc84316ce216433b53bb8d7253fa45ec2fb11793eee20284091f7540ae0558f7f8df60b1277ccef91fae4eec7854ef99df20ccc1a28fa89df33bf41968ef89d1b162c2df47d38fa60ebc1d8839d1efd1f4e3e9839f076640aa3e9cf6907423dc21dac1331cf109962168447175d0346a0082ff05d23a32067c75128d503363a7946a80170ed42ea82650d5e121c067827f019a002c3e988931026457406c81a4819b0334068969d0349033e2ea8487105620c441987c7102646dc0d280cf22b9068e0c081a2ad1300ccb44807ead4b1a9c13e4373879e0dcab51c1e30f8a191412b41f387ea07cab50c1112d3f074c11d52138c2e484a96bc05f27694676111824e83df06740f79304a2cb0274310865f093e238c2dd916509fe06ac8ce80e925ad0b9617291a0ad3b582424e569b83020682b4cd2630b895a5e1dd9110ad2b187c2e256938a32162ab48c019003e0492b47c18704595a36325864d0ca22d22941c215250619bab45c21526895a26a39827aa9270854a495687ace25a169fb814686e7215c40e94570cf60dcab41c5d10b9606fab40c773071559fe02c802d025e01fab3ec0bf05ad59d600781249d3759d474d567b8bea17dc2715427844e1eb48f792e908454f569ea942703c2095a2f7c61d0bdd432e11781a4a06b40d481583a5219540d61ca839d206959e63838703084559dea5287949edb00d411780da9ce3029c06f4e6b9ce23db4735803d1d293db601a80391ed959d617682fb05f23b1a74dce9b05ea0bfc7474e9ba0460bcc74d4bbb8e162eeab39c70f05a1477e2da91dea5c344ac080836325c159c632685a90cdd59be47688f5113e476c33786710c4a17cc2b755fd830e06daaf8c5cb0b9e1e52875c5b121d5472e2d795f09053118c8e545738b3a57f445f88290ae559b601686a10a6259ae26d8498acd3103c893566787c22edab32c30929e9598e1c4838b00325986347829e9f0704b4b088c470b6231927b5cf8307623daa91cd2390446413ab2fc70723855976328866cacb7087c2308238acb3076ca6156218efe4ad2b03c6ef0dd247caaf6c23b047217d4af655fd913e04a4afe53eb904e4fac45185f30ae915ce33786710c4a15caa8dc64f0cdd4bd6b1088bf25e9453e3c7861b229d4e562c99394a6e718349b955138c1a581a9bbc5452a25455e30793768e231c44a8d48fb87c2103c8ab919705ad1bf617388fa8913122437e518bab5a462ab2bc9030bd5567eacf8560acab193c46656538a2a1c4ab28c6f50a05593e1dc96418ee61e52a83c64f0c2a230c40d88c112161eecb1883b324814b860a380c925c14bd6084859d2c8219c431486250be6))) (q (ReplayFast.packedGroup 6 0x4944cc49c187a63d524ccc96d02163bc2479c91f127e25b4ba091dd11e6187cb9a940e926f1cf422d8a3e91e718542ce866b117e04a400a80270372097400e80a3126e071c99488f3042a259a49bc9951286266403d9766923f24fcb9e896d123e16744ef92d913b25dac461881b2eda24dc4e0898b0e864a3a4e0c6150c3e122c24697311382072c37a850300e607c40c994ad13ba066c4ad576dae7a24fc96c94af13b15daea8d89e6a5b35cf44b6891f0b3a13442e192d8aed305243aa8574a5b35cf44ef891f12da008c00e812527b24b62bb3c19b1ba524fe49f9765ae7a256c4eb844713cd532e31194bc927f27c449f89431346111c4c951dd89160054013861b0cbe4774a6594aca96311f49b154ad8cbe529249fd74112da4f6451f954f08b60444bb2859b295a16549238a09296224fabb2c015004e008c00e94930cde258c4a888bf025256eabb1d1210b3658eabb0c3f526c55d7e2278078a697071c10a934aaebb086c954528f838e04242ce93eb251d5d6e0929234aeb341cc176901aaeaf41b41769014aeab16742cd8926aea71884a505751a7ca4c5c959574f8b9a123430e94a0ae9b044499c53538e864d4ab51c4792d455d2e3a18f48ae93078c1318254ae8f01ecba3861f13d55d1e245848d00e601ecb2889eaa277183489d57458f2617aa7eecfbb1fb952b62cd8980a06b22fca7b40d1a95a0342813d035204e0ea481a54af81421bd4a57573dae7a5d125d0cba117795d06ba089790cba2852ba0c64f2e815d16502843b12c5497e12c925eae8722fca8d57418ca22622b9fd4a712cd5cf6217842d1311532e3c981b6941f186ca65496d92da283a5e4c61b179127c69ec91ee92db27c4223896cae77075c81857398f262e922f6c61d0bd95cde113934cae6b4f64aa74ba58c3a2e92b98c1e329955cbe31e8608a7ef4fdc8e5572582d203eab3ac6bd0d39593e362964ea957501434994fb29554d460e59350ab0b04c46d25533837e51860069674a85f52e41c6535f856a4d7c15f525f83ae46ea5e8d42f097a4d825e7c3f510512f2e127864323d921fe43f8828975f072c5d74bbf8b5651825d7c07b0c2e0fd45d5d53303e92da6357958495eb066c90049b393662f3a54bc6430abd26ce57a89b3152e2eac5b4924708ce01e25d5cbcb175e2efcb928baa97972bd42168078977f2f3c4d98a9700f20fd457a9183119622145df4bc98f2617c25dfc82917a126ce4d9807894830e0c1f449b3979e26cc57a8a41085a2eba5d2c1b30be126ce03c89b315e926d6083928693675cc45e78af50ca226cc45f91190cda19bc5e5861303662efc4718bc90b4e2f424d9c9b513665bf45b4972f15ea04a4890923b1755290657a8a412e6e497c5b48107042a119c11c8129087e22fcb9a8ba4ae6f09840eb8477284e48cab9ad1192ce22f2c5e4973383665c0ab98c43f17495cbe1328af4ae4b26cc70e571b95ea5a5e2178ae4abff0fdc0ce9240a403185c900423d838e041caff823c977723f45dd5461842a041ca30539d8ba24e72b35c655261158263b99696ac0318dc38954e58a325392affce0521d5545e2498aea9043194410a8820a8fb00ccb35546186b6035ca8b545781360982a07c01d004e079ca65522f80f612f40858599029248bc2ba53098c1e176a8ccc46f2d413f862fa866a9f8f18549b24fb9a3ee07ca7b2c52b281d3d5e35284d70ea6580246bc54f254922ee19b8f8e8d53100c1c842698c3a47720d1c2e91f721aa47de81a309a23d947c8871505b20bd47da82ad0542376c7d3803300b622ec134937d07720e4ca3048bb8cfe068a41fc03d23311aa67b28f910d52376c15693088d533ee47b28f9100a60b6436382910726068c26886a91f8e4df41dc8f571f6e00bc0f682f503023ed41508fa700b6235a354cf651f221aa47d382a126111aa63548f651f22068c268805b107e3d5c01781ed01021fb443d82f51f6a0abc8d48fc086e706041b9483f8d523d947c882d900a61b1c14881a309a20edc7db82f5079e3ed41578fc10d9a20fc94941a39eca3e4416c8fe11bb64c2415782a11f823e9c7dc86a10d9a22ec7de86c700a612dc14885d30726068c7e3947d076e3edc3db83cf0f0e515c42b88f8a8fb014c16c86c70522068c25b96231c8d068e1c980530d8e12dc2e9949b07723d5c7db802f03da06040d18373101922ee9848f651f220abc7e082a11f4e1b347f08ddb00b63ee416c803309b651f41c988bb1f8e4df41dc94619eae3edc0f6818111af02041b987e491770e4c26d86a10f6e57fc3738f5711ae0edc45d94611f6d51f638a8f651f223f8498482af1f82376c26d8fb904d23f1c1d487b717d93f867f0930985ea3ed27f0cf65055a3e427d7d15d007a1754b044f658e2a5cc2734c01701e91c86268854f26110b7e0c0947c81ff02d407f426985b24df4362937b266600ac029804505be5c6cb9782af05421c847e18f651ffa5c9480395051f5e09a405584870d9a016c04087e510ae1f1ca2b8181079615a47f0472185d63d5c7de8fc11f723e9c26d966d03da016c372c8930fda020216fce6905be3a1473f8da5055e0a843558e831cea39ec26d86cd00b607b404087e70fda222c43d84990e421b92b91d7231cee0ba4742573185f60b847e1572f9bd20bac6ed572d8d9a515ab95c2e705f2) (q (ReplayFast.packedGroup 6 0xdc688b84b286df172ca189401193e134402d94dc84fb20d443d88330fd6172c026836f1a9a09f46a794312802327c268803100b6020450881e928ea33ba1b7c04d0b96235c2a78d4f09661b348cf427d8b96458c6a886cd0eb21b8a003c27d000d0006000827d8d621a9c6aa879b1a9d00060008839105a181414983ed06de001e13e802b006200ec64f8cef2c8a3422000c60505260fb41b78d4907a6172c003881d1056000494982951a9e19cc13e803f0062352ca188c9e8003172c000805b04fa5a9464f86b31a9e50c46a5436f87260e5cb168d44800f35241e9860505260fb431f863d0b9e17441d2842307223514202836f06e2001c33d5687ac121e82acbc0410b9a174405a9596acc71f046a456458b961744b01c1ff037126de302827304de5364a618d451a660f3c4db55f385f60b846a854758b961744ad14c9d993a07b467643ab80620eac0f6947504f90dce1b987e49d5357cc17f82e91d5157ce76382e720e10bde17782f71a5d579e0ad824904c1363e2988d8eab87172c30455bd8a5a3642702ce052685569e2d785b318dd568600e80230241485e3079216ab1b471499b5561aac216ac2d38a5eaac329742d98c6caab7312c2498c62a04f006400f81209ee35b1c8134f6b9ed60e9c1d283a91ee146c636791b0aa931e2492e44178cea0b1220ac4170829548e01694dd827a01faa60c3e12cc552be0c481b8a9270d5c1ac8a6a9d973b2c760546f9f323e4c2408f96a657089c9954e4b89b6392aa33c1090916187c37a91dea84f04048e54927924e27f41ad8922924f0d641ab89268937136c24d540f87f6114c1e586a8a7bf02d40a9857d2e2d216601e8858801700ec00553d9806e51ba9d0c477284d432e01a90caa50719449414a09807e2822994c02d28cd24ce3068932a5eb1844b87426588860992172c6ad05c94616177943ea277193489d516f8ba245ba7d8c6b31f610e8e184918485bf0e8c16f52d98e02478a6d9c0731b654ace0a993dea51f0534a9148bd8c22579a41fc3af1179147e357883e818b031428f514f8cbe453a1a9c35706a601e2926c7ad2a91488e3a395f2a42752f4ac652118f5a569a8fcc4752ac1474e11594dca2df1814a6050538ca645ba81ac6132b85402630a92409f6300fc24e4fa78ece50449a34f23853e01b447e4ba18ca22e82778c5a92d0d375e3fd880102522314af64aab86c6488c24286291106476c9b549a780822b9a3d7c7af134d28ce02080b902ca03d2508c1ed0101282e37d80ab111246dc449917711ca1fe4162872b0876038a504c6b3274209ea503c6ad1bed27c625284a30cc1277e32f960284a3191c302825093bb1a14b9449db84e2003c01180bf2285276680085311ff1273e53f84331555273680489cb93961d443aa900693973f543a68fd28413188404b8208933f267c83283331e45267e196832b1ea1266682990c3068a3cd24cbc9971f620c9c7d34997865a0c847e2499589a2133a4c5c651292525b604d931a927f06fc01481d911d524f614082b4926f0444aad493586ee527c1694933833647e2494d713275524960888f48923f085411c41098212097612e89f89237068c7ea425d942a111c4bc410984ba0422348c615179e46d49f2425d93e25d92084c10904ba1a4448d896d1416166cb9e89db0e864f64088954f147e273422d892492370974084891b123d24969f596a0923f25b42c8864d0d225cf44ef89fd0cde22fc09493d92a9e0444add8b18923b027489f491b92da164432686912b4219ba348c99f12da1d0c348896d132e267c48e859109161234ade966f132a1d8430f86dd281e027428146918d2a1a44b9e898b0e96553a479c6132566227c81a410984ba246c2e0801d0046048c4b688f30b3a5cf434a86890e6204243d6810b1e8e247c4cf8a0b0c9a49d248fc59d123a4bd449b8572923b265c38e89a282131a2434a873113b6279c4c589df02121c747a3491b84ba5cf4245848d0b8227c496c89d90c3e1bd427e49198c3e140a489c46323a523ce493896d124a164434a86890b8224a4398871d20020984b9d826284bb097449f8929127e23cc48c896d0c9e248c0888467122e5d54a4948f3923e24fc491973b12261854494848b2ace23044619139103623cc48e81cb03e60fd40c994ad14aa484448b48f383c6283c51991b3260a246a12ec93f04ba5cec130801d127e008cb9d812312da16740858f05295e170a12ec8f304ba27c448f425d92da16748ee893d268e22fc0948015004e06e4496891f127e008c00e8123126209740849645042a3bc422d9329033e070c0e98933234a24d2479c999127e007448f88f300465d6c30a896d0b3a5d0433588cb100a230c40d8897117e227c00a802723ba06e449f801d014619944ee85c31396072c50385c7139e259c25e807b242622c41e88e2a940f281c25e807b249a042cbb449cf8396230c40d819b240207cc4f549cb802a009c011801d139625444e7807b0336375a4eecb190c2a1674ba0866b1186206c4c089dd033628424eec1cb240228224ccc999127e098a4ccc8f30c3e5cc430a896d0b3a24fc2458015004e1234011801d2e82477433581b91186206c4cc89dd12a2072c37a850300e607d41fa896293bb187c30a848b091a066c4e781cb0dea140c03981f507ea27d24ccc023003a) (ReplayFast.packedGroup 6 0x172c2fe81ed193e2164b428d4a90b335540008d25079a0dcc6a188591aa20bd466ec281136521661b98d4300023494136867903da327cacb8cdd1a1205842e585d514aa04e46a681e9079a0e4c189855525c6134442c486b85621e823ecc679000234943db8d510626172c8b18d4b0baa5d7c01e83cd0726069c3ec886b0801445e1dc87a09987172c2e881b8942307b4ab849b796c6222e2178b288cf3330c0008d25079a0dcc6a182f31a8e19ce241828100f10f360008d250b961744ae985d10b9e18f431f83cd084a0e3421183e11a6619cc66183731a86351c2418cef074e08bc57d467386e6350c0008d2504da19ccacb832b19b919ce0008d2500960dcc6a18d470906172c2e88c9f0ce606f467781ed074e2a62339c5cb0ba218142fe96b2879b173c2e8838f079a19e46a38cc31a8a00046928605072a0fac33982a3193d19e66a280011a4a18143f28d4707d60e5415283731a86120c44543cd8b9e17441c78d45079a173c2e8838f1a8a19e46618d4706e6350c24187e50002349444582a51a660f3c5e9488b993e00046928d4f00fa2f7c41ec5cb0c0617f428185050a9e4c623f2c3731a860004692826d0cf7565c66e82a3065634ca33cc5cf0ba20e3c6a280011a4a19e464f82a31a66351c1e783950cf633bc1178af68cf3173c2e8838f1a8a0f34339c0730002349430285fd1a8e15a4677820d045e07b453a45698b961744ae943cd872a351a1b9c0011a4a173c2e88679193e0dcc1868cc305420d9c1408d331a8e15a41c7916f1a8a0f341ca83cf0ce6290a2b4c679193e000469282a11a66016c1578d4f06e60a041868cc3005a0c3c6a8863f0c7a173c2e585d108461094339838d07964a4c41c883d11161facb36807f1a96134439243738cf2327c0008d25136e4df4677802f05420abc6998d471a9e016c36683731a96136c50887e510ae0a541e583cf0ad235121b9c05b000234949be8cef005e172c3928f8509a20e4c1dc8a1106e635124dbc0011a4a17f4a3c46e38d8a1e8233cc001055a3492000c0011a8d0fe636586e68757057c9ac42758da2445a03ec5cb136d000613a80011a6609bc1d283ab1a86120c176807d0da619e4418886907f233741998d530dc6445e2e785cd0d6a4cba1fccd4309060b341e582ab07f2327c0f481ed19de51d4b6f46798756350c17683a5102a09e433c86ad1aa101f61d58d4305da120c13a807d0dc70c5c03c407d8cf201f468446798b9600fc01b8d4b22c6330a03ec0011a6619e464f80630756350c1d282ed1a9e1a9c13c883510f6216c419853304de17342e585d10dc6011c03e84f32bae458c0148d4d0a42330c052813f01bd1b8e33c8c9f0756350c1768d4f090609d46a596df00820584b228cef0dc6134426b8d4d0aaa1712371c3ab1a860e9417686a704f220cc8db80011a6609bc2e785cd2b6a147c6a98d550dae4cc233cc3ab04ea01cc15f43ab8756354c33c847d2cc519e60008d330756354c36b826f0b9e17342fe86790e024b0c34e4679800234cc1d58d53054e327c01883a52be62054418886910ea19e422984030b9e1744a0787c1079919e630182752be601e418e80011a660a9c64f82a91a9e00c41d28815106a216c41991b71aa2172c2fe87b71aaa445c37186790a4254046a5850309b6312288bc5cb0eb21c746a6947d1a96153ca804d498e021d2a1d5c6030c761cf46a4858b0c7a0eac3e24d49800234cc1548d4f054e1b2c37187530e9a35346a88d090c0617f40b885c10b86153428146e3874a327c01896a5106a21ec35386e2879b352423e86051a8a0fa420283cd17f539c630285fd02c6059c10749b789a2136c26e8d4b25a6353213ec059026a01fa03ec0470b964b3c25b85210d7e35443ad86790dc5001e2fe87a080030e9400085cb000e20cc3f5827d0d661ab435886a71a9635446aa8d4f22c650c46618c9f006e016c339807f00fa13440f6949b19dd09f600089b704fa0eaeaf38d0884fb09f466183ab079e351413989b72b2e0a4c13a82b4936f33741a28d530f8200021d5cd0904fa330c003883110d220ac42b83ab07f207a4a3a8cef136e07b464f959719ba01749498d4f06560acc6a143aba33e000213ec007106221a4000827d07964ca213ecd0904fa09d473885d10b9e0eac6a2838d0792010c2e596029ce309d4000800704fa20c417c83ab1a8a21d42e785d11ce2500467783cb045e0e4420184510906445c68454018002001c4188869265334241fd919f8906445e6a195e719ba0d1488b4e718b96174402183bb037d0eae149863f0c7a172c2e8860506d60f3c1f58425075633bc02181b903fe342233dc0432d050eae2e88193045e50dc57b427d800e09f46a5803f10661fac29980010526327c02d867300fe342464f84d91a9a19cc01f82750b960be415a81712bce295466e84931ce10dc631d85cb0c660dc21b7c7b7136509f641987eb04fa330c33d883510f600042e5836f0756327ca1884f3259e353c2a686cd1aa21b8c3a691178f82354a1d5c0370002172c2e8805b0ce60eac03e8cef03d206e2339c12f0ce519ee000804700a2327c677805b03da0eac99486738276337468495e71a850dbe13e8cc3006e35341b7804700a2327c677805b027a0eaa1b7cd4d198620d443d88330fd618ec2e5863306de353c36686e709a2))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec36d967507910bbe1b7839307ca1f7417782f7102a20d443d828d066236346c486a722e90cc612d839307ca1f7417782f7102a20c443a828d05ba000419783311a02339c117847f0ced0dbe1f2879b07910cb623f845284b70e4c1f287dd05de0bdc40a88330a660a3416e800104e20d3c064831f04b61a041b7832d0fee216433c432d8b961fdc290852d065a216467d47f78b9e17345e086f7263d0dbe06486330c76172c3a8875d1a023664117836f15d603942b3813b286232da340c34f01920c7c3ee85cb19fe367c1178af30eae365c3409431065a32d4290813b01c91a062e58aef0f3620f212dc2ef069e0f94064831f0c660e4c3ee82f7102a20cc299828d05ba0004138863b0b9a172c2e8825b19fe367c6cd9195045e4ec46728aef017e0afc02f8029008e159ca8b8d9084b70bbc1a783e501920c7c1c987dd05ee205441a885b106614cc14682dd00021a0412d80788d0346541998d0084b71ab4241847f1afe0d3c3fb8ce104e217342e880bf057e017c0148047012a344412d8d828cef1144339c40322b10dbe2e585210a62364c196c6b911cd0bde1f2828d1a620bdc16e8001069e0efc15b88fb0ce50bde1f2834f05de0bdc1468d311a5e1d4467580c9063e216217bc3e5051a34c416e800106de1b4c1968d2285df0bbc1f282dd00020bdc16c828d1a62597c33b43e585e60a0414682dd00020f94b2f868110d90f961f2828d069e21dc6ce94cc90ef0a0414688b910ee2bca45cc28107ca216467e4877845e340467f88770d961a843fb88b922e521de2e58d0119fe33e436593190e4a148426892ea90db35fc1998ce0907b33fc6d085d51b210f96064886d07ca0a3417988770cf208bc41e88f9056232d4b538a111af923e629887511b2521de17980c90c6621b431d83e50ace0a3443b822f1a020cb41528cec90ef0a04575486d85ba000438382710b9e173498f47f78ea21be429887288cef0ccc66d436f84e2173c2e6836e8ce70cc469643e58c76172c31993190e4a13c42b243cd84e2173c2e687070d821a721b7c70724850a36146836f19e90a3616e800104e20a341e692e9289e0d3c064831f0ce6100c16c87dd045e0f94194867706de0a343ee82dd00024ba416c944f08060d3c064831f072634ac40a87f7102a21b42908f8a90db20cc299835701c919de16e800104e20d3c974828d01920c7c13a80bf0e1a173c2e686030bfa1a7433b872f0d7e45441e3857d2cd254e46c38d891b061d7c7b243e58726348c40a883110ea114423f83e48ce71b5c33b83c887cb1f0469c43cd845e0bcc14687dd06de0e4c67091910fe62d9ca248d2a851b0dbc1e68d7505ba0004179847f00f209c438685cf0b9a0a3434e86d7065234da1e6c2dd00020dbc140870d04e2173c2e692e927e23384207832b078634dc36283cc86df0bcc33982dd00021c34138834f01920f941e4831f06de19dc36b82b68fcb508434e467999fe14c467c43e585ba00043868271069e0efc1e493f106ee0f9415b836f8b9e173499f42dd8fca21b4064867904e60dbc160834f07720b7418d8275000d0b763f282dd0d0121b606482c1069e120cb704859845e2bca41ec28115e51f961b783230f8235d23eec037006a33aa3ecc5cb0c0617f4aeb954d008e14123c0c52b2b7919ee1f092ae8cf319ec1b783230f8235a21b7c36f064e19e21b7c36f09060c9c6bf46758d6209fa1b7c67b06de0c8c33a84030f0119d6117803505ba02ac1c9845110e621bc43b832716ce45dc29982c51eda19d409d827f196e0a8c69847818b9e17441938d712a06363233dc2c10c7e18f41b58409084a1e041b784090c7e032431e82c106d610943c08cf50906536416e834f0fb21b5c33d47d98b9e173403c96e1051a4cbc18d478185ba0b041a780c9045e2b94140831484b7092412d467b864233b233cc3211a81096e0aa825a8cef173c2e69330875b0eb433b82c4879b1b5c34e436f864e340203ec3270003000469283cd050219ec3ec8439000234941e6807d077a355433c85cb06de458c6a586af090e0edc6a2876d04d60e4c13685cf0b9a17f43d0931f0f020a9413a86f711f234cc6a986cf11691f661b98d431a8e1a06241807886df000469283cd00fa0ef46aa83731a86354417a836e8cf719ec0008d25079a01f41db8d451a8e18f431f84250c0a1a0415281c51a661a8e1e78bfe8d030dcc6a180011a4a0f3403e8d4709060ef46aa83b71a8a1db433c804b0726172c2e88d4f0d461e043ee886d0e4d19ee0008d25079a01f41de85fd0f42000469283cd00fa0ef46aa86790b961edc6a891631a961abc24386c1076e35143b6826b1a8e0e4c13682a504ea34cc6a98733230e1b3c37b868080fb0dcc6a1807d0906351a03ec7e5000234941e6828100f210e4677863f0c7a18142fe8d4700fa353c1588c9f041a07b43ec883d154d01f633c83731a860004692826d0cf601f241ec4250772355203ec6dd1a8e33bc0008d250c0a17f464f820d107a07b403e8ab08fcb0dcc6a187e51aa20bd40008d2519ba0f323f2c0011a4a0f341b98d430c0a351c24187e50772351442c82a31a660fac1e78c0c90b333bc1b98d431a8e120c30285fd193e08340f68aba8fcb0dcc6a18d47090619e42e591631a9633bc30285fd1aaa21642ea8ab5041a1f9433c48599a8e) (q (ReplayFast.packedGroup 6 0x4b3c971d55725a7111c5cc52cf98c611345f2524f86b60d22920cc8b14a92a6e55a84471585069654d8bd5034a31c661c8b25088e308a0d2cb49034a25ce60b8b15088e301a0d2c1a516ba2ccc30a9567119622145e78b5a92df03a492741a592de111c0d2896f08ee089c3d693d518c2460c46288f123de1cf44b98a55125216cc1ad810129321d9c6b880790dba01cc14082ba92e747bc4fa89f3044e31c44b98091013e49940aa816f02c2449491993c3276e180428b80c72c8e0b1c38691510ac61a0c3994c7186ce5d7a4b9c73d18c227d44f982bd056a1b743cd86f10dea0a04a5b925d18e201e41aa876692df318c8c188cb110a2f3c64941a5839618541c992cf12de25cc5ae8b3315b2559c1fa8465102e22fc92081f523f604a4017821b043a56ec0d28059252d4b3e8c188bf02524a4c92d8447170d4b0e0c99200a557181c919529d8a9e0c7a949d25b17312f565618a83088e2ad254dca9b16062d742208b3295372a6c9498c17089a2f52949d1831186206c7e38c8397ea111c5f24c4fa75222fa54dca831586113454d4b499692320c627527b86b2166c0cc8f749907111c641526d813a34b2921d6332d6d485ea3f8e9aa33f1a3ca6d4fb1a4da3ec28cad18713c7255c4f1844713a5461e8c38985085a28028c3c42f0876257a8bac36f22e921b61c683892c5a1dd4b8443e588820f921b7c36f10da2c2264fca9d088e29d25e0cc9f178229ea8bacbd917d610ec57d51738b4250a28b7c447136541d69c5851320e944c631c84249fc35d5c1708fe0a22b0b848355075801a005c07e50198c6a18e40635011a0de0b9c7624fef9d820b9c8354fe1aeae0b6c80f4fdd9fba0b841768fb49fbb3e4c16d8f909f871234247858302113eee7dd8fc305b60bd480c4fc3a0460ba48084fbb85da0beca674fb795b604445a946538ca6485a556caad15512fce0cc8bf29d7741d417982db1d753aa675482db05ea0bcc75b469b803e004407e42038d3600a41c2877683f7080cb4181fa9ecb006400681be9bcf068c7e14dbd8186093a6cec00f27dd364e0ff8043036d363eafe86469b1b0d3c0a081352c5d36268038ffd09ae40026c1c1c70c2a2e826bfc5b3268535d610581d5286d35c62d99349222935563a68e829aa73fa40f68de69aa30b041a54d4f8b661da2032c51300c9353608e912e9a9710749c884229a8f351c7cb83af1eb9351e1d283a71ea535166a283b107523e5a6a2cfef074a3e926a1c643045224042b343979f3a3f9c1cb8fde9a833f747dd84071f6d34e60ec960e9a6f197cb824d33a63605848e34d31a27222f25d9c65f176534b631092809a575a44a994d258b4e4a72691d66f0ec1347698d820703ae0982687c7fb100204a44628fe1046933ee3a787571fa9330e0dd94af078131be169933b05a208ac3234c6d96e631b4234846f16f531b6af28b7498830b448e982d290ff0fd40f9881b10fd2f1630b889710364c042704bc388ee4caa5c7c05f0afa05643794aeb8e9a51aa43bc6ab007212623eec74d25d51bce05f81248a5714ac09c81411b7914ae6ee81371df90dce7e88de502763a021b8c2ad0a9a0dc217ec6091a4614ac0ad860902ae0dcc17e8051041e330a17ec5cb02be055c17e83718e4a0abc28242fd82b618cc0a8815f0c761594a2080010a4204b417e82a90fba02ac68b8d0505c621dc8d742fd82b6055c64d87dd02b618cc0a8815f0c761594a208001015614840968aeb171e0dc42688d0700b6056c0af812d1a2a0bf43794b8f8fba510400080ab0a42004c13a8d0700b6345417e8d1709ba1bce06f95372a450dce295815b0c12057c0a881570de6004c1b98d150a5a346ca2087d900020aa413a8aeb9a0e0ce468e469f99fe14b467d437382b6182429585cb26321a7c17ecd0505c60bf41b994411a351a7e0ad815102be055c3798051005604b434f87f301ca08bc674469f95d6056c0a8815f02ae1bcc01585cb025a2d9c3f48c9b0d3e12c4342836723851a7e2e593190a0a0aa4683869f1a091bce2e586f306e12bae096815702b6057c0a88aea8d3f016c03f8df709a21a7c2584aeb8002172c98c8491171e0c745e28bc315d65a34306866d118208bc9554b8f8156172caeb954d0fb2004c01584d1055209d406f87f30fd2341c19c8cb700b601fa295c15b02be182468a86091a4605440af863b0c6615840ab84ff02b618ec64d8d1109b214ac6378c4118da31ac2c1811b171e119c3e08d0e9a4705440ad8cbc9a1305449da4d018cbe48b2677c61b0c11338632f927a93b327647404bdd8b6e160a43bd38501bd19de5ee8877087619da66ec71d18c9336e14c83ec993f067c0cc8ab48cef19dc3d68bd910ee11345eec8770cee1eb45ee843516392f7633b8afa978306745994a11a2621eea47cc10b16ad21de43b86771671239e30985ad104121de43b86770f5a23362198c2891732c642d98a4a90b34fdc42c48778cee2faa42cc651119919de33b885916121eb4436c42d17b921663d6836f0cef110433b47f78e163c8a3c0c06927891cde233845f16fd1a0618a9381136519e6acf87368cef1eb41f2c4292ac90dbe223842f15f10cc62e896d685ef2eec1f642ef87520e9c46842dd8f02363c6cb428d84920574130425b87ca0a3416e800104e2173c2e6860304b61c1c1b782ef077e) (ReplayFast.packedGroup 6 0x1ba43a5428f925e0a3c43f8a8d2a66089c3d684772db24f545fe819f088e250454e844317865ba44d98ba786fe2e9a60ac36725412ff623b87ad044e4f54b6c88d10ef2111c4a08443087e327c4d996e92d7e2e9e1b382c925412df608d960c951b24bc43f94b09263089c88f82530c0a030243fc28f0c22066c498887f03e7460c461881b085a07cc545c44717fd21fe43f842d187521fe0cd8611085a21fc5fe49318336184414791ef0e7a24c48c18933118623143bc881b11e207cc58c84471516304c9348c110c3e2694a3f4a8b888e195c8c188c122724bd4248819b0c22230c40d81f3118a23c48f7873d08ee0d645459233223e046c0a7815d182a585c2b14a8ba306231447889330ef2180430389e7182a1e842cd934093cf046c6454931aa02066c308828f088e21fc60c428f92620a3ca994931851e46cc9fb428f8ba6066c14783190fb21204a248359088e10b423c89e70cae460c460913925ea231447889330ef2078cadc87cd0cfe30b42d689310c6e18e490e92f904ae4a8c39e815b02ba2e9c3b349318b5a279c32b9183118244e497a8491118a23c440f88bf113e24c461a874325ba1d9431685090e2a4becb804931823616dc28996ef22891206216844718650c6623c81e32b7246cc11387ad2466447c8f78e1d0376053c08d815b022e044c0ae810924220e04014848101821a7c3a591510e020c6402985628d3f1b5c1f640c18cc20302240ccf719e2120467a428f8336174c2908661051e1a7c3ecc42d088e30fa34fc5210336174ca2489330b4e1de4689842d088e19fca9a428f8a4211e40f195b92366089c3d69233223e47bc70e81bb269a053c08b81550226057406085d119761a7c01494df0e025b9c3ec828f00a924be5be892f27de52c4306965d117e04a48908447154924be5be9401152611345458a8d126224bca815401a80254ce2238aaf885a2abaa00d4b10c1a597445f8129280152c62238ac496fb52c45be953317372e6c58c953983965d82a99c19b0c222ddc8c195239186206c0f9844716f1545e3a192dc96ef066c308887f16ed2df6a588b7d16e12dbe5cf844d16dd2dc621f844716e12db65ce844d16d92df6a588b7d12661de421693b506ee527c9224b7daa2e10b45be551793362674a81c4752a9e1f968d291cf0dae18043f2870d239152c6a4c825f299a5374a589501888e3252a6ec41f299f111c60c54cd887e111c5fb54b188ce51241ac84752b9a3f32a4cc1c72962491a3f2d1cd0f5e1f92a3fc3590b4e1d9aa3ac5a70ec92a362168a8ca8d7111c2168b7ea89310b42238c3ca81f1bbc92e5401aaae119c8908bbd0386111c5528475234a4fde21f8c9ea7df111c54953b5888e2dfa453c7430216229a5fac42d17e94ea60808928a723045c038535988ee24a29a5c7c10b154d26ad79002a67f5bc48c047138a321c4a998c1d9041d4cbe1ad814aa4270a049094ef182023bc2995c75b1ffd2efe2378bbea653035c77853018c82190c21052eb86f24eda971c289057d4b4e19783470ec94a4e0cc92008a6f12f41ad853688e316ccb1e41a588e2069293dc47903ae56e412c927b04aa046c0844471885a11c293dc47904b2499404792889aa31d049544d2d8ca24daa646c44f18c5320e31b86410ac1315e09d8fca88e310ec63141a5969206942388c5698f308cc233810704c2375cabe80732511315e5928c5716662d7491d927a98af2c54599846316b60d6462b8a550b6631e456c81d716ba546c45f884908ee48cc51f81010e7a3544b744c798b664cf409488bf2a362d7262bcb3316b65b0c56c8b5d08822c0c04d8c570c262cfc2dd86f50cfe5bb48a089ab077a0aea62bcb1508822c0c0e984632bd62d4422285130b6e2bbc9c5828106ce4d7a61cd33d238a584a238c471187127ce23c87cd03ae095c8a2863f012a06bc4d594a0908b044495e4471834a315c4f9847118f24902238d65903b60f2c3288b8718c2318c8c4923508e6096408083ed14aa0a4c2d9835b2a9e3874a8d8c0b0e7a0b6445f88c501962124478834d06921d9423888451efd31e68d992d293e7320c4f98c7914aa0d5c3288447182e2e64649846308ee47bcb74936b12521cf416088bf020221241a54c79ad864b4a4f9c62313e627d45c38c6118c65bf40eb847714aa28fc49485b306b61cf4080951b1196231440288f102921d9c03986dd17865a1c98d4c57834a315c5a446e38d761b8a62bcc832476320c62b84470ca208cc60b8c93252604a445f866f26d619a42cd8a5518f2495c6464c578ca227cc4fa8c0724b6318409488bf0cde19a42d9859b188a295462b809d1a5a57d436886ef0e8e5b02920c43f2481320e641843f089a318a967c58b02112a6e34e872f2a752a0e07995b0834b069454d8b2516662d7454191b324f711045814a8395062c94599861516ba559c45f884904be2b64aa7847516b649ec58191cf05261cf4233964b06b2111452a8fcd06ce2bba93dcb5b0c2a559c465888507ee56aa918c3672aa52a6e54d8c3998462fd62238c3895372a6c0d29231231248d48d9826302b6046c0ae81bb259e46cc2238bf5192649ec6465241888e2fd2918c1a515362d249759231230622fc09492e2a463460c45f812906ee18545c38475038e4a1c91881012696041c9208c56a5d72a6c8c188bf0252))) (q (ReplayFast.packedGroup 6 0xf025cdd4572a952e562238b9c972718cc31d8566972318fc12b4443888645ba5c7d27712652dfe1a28f1c96ef0b0420793a906952dce048935e96df0764041820e96db54a40144b6993c2158c2b284a125e12a76140949f147b48f41df4a1d99860f224d2c9a50ed12856137826d056927ce0f28909230255ca4f2c1db234a490a4cdc99b26d527863979450934706bcb7d48458b2e21124d0c4671f9926763bc8932926b56e41f492eb057d24be2d695c6925305b40ab93aa91d3046c9df91ec8fcb0aa439bc4792065109e23b8227084d1a06893944f1b79107e2a185530c8d0a3e46a8e9a84cb1b2c7ab40bb839602ea118c68f125d043e147810f0462099439b87d9083e09842e98681133a2c6239bc10f051e08c4132841f0e6e1f6220fca8d0fb2107c306865708ee47bc49491b30e7a040458c866d117e21241ab88e92dd1107e2238a6e84cb08c4087828f04ca098420f85d3143a46f4b5b81891c9e11d45214681ad6e11d41c08e4e883f1a0420f85b3085a111c49a8c7916fd1a0630686570cda22fc094923b0d021f94223971916f11f9630686570cda22fc09488cb24761a042d98363118a23c440288490c46448422184471366118c14087e513421de44688193045e523c10349a1947e0a044d189a10f5a188ca5b87a1293e19fc1e486dd263e103c5c88193296649a438a965317251f964d189a10e7a1d9c1a686dd172a1e843a3874923991a0650a9121088e28f2132c231021e0a3c1328a430c1a195c33688c511e2188c23b91ef12521cf4080868106c616cc3b38c0b0dba08bc93b88d08d0310fc2238a4684cb0a3cb9d81d70462183432b866d1196201408786230fca107c1b185b313c210b4223919504ca2ffc23c8e4f07da0de414b89f3050204046058149019208bc03988d126361de40d787a100520aa405f868093c316cc1b181d70c1a195c33688c511e2232c40288c3112e0f2c216844704ca0a044f0877911a2064c117948f26352786311940513c2173c8f549e193ca27841c9860d0c461e8433f940507921b74616876b03261d9c26f88d10e821cfc5b44a15888e292a3f2c4770f5a46cc11393d52db20644494973b0fca022404a8029017e5ba2118d50104625332509c34b109a2202118c10f051e2a74118944929260984b7186232b16110c22389b314da284c50a8c19173a0a04083933d177e209c643880116da083cb72807318fa16c40a44b6d8f5a181430381d900524604163851701d6191c212831d018e0dfc396872f0aa2049c34e87490b0508c61188a9da4765122118c23128910d36085859f069a05243b3829300e654c2118c47723de24a45db8231299d1f9623b87ad044e5b648f7973b1a3a522c15d879b0da21bc4a5b869d0e1a5ba2118d49308ee24a408091ef0e7a1eb411396d903225cec31185d3088e2f0cb7493a114da0dfc160870d08c60d2c42788032246321c98f828125420aec18194412d8a591c5c78562821f043c11887e5151b10fc527c44717f126765b784672d151f9614787d92d861cde91d8b190c1a195c33688bf025244843f2410f851e08c44ce925f0c1a195c33688bf025204b43118359085a24d40ed8443088e1cdc4f08b7f13ca085448f8237021a043c0e68a4f032608bc8de820d1a6624740b7816d185a16b47614a4f8c1a195c33688c511e2230489c881f11a21764a2687790d5e00e43d087c70dba1fbc44480df223a4b9a49acb73088e24d2521c43f22e926763d696c30c46267450e81db2cb2528c23a954f1c9e0fb41c1809b2a96064c46887790cfe1e84a10931f24ba1c345dd863f0845287630686570cda22fc0948a1d088e10fc5eb4a1da2422dc24cec99d0f36026c2218447246226ca4cec6230f4252dc91d809b06b2110c22389b306ce527c9098281127a09cc1e4935f059a07e400e806f2c4e18241648cdf00020c5c19f87011ac908c6a66828f0cae497c2168443088e26cc61e8b9d14262854233923b042a30649488823103e026c1b38281057e4d7c3cd86f10dd64c94a5b869d03260b24aa18230926b2dfcb458bfe9263067c9d1441f885a111c527428f851e107c4988934933747145da4935a962183432b866d117e04a449a971927dd24d62238a1e9263107c147826312624624a994931a962098ca99860d0cae19b445f8849143a11dc8f793ab0e7a040422396e9154a23a616084630695107e147841e8fcb111c5cf441f883e23a43f29499085a4ed44998779293211d4aa78443088e2dc48e489b3058e1c3449a47e5a892524c23a954f0e7a1f9410a8447299a472453682c108ce041caf747e5aa9e11d44cd8b6d133a1f9220fc8e90336184420f893123065264a914931a9ba2dda20fcb9b083e2c62474c26311d224c40f184792e2a4b1c12a88ff0c7e04044f885810c12187c21684472b1e30f46168859149d27c6092806907d92506085943a926310b4223894091d3066c13185d30f5a11dc8f79189223e4eac49881c3151a15f454e89f103763d84a6688e914860fd458c4a4391d216cc1fa83f714852a760cd84472b1e2a7447483f508fa22e47f849f1a3de15f4a3382270f5a1814916851323de1d1c3a4860108ee5b649f091cd13e25afca0791de953b30645368c7d08c62eba546c477223e07849d586f32dd1250661e953917fd24be349874a90ff) (q (ReplayFast.packedGroup 6 0xe4b66849894bb29742d38a6094bb29942d68a5c99ef029c09780da99bb28ec1ad8b8a993f1844aff4c958afa4542649c61f23a932460858b309917322c58e84691619322e22f8463161532261ad8359145531fe387967c98e7507c63985a318fd298e2d18a62990f321c083811114a5321e51d810b170931f6383871105aa0b5a43cc8790c8d2fe65fc8c66987f2e0c38e8b8c98331c448b54c1796c255545a54bf999ba31425fac6870d261cca5cfc07b0c2e225c40d8b9e97e7043c51d80d717052fb616c836897af16dc28995a924592bae8a38aea96e700341418b72973f4b949004b9d870649c25cdc0c925bd2e6648494ea9487144c2db938b14852e5e1bb8a9c972b18745cd9228810300c4040947315252de60d4837925612dde14082b696e347a472349358f9a078c49a82bf254646e2550caa109262a8a1a6c74306992bae9b78422958f3f0c9e04ac584b22e7255fc79128412abe1f2836e95571a84575449b8d4a126a552c15f2735109e3d68426952700c48d748778a6221da4d3c14d134d195e32b92f495231a9c8c248b98c3a22e246bc04d11ad2a360af922095174edc90145bf973a16fa537d5ad2d8919f623a867c942b2854b1c4a6d8b6257e2533c6132ea11f7636587dc949f4db4b6981352b09291e080834a948725bc0bb499b8af618221e2c50b0789111e246848f259d110e1b395ca887f46045344319813e49ca0f9d2492251043e0f9810f0632110c3288b71042a10fc2238bf91336291a50fc465155527c6311879303665cccb9c8a1f040d277e309866c878b163c96a410f83e6043c18c83c50886277cba7965905ee290a4efcb71151a10fc22389f108ce495c4ef49f18ca22f5cbb18bf093bf2f5c5f681d30c2616b45d048b98362277a414c79b1149110e18c94cc85ef186c2e594a103b611d4aa783e907da1a7c1c1806f0136552c0d8918105ee179c48142f78c36508492e82f6878b0c640f994cd16e255e49fb4319821e0c641a8d7390f265ccc0d9867f25590c660f98319021e0d441e284472af22aba1e2c4430f26186c1e244438f26111cabc8ac7154a448409488bf206a19fc55f4351a8d61e4c30d8351078b1e841bb847524360f9cb7581e5054a0f140da85c90c72578c8c04351888e2a4c5bc8a4f173d0c6608781f306320d443c981b32a3e110a1a8c25f28921e4c1c9861b080620a41e587a106ee11d41f3954105560aa415283511bba51bc7ec8fc928ba564a414c215088e2b1460c8c952b2a0fd4ab1431983e62e52087c10f2482043c5fa810f03e620a418c954f24761cf445c84472af22b0a45cc1a517322e5c54883590b4e1c749e991829053111c5cc8c9117e6305c64986510b4e58ec89047d9ad224492216c61b0f26479a0f9c829117207cca24842d03ae23ac521442d93e21f642168a8a8fb354cc3ec8a4fa306292e8da8bce8e1321e438448eb8c361e4c0d988eb2e71287ea0c87a093e3186c2e581e30c1211e4131971504aa23fc2c089f091d75ccca0d48b99052043c5fa4829821e07cc47584470c36172c9ac91ef2dd20404ac788290ca201ac30481e103ae078c12286f3143e292c45c8a4f0afa302c60980c924a901ae03585810de5287eac79359020247bc1318a4f2736299c9948a1f0d2229ba533ca67191216cc23195ae9053111cac791ef0e7a4d640808bc32dd253345368c95236630642318b77109e2124401887d224620a464383f52e662b12534c5cb229e197c8a38a68890316442409396987748b4af49146949f11dc88f81e1044e1eb4b6c91ef23ba293a61bc59b26c219ba5ffc65f2cad293e8a7865f04a2488cb6e48eb94aa111c6488bf326b2035cac78ef085ef186c2e5867f05ed133eb2c94a311d5120698b866e83e707cc61b8a4f1486186c2e587930902078c23c8a0f2b72182439b83e90f421b64037837b0cfe1bc48f984cf24ba1f12240cbff090254ca5ffc1d704b206cc8e34481a892120422387d90d2210b45ff4a4f986e07ccb618c3b187e293c9fb4c3f88ee47bc0f192350d3e046c5f7d1512dd1293ea668bef187e460c461881b16323f1c5274c3f888e10fc3488bd697df30fc21f8bee987f460c4658885088e30fa63cc585021130ee3d684772366089c9ea87930c36110ca1094df18752436248890c987f2f3c6094c3b86ce0a0450682b502c20c7a61bc1f3021e2fd492096c3169246cc18c84471926305c3488ac2976b1c74a3a4319888e32420f9d25f063254cc2908bb523ba07cc5214c358e5a504a619c5bb27d107ce30d85cb2e061e4c0c985eb186608940f981e308f256e439b8297246d30ce0c98c3303e7512430a81f29867078c23c873704ae046c5dd4bb5821e06942168c369583203c3994319844e148408784770f5a47bcb6c8bfd02120c6456085cb0c36197c5da8709185a1d2c36a860903c20f544ef923727ed2b060d28ac08633148408784430632186c2238bf2863330b423b8bfd0212089c3d696d923de148418c84472dd22f0c8a894b90daa2fcc2e5860903c207741ea838d246e277a5f9c1a519210c6623b8bfd0212089c3d696d923de14842e481e324220e0418c865f27961a7c4814319834a2fcc18c4c2d81e2044c28b82c7226d2ff608d92ab13cd2ed63d682270b96197c323933b2dd12e7604d93148ccb19949914a3d947a) (ReplayFast.packedGroup 6 0x46cc113847727aa100c087842711662e9c1408367182a0ad400a810902de05541b64ba78f5a089c23b96e923de48349d586010c0a046c8a886d1171e4a6c060c0c10a420692459c38b1166043c131893b12722f0cb74935923de48341bf80670de618044ebcabf24b922ce087838b236624ec49c822705a611dc3d68bc32dd24f545d3485982aa098a1c5d3ef021e21648ea8c2718520b4c0878bfb0396274c4eb91831186206c44b86150716172c3c9861b050219fc3d083c9183a1b740c981b50b5a48044868b8100e60d9c9af82b5002e01bcb88438b821e2fec0e59183118a23c4461881b118244e430a865118460a04499819b147a1de43db81f1071619fc1e480730d1e30749fd85ad053e22ca8ead3ef10b210ec0878c0d0396460c461881b05a647543c993c314b60a0433f83c92586312a9e1c79327860a041b394aaa7871e4c2e580f10cbe0a041b39405063e0c543d48c7ca3ab043c60681cb2306230c40d861518c624cc0cd877903e201cc140867f0792312c9fd920126be0d9c52d485983c64fbc8c188c1227218541698651021e475463484792786318c499819b0bb21de4a288c552892098c52d825506b6040433f88591895514633f955aa8930dec0878a0529860a041b38cdb28352e6e2dd8c3313c22e6a8ead3ef23062314478810f0876309c9e18c2312661edc8ea8263149a5c542d9835b2bf54756981837903c611e41bd810f13ae530c169828106ce2f3466d91d527ee02443428a14a83703c4a2453ef821e2a9c087843b15750b4ea0d810f2366100c23b8bc32dd24e848f7842724661c3430082d3004651343c9964f27dd506e08793c100f14fd6634843b184d4f0e98183790e6e0a5c23c81e32986283ca00879327ee0a940da83c8a783043c227843718510dee1bd83e8a6170a1c1e44b9ba272207cb808b9b0cad4a8e2d493f4a3ab1a748f987c50e1a1c0418b5185a3de4c2cb74516786b6506a17bd74f05ed0db663c93c2844308841b64c6b821e4f022c7cc6b0b1d41d609691d481f3054c07c4cf7805a33da178c0672309033e17880ce9cd30794ae44c338c3e30ca6bad0751cd124fe49f81b69a8702149514a0b8c72350a384d1671ae90bdeb2c82f6899f076c26741fb808607ea175c2eb14151a6619887088903193424045378b6214da101c69904050dc61b89318a89b52dc98f87a0a893278418f4d4f86b6353aa21c09f2929457e080915f2a4d291e39e8a46978b2f1446153d38c424f4aa0fc35915e5506e085959a9163171c0cd86571162134c0f84851869621442ba4b6d83ae5b8c5b64b179812043c58b480793a6275cb7e436d86da201a56dcb89021e2b6a915c63924552ae60878adc950f2a1c55c494b928e252cb7e491d923a0982a09c60d28c5109e1398271084e274aa07c27126b64512a04d3472822525a7d3c59b0e863e9aa00c79313514fde8a280290226098c47f52ef8f164bba9f7c7ad08ee089c8f7879b27aa45bc15d892906d14fa638f83550ec52436272890d03e14f863e082549cdf0da473753d383b606bc04b820ca7834f0453a83f114ed44860179120a7830fd41fb8af6a447174c087819b24454efe10f8b1ca76f2d5c0878c5ca76b31a40878b6295bf2e340878adea1ab426486b875b21a92e1e99e8b1893db18440cd81f092d327b4087896895b32e1c0878ad8a753043c5674b81949a043c5144a219476043c5104ad39702043c5694a2d94a2043c516539997c20fcc601536d8cfe1bd42939408a69f25bc2b1534d842a2dea9a0c1ed1bb94c8e31f9112a62b3f3473e813b1bc13bfe6ef8e7b025e3bfa62bcddf18ae39ea985d2e927552e66a718b98a5ff0da47ac5135aa9e48d439e9134a5f7043c1af836314454bd63cd82baa5e30da47ea52eb9bba3f3c26d8fd29b4704e409f8da2a5cf04f472f4dff867e0d146ff50ff89b643fa972d2e51cce04f47a452e5826e04bc77352dfa5be3acc09b8e5ca5bf04bc09e8f26a5af071c30a928681f7155407d52d58e0215f498552718612597a647c10f1685126e019849a92ef4b544bb4c75829a4b5a2c7cc7518f632142c78c8e98e753648e647c38f8649c2635cc6b18e54b5608789f6a33b07748ce4c79891a123c63c45778aee031207cc313016a03e2967cf65264939a60068e68a59b0b6416952ab8daa081293bc161273149ce05c830726b949c632384150186449a92ac30d2665490e26885c4a4831b4464a5161946e043c52c406180c2458291ec2d901e92a5e31c8a9680ff016c03f52318c36187c392514d8c6e4532914c63725fd488e5e08a98950f043c543521d8c724b32901c1d704ad2d7e632810f16bd479e1318252a347151c8d15171ae2245c28eac5b12ac10e2ea02838aa38b144ca2151b980d234228dac0ab14c133be2e58ceea23b1c349854205840a07f43044c8999124472168c2d905a1466e1ea8256a30b02fc126812aa2df0adc36b94daa2d7136c13e40e592120faa070c0e1000603921aec35d13f901fe016807ea24752ec8e1956d044e45aa067c6ad019d12d626884b4824304b4090512183da5a6a88eca3706ae2cda723c2e31c8d31be380830509721eb4637503381560bac0714f578e1a36f2778ce47270a50fa723c037233536f6181934e81f705ac18880fa9a6750449f24a5d94ba29962d495a694c3)))) (q (q (ReplayFast.packedGroup 6 0x46040148421070e2baa6a5d3c5057934e604493309a5719740cf877f261134061e481890781313e2d992c4987b187c9424c378b66546a4f6c1c7104a206c4f64c1b8f5a46042114c158bfe181c1074bf7964e10d45824bdba14e101484a443397b630f42198bf697b7113421d8bda97fb190c31c85610626157a5f7c54d2539249e115801f124d176e30885da97cb50445da4bcba9aa40225d3c023002e003c00f8b9a974b19643dd4b71832206cc30e85ef174a0f241e1863709160a2c5b88d3917352e7e6f687b71bd12e6ead694f08fc318540e387e127652e3e30a81c72c6e4eca5b8c3b716e217c23c6c78d296d2da62af93710ac129662d38c4f2a35294e92d8b1894a3169c69294112a3526d60e3929291bf18540e389b490ff127c2f58c330b761e245b447dbab6e19b20cbc1970fb5201eb9787c48aff011402183c8884f0bfc3b240d7835e4c2a03bc87f100e04b403b81d701ae4d648f78cef00d65ba206bc87f100e04b406b8077021e4d6421389bd11be01dc403812d10fe4d6406b810f084e26f48f7873d0202188c0eb85b31a5a232c462880511e229442c0857f0afa18241ad8633028e05249948765019201cc0d287150aca4c6c62a8be103264e8a528c80710fe34b446588050b6601dc096935901ae043c21389bd0202075c1ad8d2b183605224ded1ef03ae40c40c88bc32dd24e841bf89bd27c649740d7828b14071e441e449bd8c46454437986d100be1e841dd931a90ff035c087807703ae21fc61188eb137927fe3ec84cb24a121fe08780d7184e30a4087807701ae201c4988bd91a5a183432888c12272113c03c8281147a2314478862310fe064c1dd88d10f421b743db8d4e90ff043c03b80d7100e16cc4988bd91a5a232c402835b089e01e414081d726360f240398779029608bc95a480780ee035c43f880703ae194408796c326b247bc6778a5902021cf42c084bb186e294a43fc0770c46075c06b810f100e40c423b96c326b21eb421391ef13fe295452d8931148a06445e196e9274229bc164913f035e0eec9f1887f0f4127fe087941300ee035c403862303ae194481896c326b2109c8f78a5b14a25844080873d0fa219b42268609117e29142e885cf113e4afc529925d27c623863718791035e0f22403c10f1852293440388e0937b30a4470c44d17b1237e6308be9126231a245ac1b30f265ce4b9992ac90d710ec52d47a786b6042c0a44511ad52162a06bc9bd171e01dc0eb840311d6035c288819307164c34468451180ee075caa280d780ee075c47586230432100c328810f2c22504c33588c1118a23c44358193087623849e082d307164ed452d89ff1406035c06585c711a2344c3bc84950f421b74331835b0a6e353c3b386f90e561d0446f8511116a1e9c404486b8ca2043cb08807703ae23aca09866b1196201498d807310d61de421d93b514b6318c468822f265d21ae98d862310d60f225c7c403086645d24ebc2732495270608d8bca937b01dc201810f232a10ec219862317d6281491c49b9a4d6081a4cbc1d7042122ce4cb91e48a1f1d343ad834a895f1d3485c40c18e22191a03bc4af0c2a01dc060810f0a1d12be08788b3018101de0608077021e098c8c484ae8183030403b8263021e26e45e989d708ee4d648f78bb7137a040490686070c022fa45228a992306232c402810f21d60d6c5ef93291ae21bd45f08073093e140a4dec10f1532072c0dd8be524464d8c4e08f5e937301dc131918913ad249e1638d4a916316bc5cf47d98b963402286c7d9285d0f4645f8849249d01de1e88077021e143430a850fa306230c40d9365124d143608788b300ed0f461e892350236030433b92f908f2078c34f8bee87a301dc08784ae83071c745f54077821e030454c89bb137e460c46288f113ae11dc8f78beb17d21cf45cd818317c234945da86dd069e01dc5f1811b246618045c78be50e92536c3d086c52a9101de060810f13ae2fa48f7873d17d62a648c188c511e2060c5f08d250dba1c742d38b9b17a611dc460889b117e227c328848100ee299c28584a902022f945ef853509764eac919861b09224e9c0b784fc830703040878b9b17a6275c8f7873d17d22fac23b82270cee060c5fe8be28307043c54c9183117e227c2cd807717ca172c30d865f0c8e142496e856f17be12ec2dd85eb093e470203bc10f1532072c8c188c31036230489c88bf113e232c30a89b9137a198c911893326c6195c3be877b03e21de4019867f17be22c496e80770f320f44316850d0a1e060c9544b9b93ae47bc39e80c1021e2fa423b82271532460c45f889f118226ec4df81e31c3a48d4080811702362f8c90884810b3650ec1c0838317c215d431693f7097612f46778bdf17ca128c5cd49d7818245d2493c44d181922ce2268aba895f10cc2268c288717043c631843b18450b4e0878c1d0876312a128c10f18aa10ec60f40c185a60e2cb7482c717860dfc3d691b3044e11dc9ea8403021e109c4599183118a23c45d3826326b247bc90680670de601ac2bf873d0c02070c302857d04a2275c60a80c10f26197c25785f1246e27f44f78927176a2812257c48b07aa12bc92e4c15a306230c40d88c122721854087819b0cae4d8c0f8849100e65c2cb0895af07a63eb24ebc9c913ad2e9e1c582d32dd20b245e1837f0f5a) (q (ReplayFast.packedGroup 6 0x27ac4b18a050e3a185c03b8fd51e12264c19781c7174103d634486950e62043c4c0896b13120d6493040d58d121a54398825d002a0424245848f091a097c8f6811b00ee162c63c89631302259c4b589890e7a05bc0b883590e3a2944013ce2509b642c2011c525104500564bc80151276043c496401d89ae38fa00ac979091600540138023003a109c07a8193033614444a980d50c3e098c051896700f6378c3ce85d51bd9035621380f50336064c28890c9129e0354a8f842701ea066c4b1898103261444864894f1312009c00e80150046254c32a8611136603544bc810909161734246825d06ba16cc46088cb118a44e440288f1085e256c2f884470e7a1d9c36e91df12ce472c0808609172e4d640f344478212111cafa81012396259a2f8c25d130226243bc8027003a00540118953136625ac3308947176a1e8c39e9737190914464b1848b0c3617c44c487930882253a0cdc1930916043c0cd819913ea2f244df4427922e043c491435d84ba5d0430a85b30cd503d64bc80150b9a123400e80f500e6028c30f86f5214e163412e97410c2a19ac461881b03e2070c30440f581ea043cba3825d2e8201dc5c7899281eb25e4131898112f20424245848d04ba5d049b588c310360d744b3861f01ea13fa1aec015004e01ec9008dd30386283c0dc40d592f20054013807906ba1c8c0dc826325fe03540878979125a245cba0898104ba4dac46288f1119620142d9807906ba0424247848d0a2235c40a581010b161cf4213451181aa043c4bc892d122e260412e85b304c60424245807303da01ec7f389670c3e03d62da851081ab1c8c4bc8015004e06e401180f500f20d74491893b12c627d406a819b1cdd1c8e34a86890e6601e41ae897923ba098c39192f086bf3aa418dc31b00f10d761ae836106be248a3bfc77f227525e6a518015004e008c00e973b2e8227e40878979122e26044a88471128527e649189fd13f2264c23889c89367258c48b8363130126966118c1d0926307a42ec10f08ce2b2a18ec31d01a201e23ebc48312951e5e3c886e30791065602c8195005e21840e587d710ba0cac1ef83db0f2e0dd24a4c60d0c9619b4465888506c625224d0c289140525261778484928f183432591e4928b252c3dd480d8b0e162428c84c9239a5132288c6f524c50d4e81683b121b101e61a9810f00f10da61f9936686a70d4c03c836908ce2b221b4c07906a614442318ae286a72bc41b48353101a2bb457985ad24ae2ba2406c59b15e50da603c83690c2a19c44658885128a2b8c4a3880d15c1251e4d0924515c9251603c83f5090a507c03c480d888226ca1b4c9b300f24c245398353129225141c983691592188c1a889b315e62bbca8d88bf11822314094913911e2251c571911b2b76087410d835923322bb492b8ae9129659aca89803d034255fc406494b8ef21edc4d2494794e626cc91d969686d3252c1a9c36915c6288c578835315d216bc4a38af306b64b1457280792c86118c5d792e1117e29cc5708129267a2b244dec9bd26b14b861f895c6a58b01e44d0c42f13650da61b48ac90a2301e44a389b31c3a5a5a1b4c35315d2288c57880792c8622fc0948233266e09841b44353944601e497d88bf02520d4c5648261267a4cdc571836993422b921a9c07914460d4c30f92c509864c040eb86090c760da468592e115c6118c6ad82490a214b8630f8af100f24bec4658805118a23c496293010986075c3048af3144618cc2d992e106a60da46af863f2e5e4be49cd847904ad4c0630f807925f6232c4428a2306a64b142618a7304c6244c57181e30c120da468552fb95e2288c98085b315e5268657992fb08ea0da44d0530988822b82980d51b13654b165768a2315e24b1456485730e862bca962c079258a4d64b8d52c593664e84b4b4bc580f6590c2d78bc4a58721f4441889f23b6512a577c079021e2bba928c34f24a24422956c10f276a1104583491d83b624748de4b4b98a2043c5a5529d821e2d1a94dc45f16514a4e4fb807712bd27ee4fd810f12f925364dd810f12994a16138936e88631124218843d163949ae25790b5217a1d3c85f44af895e1d643a990c2895f12bc85b5109a2121d5c3ae910ea4a31d543af910aa0d705c42e24f739ee60bec17c8e849ee739cc17f8fa09cdb0b6c73685d51d61379e17982e71ee61754835491b92360b6c6f3524ba4960bb417d8fd4a4973e4c17a8fa0a4730b9c83452379cf20bb473944559d3611547dd5217a42e3eea147c28f1f754756b9593f29efb193c5c783a70fc130d689d8b4e90ff03c432f887e84d3197c1344c338c2a4f425fbcb290b4e2c82292d139103e5c0429286568f5f1e243d74319893e16ec18c4bdd893e30ca535c7931a6d298e00880270312039252fcc35063d10ce8ea843317ed27b64f6938c83e707cc08485b91f8529762898bdc8b4b169452e8a5f14c629aa7b4cf7d074a0e9c1ca8f68a447041c0858ad69373064c11789b8a0eb38a41ce8df2990b56842234a65850a0a0c14e45a594ca169263dd5812c3d169683a8c7b0b4a32126ebc1070b66375c6274e059c0a4cf28cfd19f2809194e32994d124d148460c99436a3cb1c7450893e4a3ab10cc5b051c18d1e1bacb5a4c1998320b5a6a5c18d1a952da69808b690839429e246848b09f940264938f5fa28e) (ReplayFast.packedGroup 6 0x305c03c4a9b953601e25f7cbef00f1249e4938078974f2e9c03c4b9b973601e25b8cb7100f1477694f807897af2f5c03c518585b2461263bc2d918ed141e16c8506a2470b64891427785b209da5fac2d917e92dde5bb807895d72bac03c4b97972e01e28e6d51f00f1110e2218078985b30b403c49e193c201e28e1d54100f127ce4f9807895830b6456041f785b207da8cdd21300f11a6e16c869a9aeb0b646ba4a83950601e28c0c2d926b9269e16c89a698830b64620517185b2478a33cc2d90cf128ce16c8a32927b24f403c514985b25c928a3c2d92cbd451616c92d881ff0b6407f48a985b222a27c2c2d91f09450e16c933294df29bc03c4ad595aa01e286cc2d92741432616c9672a14f0b6499d506985b24dea833c2d925752a2e5458078a09f0b64926504baad201e2824c2d924892f365e68078a07b0b64a7a503185b2548225cc2d90971288e5118078a043527c03c501b85b24fc280bc2d925d1383e16c8e0e95cf0b64573500985b252ea7e1c2d926f9387616c8e1c9f770b648e1484185b2210246ac2d911a9234e16c88d28e770b6439d472d8e5a01e2189c31300f10c3e187807885070a0c03c428b851601e2148c2d905210c1e1838078861b0c3403c4311862201e2185c30b00f103ce079807886130c2403c4301860201e2182c30500f10c0e181807885930b2403c42cb859601e2075c0eb00f10a061408078859f0b64167473985b21ce207ec2d901f90c7e18f80788e5f1cbc03c4285850a01e218ac31500f11cce16c873281cf039c03c40ed81da01e2163c2c700f12a7654e807898c32d6c0878c609f072ba45634f5f821e222a078c0f100f126f64de8447276926f69568b3692fb25f44de8b8b1d9701dc5af4447889a111a4decb3712fb043c56e92ad1d964ed4087897d137a222a765d3b5021e5b0c4454ebdaa5200a2755c1a900513aa650787a09cdf000416d82e11a4d39b605c83169c7f0bd47744ded86ee0f026f3ce7905ea3a126e9cdd31d7a0b6c7554dd385e60b9c8334d439a860bcc16d8daa9a8736b41738e0a9a670ba48344c859a66321485e4d3385b60bd48464c9f9d76379c7368eca990b0ba48374c7981de27e2639c281077d2036386869c802b00544064a65802a2992632c015250921fe00a887e987700547af4c1b802a40224ffc01513fd305e00a969c9537005454d4bff802a4f8a5fcc01517fd2e6e00a8b9a97d30054a074b6d802a2db25f2c01528992f5e00a941a973300545cc4bc9802a45c25d7c01518e52e0e00a8bd681cb00540724b07802a5c42579c015233524d600a893495d700545754a43802a290a21fc015087d110e00a844293c300544f049f3802a27ca216c015085929a600a8a6895e3005461d4aef802a4cfa4b7c01512dd2bb600a8d42927f005449f45bf802a16fa574c0152491021e00a808687ab00541ea4ae5802a5bf2537c01514dd2b8e00a920495c30054a7f4ad5802a4a8233ec0150cf92b2600a96c0951700545454a15802a2852539c015240d296600a956a853b005414e4a23802a5322484c0151211283e00a931e940b00548274a03802a50b24fec015230127e600a926493eb00548a149ef802a49724f5c0152399240e00a890293b300548f949c9802a451a4dfc015228926ee00a91488d3b005434e4029802a00a24d9c68b2b39264e2fe8605041d262600a8c1a8be317c417d82ff1d2d24060ea89009303260417682fb2179260682582f5204125e685e82ff1d8925ae00a934e92cf254491f90e292c7112c21e8b3892770e4c7b58f71031224ec0db495b9c1e0c724a8c3a5075241224a7cb19181a1c74601493b92763daa4a6cb83021e2b524a1cc17021e2fe249dc1f91a890d4e1a983a9074a40f2496d5d9188e31642cb8c64924700543049711048a44da48bc6bd2c810f9e14c83e690f358447c18a56902f35749378cf08f470cc443c47238dae352234ac1b9286d1a2680d82f91d7117c682282f91dc9173617f8e808a7b068c800448f891e28044dd844d12bd004e01280130042006c495965912a1123e247894c8a2344648fb8c9e87df09bc139847903c60fba247c10f08822612246c27104da14f49c08078862f0c5c7dd807889172c1c223c10f17d1109e34193d686cf21f4441812923b65bdc11d435d8c6e4eb212ec01504e24d6a0f3c4cb023253120cdc2f9202d042630a81c708ca0fd440b81f481ab34cc5da4015802a042406a85b718f2040424689e704ba066c4fe89631326079c81894a7038627ac2d692828337097400a810901aa16dc7e18c79091a279c245810f1302250c1ac84670336056c0ab95af2e1616b44b3419b84ba3f0c3e08fcd214a16b4b9f825e81ab1a2434a873104ba0054084848f091a0354a51973b06ba043c0cd898112d626244a183590b4e1c742338fd5216e42a40ae934a86bb09744fe89ef12c628144c98a591391066e00a810f1312111407ac36700f1035634486950e62097400a81090916123c24680d5033631e4080811b03ce043c07a898112d64ffc2d389d883cf079c12e419b81aa0974ba08015021216342dc819b0202057c08d80f503cf264c49d92d712c5066e12e8109091e12342c5873d03360d3c1ae810f1302259c4b581e713110d764fe89ef13d628140f3cbe50cd1066e34486950e6203d44fe89ef1276))) (q (q (ReplayFast.packedGroup 6 0x8860e7822081f3012c07c530da7020c524ebc9d7091d44c6a6c848ea24709cc3b9869c869b0d6c1a6490dacf6243274dc0bf224524fe247893e95d756b4575431f9d360c7a4d6c9c9135a1a72621c63722612cf6621810f16794c2e000930985b60ba46b152d981e64b62980c12d28c14bfe1af9181062d4bee087844f08922faa978cb45021e312a974c07100514b9e71a82e91c1934be9738d2705ea34ba973c2ed05f6358a699cb2d089a312a295c05f04b90ed669983b51cae04fc77e43b582720ed209ac52b1fa23c1409a8de49b1b10c406e8d8d218e371296cc283063d426696c90b6886310c484c52e19be60bb470d4dfb9bf60bd417d8df09bf738941768dfaa5b30bec80f5237a5b20bcc91b52d9a46e0be47c952c59dca0bd476140b5816a01a401452bb93fa10926c6cda31b1a037264bcc970c8d4ae66b086469b4736346d1518597ea52b4b1a480d8da22032616c477230929a65ee8c2d010e29a28f2d04906ee01e2068c0d102a24792604cc0900ee2c32950ca5700ee28aa94fd0a70ac94a6e74082f91f394a5609488bf104e228ca7b85f325714a160888480a4d74f74b049598a4c311bcaf550a3a13e1d34851524983fe098a91fd04309b637f2903c9d90f8947163e88b06a2bb136c26b8e308bc317840dec6230379434e00b806f160d431e09c81331b5910c609b8430a13358bc0a092e69bef517c6fb507da38a0a7a83cc03922ba175444987f901c6069608781a518bd415e8f889e09e7b154494a4ed189da2c1a699cfd11d0204c47824c258b4e166c94e8c2498f324b40879260985b1e242f54c25a9ce166c6264739901e1afc39c4b27821e2c2a589c1ab00511e6634191c087bf1e6436683de95db476c61948d39f0a159a060c4770f7e030239dd3ef14f5115e018881488a72be40878bd88867115c087845288633634b17812f1d850c6e612810f164d080e360873280ff1f0403f8aed1626499463c91250866497cb74831b0f7a01dc21888d30e760e3c3e68231040616dc91f4431add24c0c645924d20f2431c218840915f12c4e80b901b240e2f0a576c7c10f7a01fc1368aed202e1c34966901b246608945e1948b0c020ee43d087970da22b22576c07f24ca09b43e0828713f20c6c1ea96e900fe10cc03b8c79137e1f3464593f902ce2bb485482db20f92bb617a8d3295032bb44fc431b8226492203fc0f50f820a04141843300ee09b403f831b0b6e046c1b6431b96ae2cc42208b0080ff2a04136828313f20964140843300ee15ac18d924d00fe426479e832b20ae4a2c192907880ff10cc03b828104da0a0c4fc82590ad60c6c9268a8101e204b4290815502ba2edc7688e2d21a6415c07085952a6e01fa18dc23101e20c6a540c28301e210cc03b826d250a163454085950b362d0c59b926b013e118c61681771632045c94d930295034a14136828313f20964140843300ee2c4c0f18cdb07da1f3415289bf023608c45988a8116022d544f083f722952c4e6458227185a2bcc08d8b3108c62c4a942c26d086601dc14189f904b20a04942929f191649341138c2d15e6046c0ae926f21394a7e03b81e326061f344df8113023600a45988381155d4a16078826d0ad608c4942831b83c6336c8a889e106354a6e1c08028a50b09b42198077050627e412c82810cee322c9268227185a4f54579815d20b20ca484e526f96620d645aa526ba5362cda926cc6b14f62bec1f98b0ca18b431485d87592181481e91a9233224a181c1c689e7046111a623184691849248e935926e88671f0421981131246383c9328c7998f2053c0ad835e98f3045c1368c7913f24e94029835f02be25aa491c433240e08c492680f10226045c3e087bd04da5ba41d191510daa248c4fc802907aa05742e886092462158a491c11704da0044029828b12d605748c544338f82481c118826d224a10cc321851704ae2bcc0f1929f051649341c68bc288671f04903823104da10cc006801703c227d457992330c7218fc893920503c2003413680f1250a4a844f086d52722248c9189414a54303c418d81710ac94a16006826d0dae01bc4f089232462159a219c7c1224a481c118826d250a00a494f828b08662f0c91a838ca53f383cb749204a50b09b43e0912512de1ef49038231001e0894b0c89bf0e1a180430281e30c8e197c9268bc32c9e2f941c6524da49a49be5b08b35085e2c9a926c10f249948fe1368053247e25ac360918f061d481e2db811b0a26279c9c586070f7a1f0412b8639240d49ae0878c250876319a903c225240d4996360918ea4c703c48ee51a18d564682930d26116a6165c5a052618b5a166c59e525d8ed250443385251821e2c5c1fa8a849d5317f42e78ea8a21349ac928875b2211493690b843b1849492607482252c3149162279216a47f012c0228176a42f043c03b8c66a40b4f049028b1d08722ce2909c1a91529481e9ce826d005225bc0298560a40b11142158b2aa40305e4a3b8176a3ef12448b4d1692a2547ce39e834a98e71b8c3c883c092b71744b48857b160d01e6639807885b30b644ad518f85b2463a4d9c2d91365479616c9216a3c70b649c34b7396e601e2532ca6500f13196632807890ff21fc03c4a5f94be01e222ac2d908a90a3e16c828e987730ec03c4c1b983601e25fecbfd00f1477e9c18078982f) (ReplayFast.packedGroup 6 0x355c1bb8d5907ea2c52646c007055a335c67a8c8d050133d640b825b19e93ebe667822f19fd365668182809b03341c2988d218f6e3652683c7b719a5340e6838d21107a340c17f8cd29a43172c5ae84451665341e66b8c8d1a0720f417f8cf5997617546654c8d8b96043c6464a83818e00a2003c0070d8a57c2003ca830562001a66bcd03045e334a5fccbf91a060e9c6c04bf987520ecc67a4a838bfa180cb2846ed855e140a045c08b0c76180c31985fd1506159c3768503055a0dc41d180008ddb0abc1b880010dda0f32541c08b160a16ec2aa8a83055e49cc9854a83960a1554025808b04da174430185fd0a060ab498580b92a1200a224cc00106e30b9c16d8cc481170dc42b4863b0c66022c2b385cb0b9e0dc4b1a84990612000429085cb197a34446908ce9015641e21b8c4990c7618cc0458567061e09b42e789e106122c142dd84d10c0618142fe8a8317f2471c37483710a052fe62e585d10c0a17f40dc83bd041e0ac41fe44998c7618cc045856704da173c4f08b050b76180c2fe849924921ba42814499960a16ec13181e904c218ec319808b0ace0c3c2e785210b960a04b1a84991912043c03b8c6711cb11345f3449999e235746b38cc5076608bc7d7408b84da17443028c170932022c89f85cb0ba20a049f64499860e00041898b050b76148426885cb0ba2180c2fe82632b460dc468d8d1119d2326c28186ab005e12648db88e523421edc3cd8d2086e3098c688826d0b96174402282b10372345c67486a506e22fe4939830d2b2e0004685832519ad2fe668885210c7618cc2b38cbd0612000411791b486e3068c1b84b058c0617f427f82b109f92a660438a9886e3172c30185fd197a0bfc17382f31a3600046858371055a510464d8cd7025e0abc64d8d110c0617f468b850309b628b20d1c1a3009649cc573800119ae0b6c68582a1066e341a0d1c1a3160a2fe20d1d0db24e6068c68d4bf9a6e2000257fcaff05ce2fe265fc2e1197d3c4658482f91e213fbe1798fee9d5f3abc91c4eb19fde0b6c7585331a6623ae2580cb011d694cc616d8ec89d7f3abc75f52e9998a0bb465f529585e649f43a982f9204949f617c901e9d2b0bb474a46898d120b9c1708e9c9d5f0bcc16d8eaea4a71d7c3a992212eb148f68f98ac0a4430b848124413882610448d651f38aba5c9a8aeca0f0575436e68d82fb1a093c9e7968f290ea63c9a864d3a517fe27d233ccc770e0235242898678a0771f1451f90c89db740ec17c8eda8dcb136ca3e80330dc9413672882e91c29405626e915d21b5404e2e8818710a9292e0d1950491a7429c52588d29f73447c4ed83d49d5b344467485d51a413a667df82e11f3935566aa8e869d233e7417d90009cbb181430185d125d130de61b82e905f6405261bd08705c24112582c2e11a09066e0cd82e716092fe680982f91d592f7677682f920992c2672e82e11cb12c161708e989607429c20a82d496030b6c7624aff9d5a0b8474842d5a14e432416a82ce95fb5c9c18e4af9810e2bea0cdc19b1d692bde48d8af705e60bb416d8f9126ea39da57bcfb505ce0b8473c93751f252b2e096923c94eb01040248206949707dc007966480470854011938c944b2424929802891db164493e487f88fa429242ec6151f72587205dc64f07ea02ea34fc0b92599031606293bd062d0f461fa921486df04b4b8f434b8a1616442338111252a08ecaf685f70ae1021e245836f0d3e553c23a810f010e28941e88acb020e2174582826106951a7e0878b09010e28941e88acb15ee4cf409488bf186e2c121a5c5b31fe2488478040878916043c582810f16120f4442e810f10fe0f4404388ed15fe292c57c88bf02522b2c22280f1069611d457b95bb2332040458080f50b6e48021a5c3d1021e2b2c43f8087117e04a44768aff14962be41ac88490e7a1a7c160834b02020444580912b0b6e2bf42d680f521491a7e33b810f01e20f44565848f2792108c109911b046e24dc57b81c31602290434f89e12aed292e201917491db043c43f8087118a23c439e8359176a2c22043c48f223240d48638b0315fa2bfc0438bdd17f121fe08783d11596123c4768101160a2c242178af9088a553c57b95bb025222fc88c9035218e21fa476c10f160a043c1ac83d110ba2b2c584864f085e2be4aa78af703a623b457f85a7218e1a4438e88bf1182231453a8129121623c4311920f0c5e2512476c8ed15fa184caf5960d160123b6247912914d22c04b128b0290ff2c0c57e887f15fd0f46245810f07a22bdc4768a75160a18548f98a4b0ce147ce2d385b30b5a166c57f91f314494ca623b93aaa3e72bf49048b0091db043c8f9925f1449189647688f5113e476ca8b86250cd147ce0878b050b6604b41ac83d115ee118c5848aaf2a3611dcb749359117e28fc1608101109247ca523d35923de0b0452343d1955e48d4080810f26522894245867725f25ba439e82c1160a16cc58487372a360a4c1e853298cee4be48ba92352dd2046c9458736a18f1934b5c4a8181222a02778d23510b24622754c9d71d510b8e1718ef094c7007c5314b7381ea2dca3d3c59f0f4d368ea11831692c716346d14449826e431a10bc44912c5065e10b8196a57b165c95e51218732448270ec3ef1c394c7e01f956e816b09bc05a480d84e220320f3c08303cd)) (q (ReplayFast.packedGroup 6 0xc3c045800f009607dc06cc07d00e20c3c2e580070e4a18fc31e8001084a593c1738ccb01b232ea045c071061e18fc31e86030bfa40f415782a10db60f3488b842480fb01c415685cb0ba2013c03e808b061e40c41db804f0c7e18f40b39155084a4812045c993037101f6038830f0542180c2fe860504da0ab4027807d0116060c17e8bec830718fc31d818281170a84157830f0c060f3480d86da80fb0c3c81883b705420abc31f863d0c06522c21283cd0f821b6a038c5cb0ba201c403e808a8307031c72e408b80e2172c003872503060ee46ca808b04da012c18682e900020a8405c82ad1cba054493941838116060c18691430d0a0ba46de80008307022c2e580070e4a060cb278070830718cc31d856717f2021c245818317c103662ea8cd2811701c42e580070e4a022cb27883c8117172c2e8807d809e0edc0df407180fa35bc6be85cb000e1c946c8863b0c6601c42b386050116000415083eb1a7e0f3c06c8faf2b8a2c3a06cc2a11a7e09446be83cf060209ac2e580070e4a36442438fc30d461abc3b680d908060e6c42f87c910761f540ce86f71f763392128c5cf0d9e1b346cf8d9b0d7620320cecd3f00ba0a5206cd01b2012367c1a28ce4811735bc6be8ccf0b96001c3928d910c7618cc2b3863f0c7a180c1608409084a269423e8d8b1a3641acaf382dd0b0a365c6158c2f0b2e30c203ec2a1055a01f431d86330b96001c39280710ace18fc31e819d0602000421280d90116332c6638d07081254d206cc04f0b9617441de81be811718f431f8301084a000430283eb0c7618cc2e580070e4a159c12880d9011635da06cc0390a620362128c5cb000e1c9431d86330ace360412d8d21005a18f431f8301084a0364000419d80fa18141f5863b0c66172c003872500e2159c1b8851f0dda3f0c1e782ff0b96001c3928ccb1a0e304c2498c1081b302ac12890330fde1fe48bb885b1efe468420487b71ae501f6156863b0c66172c003872500e2159c31f863d2d4e03641808001084a01f46658cc91976331c64b840903da2ab203ec0710c7618cc2e580070e4a159c06c82df0c7e18f418084252d4e18141f5819d00fa33e465581ed1aed01f618080010b96001c392853105020abc03e8c6b27310676b53819d05022a6203ecd77194e35ec26d807c833b18ccb53860507d618ec2e580070e4a159c3cd89cf033a14c46bb419d833a0fcc1cc87ed198d0e661cc83cf19d91fb62e580070e4a35ac6518d6d0a62136c55e419d8b96001c39287ed102e06741cc8aa11ad5205e2e580070e4a33e467e8c990a62136c60747ed8b96001c3928ccb1976067455040d9ad4e18141f5863f0c7a18ec31983710a3e1bb41e780d905fe32ec0f68c9681b3172c003872514ee2a8c55080d919951bb617f8cc88a3f0bfc663437185fe3302038c371061a012c136863f0c7a17443018605084a0a8405c8029055a03fc0384371861a0abc2fe83711f861e821b8c37100020abc2e580070e4a0ab4b53851f1b2235f467f8d6f1b3632d426d81ed08122aa228fc2e906190dc6186804b04da0a8405c9009055a397216fc6330c7e172c00387250c7a18ec2b38d030602000421282df06e236043db8cd71ae6102459043718b963ebc6b7883d08122c9216fc5cb000e1c941b8810f18aa30a4aad82de86e3172c00387252b222cac16fc4091ad5001e00385cb26321b1c2e78371055e0b7c5f687ec86e3147c00380530b964c64136863b0ba218cc376881706e21bd415e84f3011a159405c8028902f001c2e586c70b9e1fb614087950cfd1bb600385cb26321b1c13685cf0bfa1bb414091c113c11bb600383a306e11a8e66982ff1b41147e00382a50546014c28f96a72d060ef41fe451f8b96001c98c82a505460b7c15082630b96001c98c86030bfa14142a680530ba206e46858d0d1936345c6748d1b03da1d6c54343718b960004985916306e10b7e30185fd0b7654aa12dc7b71971022e6b58d3b08121a8a03eccc905be35da01ac035199e0bd4662403585e60bfc6b14007800e00d41de867e806b180c2fe9651000e0a0401a825b00fa0ab4362808b0c060ac41518d351152359436d83cd0672000203ec25b0a3e0ab46b1930b05fe01f4662451f8502001a16fc0390d5614c4175887684b7001c1a7825b00020b7c28f93090501147e16d831285bf001c12d8001069e0dc4140425b85be001c12d80350d8a022c301807d0a3e333c1e6830905620a8c45486da8a3f001c17a828085bf00d42fe86030f36140a01ac6ed0a3e00d403e800105be359a376c0350116180c2fe82af061a140c0b1971e8a3f00d404584d10dda205c6788d5d0a3e00f444987ed162a5c7c0968b05013e054c650946919bd2c562e5831319ea358a376c03500fa000416fc00705b60a0203ec08b282d00d6003808b09a209b430185fd05be140c64686ed20f200d46628d5704ea1cd403e8cd0806b172c12d8cf1045e2ccc01a8b14a0f3334c12d8d668ddb17f430182df0dd9355e2e58ccf19eb1edc5ae810f18c5323600385fd0c060b7c2818c8d055e205a646c34f19e90b7e00384d1055a323416f881719eb33d412d8cd285bf172c59982df162b2c94215828085bf172c59982ad006a096c2418cc8806b100c2e58b33072633146b38cf11aba147c01a8889111e207440982df034e) (ReplayFast.packedGroup 6 0x2f3a58ac42f17012c4e6f882f91b59245e1dd8916960b30f44f543f387e60bb41798e9696033d649a08fca8b4b163c7c185a495ef09847ee469fa2ea2abc06c429180960a44342869f15ed2bf608793f4959f0764030820c9587098492542d1859e0b4400f96d08e271d1c38945319c6a38bc2988dae957b16ac2d48b5e956b2154aeb4aada62e45ca554c0f5057d2a8e1ea91e084d306dc13481be954317a40dd4a8196be01dc59b488d95b611bc58b40db8072232444680da949b00dc6fb4a1b801e286a525c9ef2515240e36a8902919b097c6a340d981b2233459c46978d161a5c398852894771bc43644a29887a112c6314a1f8d7a286250dc9dd259928663838732942b081c4d5815b0b092806b79863b25b527fe0308028803b007471e90ed09b643c200ec01d1c761374877401d89b200720b1c2ff02c526664cf899893f30bcc6dc49e785ea0bfc6d649cf85d241b24d2c2db1c2d24d664282f505d21d6483649299e46018415e48a9a0da0b9c761489396020bcc808488991120bcc1738fb491135c8473c486b90d63f541798e8490d70bfc6f34857876e575241eceaf1d7d20de3f6861d1a710536b67814d0eb61d4487b414d829a43d239cc04520791a5616b91272711028e00c80110ba23b44051467990aa1ce218acf071e161d34784428f8a4e0ff20b1c74d1d91016e02d88372e5905363aa90f88093012442f828104da11dc11390d917865ba412b83b90e1a03463008be48093012407a825101a209c40a691b3178645bc1bf8a0e829b59f444440d181ea5ba418a8889029e0532024d25f051e058c349870d0e021d1cb7480d1063a20f4024940502ce1e4c8ce869482c70a3c43596e902c603440248857023620f2024c00d002202449579437057601248a2831c81a3058cb74925f01a219e40b38afc82c709bc01089d713660b640b192f490af21ac1478893115205b442b48a985761f0436b89f90e9605c41b648938dd645143a5831d0f82059c864486b851e09c47dd8e0f2036005c0078477178624a4435837f22b90a3e128828f17ea31dc8b889b3142a352415b80850122046c435488990be03d412d888904a250d4b738f8b0d161f0449a94da9113217c07a825124be03c4246930d14be005c007801f10d61cdc15b8ad5286e44743d493fd13fe279a435d2af08f2078c4df485fa40a0a020a6c0d1289e2edc08d814d04da0a1c42bc7c113f1053641e82b5029a4c3241ec0f502a2109c8c7831c81a30fbc23c930303c627e466d93a515021a0412a811b297235241c7828710ae034407a4679a6060de40f1847906f61f34131896f150220f403f885701ea406c0b8815b063a095c31c867890af094450a483d83c611e4540837b19b64be4b5187ab13b2056c50792e2807b0f2c5948b1d025a0d8c2d9803d04c22b3c50f83f107ea2be453c96e30c4627c45958b252a361114462828111e250dc4a59648807b2ca42d98b1d06c6118c01e86150c1a184c53c8b25163e075c41e888323b6546c595483d963a12141f8921915f100f658e84630b660d8c09683cb12aa2564b0988c11196231489c8885100a23c42428bcf07e229e457c862303ae23ac5959205164a252c14088d12a26064c01e8d1d286e01cc0bf957d107706840828103252d205e53d8077156d086640b82192699205e9df8ad08fdb06c458947c9830e4fb2376cadb0b4e2532367c6f50e491b36087835916c51a8ea278bb7231259320e0cc6718d216cc633812d167201dc56f8261042a074c2378d8303822aec4f88c62842f4bec10b8af88187030c8ad45d58ef247322afc31518fa0c7a294c26d04e20c5a28fc5552e4d126e84c82f505da41121f9d27d1d850f3652d844d14550e6ea768028873328ac5268a5701164a844ba8a3a86e33fbc75842fd9b5e0b9c70642df8c6a580216ecedb05fe0bec7494295825a2fb2135c26b19e60ebc694426b873e0e7467540f9821e03e2132d2e905e60be4693425b9b4609463868701062d06764c2810f140103e64358b8081bb28a42178a2a81b310d42268b1c8117286c0878a1880fb02240144071855a0364038816717da0c32038c0d900fa172c00387250c76180c31980dd0abe022c03893ff0b1e3452045c0d901160c3206ec99301b2172c2e8816b2b4601c606c830d009601f403889930b962f548aa8a4a81b318142fe8603000e172c392807d00e218ec3198567169203642e282fd0b7a162c13685cf0dc627ba06cc2dd1996333c2948ccc80fb01f406c82af1af503661568ca70b96001c3928d7700e2136c622810f167d01f606c82ad00e2172c003872501f201f406e81ed19f2136c24d8c4511120a841fa88572e5a327206ec2ad2d4e01c42e58bd480fb0364156830f0d82172c00387250c7e18f431d86331956326401e83a32e4e463c0008521196e0b9c1328c9700fa037207cc2ad01f20abc65940f9855a0364b53830f00e2172c1578cfd03da2ad42228ac281b30c3c045c5fd1f8651e203ec30f0d82001c31d86030aaa05ac07c88a91d1901c6038807d240a0c3a03ec071061e01f406c8c77079901f60458071055a01f418785cb000e1c94136863f0c7a012c9ba82a101fe397405c842507723ab2045c071061e022c0c1c16717d9022e038830f0d82022c45485cb000e1c9431d86330ac205c45f6408b80e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208c3d98d308d370a0455442d3997e2b4c59682d3180211bc34d42d387960b4c3a28ab08d37179c4f4869b248e2ac23a2cb2d197e2b4c2f389e918961d1423a954f0f5a4b5c226811117be2cf48d2837725de27bc3008c728e8b32fc5698b2d0bce25d460e42d38bce2cb460082d3188a22d416f8bde85a70b4c5ef893118950b4e91d82d28d371a6c0948cbf165a496c569469b917e31242f38b2d0ca24464696866f188a28b449689ad0b9622d432f88b918962f7c21a8c1d0cee2e0a2f3cb41188d16962178b448adb074c30a83f5290512e61ac912c87ff0104022831e871b485c59c43519662167c59b42df9a66110497842dd9f1e0e741d78fab2c123d52143c1db03aa0e3213bcb2f00ee2d2a0f3c3c91a6e330a0cdc0f52e4e26cc04d827703ce066c0b38a7501d207de90980290c462dba0f3cc7709721c1c1d181f7247645c400b9488833709dc1c980f52e4e026c63b89b30c462b8c55f918f0e6627643e286f70a2a0a1c650819b0dea1e6c1e088d308223cf40f39406833703d43448aff1942188c04d81e903360aec36582dd053e0f2ca5e83ff02b605c44318b090b0e501c45b856d0b4a1d1216ec1d911f90a1e07a89b318ee188c13b8abf13b2463c3e2835124be0a1c03882af07fa3f0cb278a95159e4aec50d427781ea5c9c04d8bf50cee188c4de82dd0bce09dc45c963507fa451434d85b705bd1a6e07a83fd055e32cc2d2427781ea5c9c04d86770bce188c16e89bd18ee26cc81e82771a921f1465085a502e23cf469c821113fa5b2a2f3c167127d1696a0386890b1e1d4c37a819a84ef03d4b9389b30b6e09dc16fc09b0a2603d45fa9257142a0b7c1fe91452c1629740ad8c1485bf58d4a4d85e70ac10b7650f9421143109de07a8167013619dc13b893f0d3509de6ba896f2e4d079e07a858f0b1a026c15481e704ee1a2c35b86b90d6a035c4b580290b4a52742ff8607182a1f04502948107da0b7213bc58f0b1a026c16f8277035e035c50a851913d50b7e3cd89d684ef22d425b925f0b1e0aa40f3858d013600a4574949d158e181c60a94810f36497c2c782a903ce03d42c682df07da2b9c13b82dd95ca223416e4ae7a28a25aa572c277135a0b7458c846f12f92b8e0ea81a9041926b6aed85a70b5a2bda2c7c92d18f2043c5a18b550b2a2d7a16fc9d715ca0ff43e088d30932553c3118be50dd62afc4ec867f0136035c1e0840f08220b7c9af930d056a07645dd80011cde03c42c78d99064e357a16fc09b01ea26b4a408e71247a083c16f8ae2935b2c24a038689125a31e42b68929821e2d52469c9d715ca0ff404d86232d9611ec10681c507820f84ae0920501e912661fe86eb0c462afc92b88b501ae0644a5b8be515d25a4c5638603099616dc01489fd0cc226b216ac97715ca188c11382d5166a2f94342868d0d26070457542d5a3662c5c4bb8463044e480c57281910c46035c5ff8be50d0a1a3434987b12cf22bac2118ae70de60b74a459324806b00d49868a1f063d00d67e186c511a60ee4143803506be419c93287ab0f361e743e282d506be31dc24c848d19962d5c23c92b1125200a480c82491111332e1af8c77093212345608b5708f24ac4112892900512d5e4448a1b84be0984b65896c85ab1234b7492bb264a058e12f8888806b058c1d1803516060b548e98e0f2075058e4698fc30f260ee431c83a30f36481491385c917861f045ab8163276a113c50d416382c60bd477687551dd1058e4bc81631d8d2d5e66582f305fe3de41178a1b22123394222886b04c21d0c2db8b5699cb2cd45998b0d0e862b443068b31187216dc5154a1ba76a111459b48d39f863e146728a1b0cbe234a50dcfc31f0a339450d906899cb46141af45bd8b7a05742c54b8d98ce2aec6c18b8c99bf579c2c24cd79ee244447b549418a162502669d1510639334617f8f34999f0b9c8394ccd9cca0bd472f4ccb85fe0bcc8614cc984060e8c38187050932191a4d2ccc9134a3892664c2e905ea382a663c9e71c49331666282ff2589331685b82f31dc933066a98f62997f311c03b8b2c9977097c8ea4cb9821e01dc62c4b0996120b9c7884cb781360aea65ac5132c5532ce0b891d4995707540144ca3a61a155418b4ca180020b9c65f493f81de03a41038993127e061c8d64c9d88ea290264cc03d1615325e9d2826f016a27d2646c737286d322e1d783a7205d321603b92b5166531fe08f89ef2c5131ae57c808700ee2f9a634c6a7235111a6645810f00ee11a46044c3d8f5a31fa1f4c90907d12bce23b8af2986347bc16b4c2f85922cec5e1407d832201f2615c037235d304e36b93df192a0c725a0c10f168103fe02580fe982302fc12584151831303e268949a96771adc8914af7821e2cea0d1cc11038209840d18bed15ee49cc48d41a398225c7c0e0826103461eb42ae80b7181d30460e0826118222fb44444c1198220e8c5f6923698232fb443541c18382075c23b90d92465303e8c08af797da2bdc9b88ac28383303c087844f25f641240e08c0c981f2fe4087844f14b52fe60458263145628d45fc8a21181e289caa78475038e185448a91611912119caf58fcd118e28c45f695ab0e8e1d241fb808713d6470a607c1c70c2a043c1fa8465118e32242424bf9821e4d648c496e923de040451382c10e7a118c8b08c891426) (q (ReplayFast.packedGroup 6 0xa04b51960b1f1a0adc15d87c52ca60b2c8d388cf1076028a351c6070bfe01cc03d8817110e08340c98c8485ab2a04351811b25420d6c43c810101760e343d2840305a60b5438a87d107190b5654086a302364a841ad8879020202ec1c687a508060b4c16a87d19246193cb2a88c111962314485880511e21eec8e5894b0c46205a16aca810d46046c950835b0176100c16a8923071a2a0438e827702364a8408080bb05a601dcb2a895f119620148e588170fa210d463547d183ae047408f811b2e66188c55f89a3096e00a4446895b06ba1f1216ac0bb08061a8c08d811d05aa2a04950835b10f204041c682d3289e248c34f96550502232c18e880524151a8e08080bb071a2a0420182d30b1e07d495e889f117e50ac49146699502163c98781f487df480c8f342d5a0122fb497f40bb802602ec1c641f599722cc205dc0bb06360fbc05d8013166a4a84169935902025ba48f7873d0fa22d7c43c835b05aa098c40b9189241a1a8c30b807b245e43ac58b81c319721ffc2be881b2b5e3eb41e981f485ab47bc59a96e926b202fc23b95ad1786188c0eb86090b9e11345f391b305aa1e44b0489ef177234721f7c0bb07de004c5e184770f5a0b4c59a87c516be19a4080811b0fa23164a5c92bd114244e40248be7231634ac1228cef18bd19a659a8477246a48cc30092450f5a11dc47e87c487df0c6c05dc07707de02ec0098477147e1cf4327807705a62a042d68669117e227c49f9235125d24fe080811b257e2cc2497c2d308ee28fc540864f0cd2230489c80772d8629ec0248afb260a2ccc30d821711fb2f0c024962d2dd20b1c5b984772b5a089c8e28af291a7193c33488c511e216b439e861301aa525c3b282770e2a03c403f85bd81ea0c7a1f7c2d30c2601dc1f784772dd22f0c51f935905821cf438687d102023224009961125422a049e888bf11962314424889f100a23c492792bf23961d9c1498b31102e1b743a4862303ae182439b83fd2c5a1e4489143ef80ee02ee58e80138b7a004c087888b07de163c2de80bb0026043c16988d30c264f4446288f1085e11145578b230e86299c25c8b210e2a498a469c5bd12450fbe05d811b0b7a004c1f78b7d2d46497c087842f12462c2c5948a790d222c8245bc35f261a1b0439845e7821e10bc49185ad165116f623b8a3f07df02ec009810f0882012457c40bb8026043c16980bb07de28d451b86130b5a4f4445f88490b7a5ba49ac954f0582040439e8c8906920a4c39b45bd87de2c5400943ef817611e40f18013021e0b4c2de842f155e248c59483ed0b5e590c1b188c11196231489c880511e2179c31188eb07de252c592810126e605240c980731a39179eba4942714f10fbe23c83ef03c6480cb51863f1776268c2f345bd8176004c8d983ab8882021a1bcd1f5182502ee009810f05a610bc222844115f20de41d5826301761eb423b8bc32b5a4d6451f911f174e0dfc30081e1024a125655f89ee8177043c18d8a7901762c2a1d5c2d300260de4087842f0756326418d43ab83ae188c087823305a611dc9ac8a3f12fa556464485b1092a11f46ac83ab1af112566ad83ab1b0d0de60878a3501ba289c32784772dd24d6451f8a370582040439e8c890cd2088623195de8027004c0878b608027004c169810f16564ed4366822708ee28fc2d690350e7a232c4628885100a23c43b386dd0442188c0eb925f24060ff4aac8a3902021de42e58c4f16ba136c8b44221add211dc51f870d1786043c5448bcf163648d48c48e1d1de202fc1318a651551004e201810f05a60884009898515122c6c22f81e308f21b349da85ad206a571c46583f7100a4c0c39b8af908560a5c140837b06f2117424a80c92af6288c51c4495853211e4169831d261a27843f280f5054e537c2e286bf003911765f4800f0d29004e08781e90026075c3118403021e4ed458d903524f611e445f8a39113e229c9db8aaf16f21f344d18bff137d08862de81d70c4611741e5840305a6184c08786cd130a261c4c193b50b5a40d4ae388bf1182230c46588c507e2227c89c8897100a23c457c842b158a0a044d188b5157e28e425b8b5d114e192c51e8653276e58145a786090a2612ec26584c9278a27642f387c5111a582c5b68b650aa620ec0148391191a02943b5878b03260ff42ec82210dba125424b84e30ece01d439f8d50907707a40bf81a91a022b8c735877900e6234441d8148911b0924b718bfe8bcf1f04aac955f06d916f622e82d305bf043c3668a89276a0fd449742d385a60b7c64743d187a23b522d2c46723a10b7e2d28ad305be28b42f385b305a60d8c08788b7161e118c5a2951b117e10bc4248b1f148e5ba22d2c2df145a179c2d982d3021e08cc1308b452a3622fc0948107267a119c6eb961f161e01cc9448a7c85bf0b4c08785a5111a5b0c56986230bce2d14327896508ce111445b8b0f03a60b7c57c8191116a2cfc30691192bd6230459e9139013603d48cd8281153a2afc49e935f2a4e0dfc03687f70996290c4f7863b0b7a161245bc2d30b4a223491d82df010d2236169810f0b4a1eb45a285e714fa5874465888506b2244c2208b0f15f2553c23a92ef06ee17248e4950b07ce08ac7078abf18c91696169810f0b4a2c7a431c6110caa2e5a3a2c6030c7634546c38cdf1abd008e333938d0046) (ReplayFast.packedGroup 6 0xb04080834b021e553c39e806b1912111c45f884906920a4c1f640dd88064a8408780dc897f5ba48a891ee81bb037451c4447a06a4464169918d14a90a7616482c705390d2e0179160843b405486e421b970a043c56b4195ae9a30a2084c1b32a95034613982712b5a35044ab402f805e163c9da8b5f150201dc21792ad165211dc0248a3e805f00bc4de8109150e4ed45af80d1166e08540ca923b163211bc9a2844f18c21e4c5b841958a2203460878b5f276a03444c3842f165214940848a870c4600bc4de89fb13d228fa017c9bd02122a1c0688987276a196422d87c1032a2d7c087897b12fe15b463091190c1a22fc46088c30252226c44b8a0502020d2c223912905a61684934913b09261de43be877b07fa1b7426f84e50982509425f802f0c5a086c10e92a90e3214d22b6cb5f01a2261c45a96f92e7223ac3c984a50c6a181c1fe92a50b0614961a58446832b2cdc10a87c108b62a1c068898716be065463088b5283a5be4b9c88eb0f26129458c86350c0e0ff495292910b0604a4a739742832b2cdc5af821508b64d1458c847527e904260688987276a1964292810f12fe25ec0e393b516be4ecc45f812923ae2ca4956839308ce08dcb0f8213043608742e48b1910ba0fd4084856d005e01640ca93ce8a4b14442928c61276a2cdc226848b0f5a08540f4823301a2261c32c89fb0f26186c5af825f29ae491c45f845b0f8a1ebc49487b30f6e34643324929889a122c06889870cb227ec68f900d0f6a199633289e9088d1ebe30d879329be1ad43d04525966e085433393b501a2261c3088a1516be230449987b30a49163e55c8b8a888f24a462d40d18a42111c59b80d10b1e0692068c7af01a227ec534458f8f5e111c59b8a81171603445af89fb223222fc09493b5089a122c2c78a528f5f111c288cafd166d111e08789b716be043c2238add2d862a1c30a87ad08ee03444fd8a69142a1f149da8b5b118244e498280490915111e08780d113f6111c594851114d23182288c10f088e2ca45af80d1223222fc0948511163227ec4de858f88ea46942e491cf00da2bba288c10f03a656ec080912b143d111e0878511088e2d6a288c0d108525d14245444796be043c0689119117e04a4b2d810122564f6a068c44716322d7c06880a3021e2b7416986130b1e285445f88c10252286c89c8b29276a1ebc5ad8511150e48ec4de45118a22122c82488628f5f043c4fd914f05ee1ebc54389ef038e287eb0d8b54942b28545af4a1b81a210bc9da458f888e2c64068810f2a9e26da223cb5f01a2028c0878add143e0b4c30989fb088e16dc289858f0c52087c3368b29117e04a4add81010b0a17fc9da84410916582c4f4c7470e9219c64f58be48b1f2d7c50d911a888f2d7c051810f15ba0b4c3098b550b1e19c445f8129113e446c31692dc81a32d7c169861301462cdc5c5965d117e04a452989e9166e2d7c169861301462e2cb2e88bf113e287c0688c5b125a5782068cb3713f61d1c3a48a2d184e11d49da8447234a27ac0684a2d88062bf24f4c0a3171628b44f44a1f81461cf450f8b8b13d21cf4516c1010222583462d4a1f8e7a287c5af82d30c26028c0878add0ce222fc0948a0502020444b068b54943f2d7c1698613014616342c7960b020227a40878add140a286e09488bf142b559c9da4a05821e56ec99c8b192a9e2ca24f4cb5f05a6184c0518b371716597494388bf03a604a458c93392a9e309a4c3cb4d021e314a4c2ca7f021e2aca1bfc37f2575260e6a184db06e125d638392cd228e003c00f8ac692d706ac32f87ed182e32c24b2c7732c820a1c89186d519dd256e0c395a2928b14a42ad848c927f097c9254937863e099442a492f8c3e5b22483c5cb000e1c9247ec8fd1f4a0ecc7a948fd87620ebc7b34291a4960a4443548d3813a0b4a467c0f502e5229e2d682d2914327ac3d0488d8a020b4a41dcb23021e30823ffc1e324f117de05082d28ae3119c088859b0e864fac11d89372bda17dc31685708fa316545e8466b842a19449f582350bea17dc9b0866a8d47130c2dc8621013a49b4ba984ff0c6618ec31f86b914e518662dc84c31732024e30c809325d919a628984e3920e0b4a270c71506bd0b56a9f8bb484ef38f42028e2a83eb3c0c26d8f0681770a0415f40a380260e3405d840308761a7c0518c8900920b4c54080bb0806248c2d6838d0c264f44460890b0c9e1e9421c869f05aa10ec0518c8903ea1eec3bc834f0502231447896a3280a1a3c34994db1b461b74b738b7d0cd1028e05d84030d3e0e3421c82d305aa248c1408a810b5a184c9e888c511e22304485864f0f4a028c95080f511a65a8c0fa87690f761b743bc919e83eb1c5438e91dd01e209da051c2d3071a0b5405d843b0806248c54085ad0c264f4446288f1117e227c8ca869f086a10e43d2812d114e07d427084e30bfe1a8c4a582d30b5a0e3430993d11182242c32780bb0f4a1eec38a80a28d470b4c54085ad071a184c9e888c511e22304485864f04ee1c744a244e3a44a1622270c5ad0e7a1d1c3a487670dba27ac1fe87a104c618049f040a385a616b41c6861327a222fc44f88a703ea0a0446588051186225c46091390c9e25744b080bb080617fc25d84cb09921a8c27184e10dba124455f87a113b21e4c3c589eb166628f44f78513025a))) (q (ReplayFast.packedGroup 6 0x4541c084cf0c322a2416995bf2c3d0e0603f8b3916ba446445f81292cb6587c5958a8908ea2792177d2db0b0e0b4c2d695ae829b2ce403f8481025256ec0a681012b5e161a0f6cb61276a07b41699643117e232c094880501462b7c2d9807f268629b499e807315124a2458d41eda76a16cc59c807f098607b42da92c12b5e11f47f341ed89864ed42d98b3906c606745a782ef15120e041fa83f716362be430f867f0dea2afca0087790f162d7495a89ef032607b497e8baf29ca35c21c0ca89218e232c4428b3906c612141c086a38d222c6a1c0ca8900fe2ce4a9e845f15be462459542ef969e18849da90c71196201445f81290b6601fc1778adf267a4d0c58d807312210bbe310807f167206740eb9133241a2abc89e820b2d56025c755407f80fe2ce40ce83811636076c1778adf08f2004c25f92f915c218f43d58677160a0ff225fc01307df1cdc36b84791c9e188412c954703fe12fc3ff85cf0c7e27bc1f786ef278d12fe25f8bc70cfd12e61428c3a85df2ce4233823307022c6c03f819d276a1b345b082610ae24edc25c923b2a9e0bdc57c87470e922d7435182d30b5a0bbcae344b996722d840ce807f276a15c49db823304c2188c1c08b1b165610ac04d925701ea0b4c81a88bf02524ce4080869f179a2afc57182811446290c2234481917e4464863903516ba2d3c18c82d287032d8459c86cd16c62ce41c0812d04c2004c03f81d708c616cc24093b711f21d0cb3792c30ece121436e83f107fa028457c87790f2644fcb248b5c89032ce423185b300fe04b413080130c42075ca75927916ba001c4a493470c1a192c57c88c1227219fc51e83bb2a890e0659c846300fe0674045825915be074c31193b50ae24edc0a6925705a640d4ae388bf07e204a457c917d047622d4595810116ba27a424c80150ef216dc61a414d8b5a495c169407f96722a2403f8b1b08c62d8412f8263002600bc1ac869107a22d3c2cd9209276d01fe0a6825f04c63bc491a815b02ba387491a811b276e045c080847303c62d840ce954f01462f0cb74873d07060e045f48481169e01fc2518bd70dd214021c2c2810d3d053612f81e304c62d845958a891672028c23c88e9276e2d8c024c45f0b360d643a181a32cde0fdc25c876715f21c5436e842b009203d40a640e5808a007c1c280e4945f39641958e8a945b0bcc17c901c837b06243d0861b037928ae31082d286ff1a744e4837e93ff56b461d49818b56167c5a3493f8b0e2b1c28c89eb1a01058618f80fd01da058415f82b5062e02e429481f710831e7c20c879b00520f2466184cb00da570a283cacd021e2dd222ac957021e29c220cc79b1a01082680090030ea23f420b0c02f063e03f40788c8102ca0c5c05c9277041240047828fd10eb63ffc155816084130c5c18f80b901fa03c493b802f01da14a420c8fd51a361d7c104900688331d643ae8d0b1fa608263cd879f1a0227fa0b0c32b1f5903f618f831701fa37ec05c81610a0d03f618f8209062e02e402680fd0a9e115401788410f361062420c317063e23548844419863e082418b80b9009a03f469792050ab2151c96583c0841308249028317063e0f042078419209d08260398a2b13021e6c9028d2f062e0c7c15c93a70a0208242a185bb0aa63a6c9ac8ac284130c5c18f80b92e3e210407e914902a608248f0893e93030b4c26d879b130105860b0924a9457531c17a94c705da4102513d07f05d2392c87d4a219ca213648804a1f89ba135c72282e91c21286e28082d31b96137426b8dc8803b00744464a1595be113c5684a0594f6113c55d49fb92320b4a03ec09500f926de32591fe930f1a744ec87890eed009e01390bc92ff42b426d90b4926718f449945038a060b4a2c9cc251696164c4bdcc59021e2d4a4abc817151d24ce3228ac092532c0c620492180e20cc413542dd85ba3e3c1d88fb2922b0c7c35e844691d71e843c883bd088d0ed60bc83b501152176574808a90530c7c8ac930c82e705cc527808a8f5f075c332471991f6325a33ac4831fd519968ce8ebc8c6b2cc42cd8b348c530ec433a45a19e0204bc73e456d89b60b4a292c6232d961822288ccad05a513062418d78888f0c7ca88930c879b02341694399861e158a1a4c82913ad08862e88b068347485476a40f989860b4a06ed0090d2a0b2cb3e408787ee021a045c0dd144203e404581a3021e28d45fc8b8108c25bd451c41a381f20e645158a5b01ba288452b892101f2022c0d1954f25ae1134522921b190e18044f441a3945603e40458a5701ba28849aa8a4881f303741308a210442295c515821501f229241e68a4513e24ebc52a40f9844228ac06e8261237a4a2402183491c9e54940c4806301f2068c3d68b9a869311d407c4221821e28d406e826114420d2c11082d30b5a40d445f88c1118a04a448588f10692289c232917d252256ec5c082130c5218bc0808c891472188c69c810f122a11144a584410f76021c38e96e32b1628bc0148c17058e58621a4c10f251228e42178b8108ea283415395248443043c1108b81085e28e2110c34b021e08842b88a310f8257d4050936d040d08863d6810f14721114220808703225aac537958917350376950810f146a0d2c06e8b8117f24d643d684772dd2075c08082c10692289c3e2873d00d6111c64482208693) (q (ReplayFast.packedGroup 6 0x270c4e38651042a08cc08385b31a5a0d6c2278c0b1316343c94188bf118a032c069845b08da31b49a185f503a2073442488f10f961f3c51f883910861cf43ed87652e5a40ac927466b8b361d0c088866a911726f4445897d13632d7c1a5812d0466098459b89f118c2446445f812913622bf2445c97d04662d7c08789bd069604b4130804913e2318488c88bf0252222c4d8d23b170d25264a48fd6935b416483d833921c1260685090a30ea21d6c873497f9b1a25e60bb808a929337ac09d8e869277322c49d83a51edd24ee6458f8091f324ec30448a991520bcc16d8eb2800f0ac4003800105a60b6c31f863d1aba357c26b92b891d337741b9813d1cf1238e6688ccc901f014c4fe8ab486ff27f4407837e919f41fc26b84dd1c2122d6842908109b23852280c50105a622d4467897f1c41233e26b84dd1c3d22d628088b505a50bb626784db16260bb41798da6899f28b474a8ec0847f08fc26748b5a16a388c26c90ae902f5b5440b4347868e538c2c948459bb2136c7cd482185da3e6a40fcf9f05da3f4a366cf9d05da3f42351cfe1281a135c88a901c8ce34c64392854d195916862d08de08cb71534aeb44818a02120416946198a9e2e8a2ead08505d2441a2e4c2af186d15b612f8fbf05ce3a02267c241048626fa24ac6051721120624082df05ce41fa240cee305ce4212221c3b920d110de15782ad143e413451084d905d242021f3d29d18990f4659785a916690e362cf85ab1302043c626438192f20bcc71f4369998e279c4fc42ef85de0bcc17f90b0868f0b4c4d685a316950bdea0b891a85df3b0417a8ede85bf3b746da8ee3047314042b64235939e26c210cc1c704664a64b0f823515f2119c2378219033e2c320d6c1e9005e012432793b3117e227c42285ad118a23c4460890b025208cc12f81ad16622c3423786272d3e040407a871f292e1eec39e82390bfe252a11cd12f2d264c742c492cd2e4e05acb9141ad889e03d20cfc4752dd605320ced327038e08cc10c8c1f23f608d41a38bb48333064c2ea419582221f42024c013021e0e3456f821518ce19440ca82d30c2619b445f8129241e3034461881b113e012433b8beb033a4ed442293b7033e116c23687c5185206b412f8abb033226d496b8b8f1762022c0808073042e032446741ad821e188c0ed8c9d13de50843bc878f22f6318a0cfc013021e319c328819505a6184c33688bf113e0e3456f8049276a21149db85ad042a04a49078c0d17d6067411b8239171a070c0838623011606b423a954f05ee327463189ef033e2344371877906a506b6024869e832b004c087804917d60e3456f8c67033a06b49da8195181a07b623a869e835b004c087804917d60e3456f8c670ca2187c0d68abb03324b5c5c7810702221bd4039808b25024eda0d6c013021e0674633838d15be01245f593b5032a303472781ad04c24da20d6c013021e0674633838d15be01245f593b5032a303448e809d042e036417b95d50dea2aa20cac2150ca2043c1b4846f241e11c455d93450252022c63188bf22ca431c62a407fa5160d7a024c013021e06b4606838d15be319c0ce80491576491c22d846d029a30a2024c013021e06b4606923b1852076c024838d15be319ca0e8c63223222fc094807f032a4ce404593b7020228020d6c0490026043c1c68adf042a319c237920f248e4d140948abb18c622fc0d988e318aa431c9da407f821e4cdc0838c2925ae48ec55d40498026043c633865105a6184c33688bf02520e3456f93b50b5a012403f8c0d035a116c23a898b032a040408393b7011616dcae741ad8026043c169804900fe303463393b50b5a1944309866d117e04a41c68adf033a0534614819511ba4cdc99c93b71576022c08085130b6e076c2c2960b06f617fc24a414daa9e0ddc8e4870d07ce542c338407f8026043c63393b50b5a184c1c6882115bd0126009810f18ce0b4c9da85ad0c260e3456f8c550092208460640498026043c63382d3276a16b432886130cda230440f838d15be08540ce804900fe097c55d8b8d08b61f343c981ad03264e7c0a641ada39a47949e0414da5ae040410a8651032606b45c7865b00e6110c045407f83662e52024c013021e319c16986510c2619b4460913918c6556c32b8abb2476194c61484370501004e59c81ed15be004c0a693b7276a0124045859f06c601fc5b082df1636118c1e88a8903ae5b9216fc013258e11e40f181f78c7e089412a8c93024907b60a693b7276a2ce42b88b6080932ce49da814d276e2d84024857115bd01265b08b39276a05349db807f03da2c6c23c927b23122a240248b2a83db2ce42318b39002605349db93b516c2166c03f81f7169e16ec0f641f796722d849da925f0d222a220f6c743269105365b093b516720d640f6808b00fe06741778adf08ce053416990350b5a571c45f8129070204042408b1b25e60b7c1f88b2b0c462be48dd958b13d207dc303912e89032ce423384811512475c92c83f71656084c2e48af8890301fca65438196725a7cb2d961f16362cac54482f70701053659c807f05de2b7c23385b90986053431d85132de62d3c0e190c70b4e22fcad781292b061622177c07f1672004c08d89c12256075c0f18b4f0d462a220a6cb39029a2b7c8f68012829b2ce403f819d08ce053458d82ef0202) (ReplayFast.packedGroup 6 0x5a449f40a1821e188c024844f2336239204ec10f01a601d42378521032e0694b4589f70092074c92d8823227211345f381990142027409385b72bba188c024809b157e2b8c4b781ad0f36035c25b8ae90ac6066c0bb41ad8136113c34d409d8b76027433f86f52dda45044d583bd196d02860698075021e11bc2908197034a5a2c024925b104611345f391390332209c400865d011609841ad8107035a1de40e681cf0bba124437a96e501424e9a0e7c9b901150736045810f24b6208c89c82d310f259ac702819300e6081a0d6c08b01a601d4087846f0a42065c0d2968b0092496c411844d17ce44e40cc8623104e200432e867f05a621e40d6860f175a4e4a0d6c08b06b6496c41388f1021e21e44a54199ad16043c55b89ed117a113c3bc82810cfe28741698b7300f6022a0cbc0490cba11bc08781970f26123c0cc847111ce491c04582d3087645945348aa683331e4c08788e4832f197c2e5846f03a6085408785eb1a6e0b4c25588e713ee049c0cb8ab7047a248c04587ad1705065e08780492e662392093c2d3042a043c4bd892d26a501d60248127020201d40d6810f15b6034c0cb8a8f04be18548c181cb089e412c45f88c301e203d4169889f103616b495e821b0b6e3a040be822f0bbd065e080810f131e026c0cc80f516e6549c140867716d624c456c85cb0632197c1699035087622fc5bd889f17064af410d412780ea06b4290810f15b6049c12f809b0092066407880f5032e05dc32f8551034a47744988b6a8333043c50a41978136194408780f101ea2dcc0bb858d0b6e16ec337821b05a622fc3a18625097a227c2268b6b2e660a048ee865b15521b74482412780ea06b40698127089e0122093cadb021e03c482580f5019605cc169809b206a2a3c461812710363f1c5b5412781ea14841408b7317de29ac0f3899d0349032e07880f502f101d60d6810f131e2b6c04582611a5a232c4028075009210ec2268b7b16d6032c0808c870a26582c2c285ff13d1032e04585b3021e33747e88bed089a2dac1408f9d1fce313c0a38f050932115c11794d3204e20c47b088690e4d01d656d8261011634b44658805118216cc0878cdd035a148406981cf17da01240e68c4f028e032c24c81a512622dac1408199092201d41698a090b6a049c77b407580ea065a24cc08b021e0744ba2973305a643ac54741cd80922b6c0458d2d1186206c2d9810f19ba09840808c87020a040c289912b05a6073414081970922152c2a7854d063a066456c85cb0876511c9658b7a833345a40cc8d12832f2b6c3098d2d118a23c4461881b118244e42d985210ca2043c0cb8a6b034a195c8b48a8f0c46252a0e6c10f131e19dc5b589311f8e2b64547861b11721f6421d8d3913fa2dea0cbc521021e26444c68281039a3e5c0cb8a6b15b1065e1c99139021e125c51e836b032e1f2c432840103962bd20e6c393227200fc40a8fb11056073451e41cfa2721484328810f132226340248a15089a2dac1408bef22be3e4c7e78efd007e20545048fb1020a040c4158613153a07363e3836b032f073c0cb41ad95b6043c0d68cdd129a431c465880501164a8c0398bf304c2230444d86ed039a1714b4a86f52d32124461f8538839b3f4474094fd187e40020d6cadb129a043c86388c31036230489c898f01a606b45478fc716d6012421d844f16f60a0407a894d16e6510c16981cd0ca6086c56c861b0f262afc4f48d0117ca111c5748a2309965a4a0d6cadb035a15a439e8adb129a0b4c0e6821b0136043c024843b16f6113c4c784b90f3612640e844b9821e12e22b4c94d021e026c0248a51089e1b7425ccaa9050207462268b6a839b1d0c47941ad813a495c10d8743129a2b6c08790c7117e227c98984bb1182226c32881ad0dba24642488c3f11d906b6528804881a7043c604850701a607340d68507021e074454f8b170cd6301425c88bf0252247c5de81010386280225cc9c52232431c6039165180507469238b16839b141c0d68b1705a616b43098ba103860744080810f0cd630149238a9f0972073439e83332c1a188c16985ad0c260124087894f089e497436e896d237603d404d961515521fdc1408568839b043c2838049162e06b49238a9f0c460b4c2d686131742070c0e881010cd6301425c81cd069e0d544b68193176211340648bd324022afc14085b7088d12e628380d38116034c58b41ad821e141c636845b00922c5c51f866b01a61cf4602808b09721d2436e85bd04be2a7c8c192d7118a04041a0832f11e22ed460185b720fa44ac7d481ad05a516f6069808b021e19ac602804924da0b4c30985ad03a20cbc0e644b98e7a012408789c5162e294460184b90c2618341698a69180d12e60878b1700922944601865d03a20404197912b114e1f6a0e8c6510cda231447888bf0252034c045810f009219ac60289c504664b5c943891f153e070c22d8c6d147e1cf43a481d10b1a16b42d382d31806188404e84c329c649b4aee84ff0dba128c35c93e9187507463a4873d0f5a194433688c511e2043c4e281cd069e0d545d381d114a21d84601871501e2144c2db92d9063e4e2c25c41d181361b74311931b042227a4b0a8aa90ad21fda0e6c6510cda2314478810f176a525c3ed876518061b7438a80f10b6e49b42b18ce10e4a16f2069c10f0092)))) (q (q (ReplayFast.packedGroup 6 0x4b492144c5825a1312131c12d0b81048e0968122824b04b4092417d825a098a045c17d011505d60ba808a82f305e4045417b82f6022a244c48901150fbe1f7808a813f027c04545b791a6022a078c0f1011503be077808a8b6b16dc045415382a6022a0aec15d011505a60b4808a82e305c4045416782ce022a0a7c14f0115057e0af808a82d705ac045415182a2022a0adc15b011505b60b6808a82b30564045416f82de022a0b2c16501150246048808a81eb03d40454085810a022a08bc1170115046608c808a8237046c04541138226022a073c0e7011503b6076808a81d303a404540838106022a12cc2590115023e047808a822b0454045415582aa022a0abc15701150a76207829c843b087444645699b962232286c27112e9141600d8c7e89ff089c57944fd985e5ba227dc715126913e63d88ba889ef18344db44f58c6e24ca279c6dd143511a62348c6c89e309c452544ef8c9a23b2276c2711f7113ae0a8951c89d356b44c444e7804a298a268c3931241131e026861887cb1eac38940d987ca0362262c4d10b8512c626884b0896f134425b44b389a212ca169c50505a5130e27e82d2897313fc16944a5894a0b4a253c5b505a5128e27882d2894313cc169449f893e0b4a24cc4a305a512262dd82d287df16e416943c389ea0b4a1c5c4ed05a50dee27482d286ef139c169409f813e0b4a04cc09905a50d1e25082d28633129c16942d58dd20b4a130c6ef05a508f627582d2843713dc169421589f60b4a0fdc4ef05a507de27c82d2812f025c16941f3898e0b4a0f2c4c505a5074e30f82d283a3123c34e41cf9806043c58841cd953e043c53b41c5983e043c59041c1954e043c53c41b5964e2fea0d6d3a916f506964e8810f12a9067649c810f1255065e4ea810f12b105de30b890c81bf478c52f40d7a44e2da2069c465175502860118b368127210c5b3931e805f0df46214023821e024c017802301422daa065c9ef2a9d008e024810f012600bc0cb802301a60794017809301962b643c98377078606d452c40d3805e024c0658ad90092043c01187932802065c1bb8ded038a0f0a065c049021e024c0178b89019611548c188c12272008c21d8b7b089e218a065c093021e008c91d802f01a62dea017c0d70ca2008c06582150cce043c024817705a6184c33688bf118a23c4017923b033a06940c9843b1762274461192050b8e26dc46892690d5e125c3bc87b70f661dec4d883fd101616b436e80ad1a9e1d8406f85330911069601180cb03b6024c8e39457263506760178023283a032a017c0230196024c0ce8b95005e008c06581db033a33bc265867729861fb434f821708ea2e9a0cec0cb0046076ca61802f012606746ce869f042e11d4aa78c9d1c9e27943a38189151609820cec62303b6471ca2b820c8333103c34f4177805e008c06581db0c4249e42e894eb0986024c48e8177037e07ecb5b80512e1a09820bbc0cb00464f4c91d81db298600bca758093021e24744d881930716008c06581db0c4200bc93c85cf0ba2012488c88d1118a1de43db88f107fa1b743778d4f13de07cc04540cb804606640248023005e043c06581772306491c96b844d11be22fc462845b08da04041978bd901160d2c09488f113a6067428985b7196a582c2c287470bfe181c450837b141d05de9f780cb8046024c12f819f0196113454c40cb8046553c39e8475005e043c8c1924725ae113446f88c5065e0404245808b11e20b545f085b722560b4c2d69497019500be017804902ee10ec41d4177805e043c0118049033e05da0cdc8f70ecd05de2268be281471ffc05141618c06543a04ec1e3014611e4261861f24f216d42dc972f092a4e6c97c40938092024c01191b300ee248a017c02f0046043c04e826304c24a4c05184790c420584727954707761e841f78ae082c300bc04e82610046028c087929304c619dc1f792f8813b00bc0458023009219740bb8161033249d4335809c83330124226810f1246067c5f34177805e15ac01181e3014611e40fb92c682c30124011810f02c100be011802f01ae19ac0bb419788762dea0bbc077021e01240b0c43b16f6067c0e840d781a6035c18d41278dea0b4a06bc10f004601240cf88e481a710ec024408da4be022a011c0231116023204ec7ad15f9026e04d808a81271134635408d811a008c765408d80462a1c0118b5f00460d2c011810f11be2e2a035c7b70091008e01180770126248c05186f50c3e043c9499359044e070423b8bc32dd247bc3d680bf27aa01ac046850d2c5a15f48bf80991791023637a861f13d20a04379808d0575024e024802300ee028c04f86f5089e03d421d831b044e11dc3d693d5057901d66a48cd28047034c087807508de0274011865108e2239c33592472d16022c169925b025222fc863866f2cba26146268b4912d216341a3860b0986172c04986092a3232aa050c44d0091008e069807503a60854237809d021e3144a96897b177e022c4fb80a1156e097c92d882524ae206c169861726ca2f9c024844f0876008c07a828116e60c6c62f81610c361e343c98f8b0f422afc4f48c65088e22cc07388408143188c04e810f18a201d406989f7177e022c0e9821508de54b44bd804908760c6c04d844f01ea02845b9844d17ce2afc57181ad050227a42238ae90dd6) (q (ReplayFast.packedGroup 6 0x40047df93711d010946128845390d6246c05c80131c1e0822226c2f51b123ff415884d91bd10946128831b8d82004c50c92650eae0b6c7e242519fba48dc92587070ab645c440f84d7104108de7df84091fbd08261048cfb1fae1d748054219ab663fb2109d54f0065077e6d28ddd011604fc6f241c58ea2004a0e0c8e9011505ee05c80f6826b04d40bd41b5a212004a0d6cd41083a00ca0bbc43b085e2c3423587c52e0e2b42084c0f907de12e203bc6bf231d00f64f78582806700cc18d80490c9e01dc0e08013206a230489c8461007a06d42d688c3112e206c084823702ee31c422687790bb6064c89d81c50f221e2c1c988bf0252278c2298091010a09440d6857108ce47ec10c883b042604044f785b503be2b1a128c78b03c611e49818cdb137e0374128445388c2004c024831b038240d445f8359021211343c8878b046e232c4028129007a06d44f180771ae21e9c2d28101107606b44f796a280670c6c024864f00ee07040099035118244e4230803d036a16b446188971036042411b817718e211343bc85db0326231447881e9240a00cc03c83631ae2015c080810703d606b2226c07708c200f40da81c10636004c2d690351186225c40d8049021208dc0bb88bf025207a42268033254e05f42d284c5039206b2226c57f10be28720bbc61b28021e4c36e8176846f012408481c100ee01cc03d80328383004c230803d036a0c6c03b81e906b2070411b81ad03c6113441d859b0e8659bc3b384790dba11940e9845288cb004c18d844d1076166c3a1846106b259bc3b2871500ee3b5445f889f046e06b401e81b508f2078c0e089e3097607cc2548575038a040412b9125240a305c90e44538c120b4c24a88591a291136230803d036a08dc0d681e300ee07a407c844d08b6074c304863f092a46fc0be811a889b03e411b81ad0382004c2308359063611340e98461007a06d40f18608889b18ec3a285850b66046a11bc1c1002611841ac8077063618540e3857108ce20ec463848501f20fdc22981d3024e1e84a0084c30ef247dc63841c18026118418d80770b1a3b5445f8129038206b42d2857107de20ea0e0c58d063601dc76a88c511e2004c2308359007a06d40f481c1020207ae0f1858d08f25a8c12a82570e7a05f40b88169044a1d9434a84e0838301dc230803d036a07a40e0883b07de05f40e4c1e308f25c542be82548383118401e81b503c60c6c03b858d1daa22fc44f801303d215ac9ca81c508f212240be88ff04aa1f3409241a58a26087a084c453089a110458e4077863607040118b1d007a06d4232807702124c8494441098c4601240118b1d007a06d44f181a50976180c08480a31075069623c81db2e5e182497c863f097e4a32084c4650b3a042c0848c71223222fc44f85750e86004a084c023163a00f40da80770212072203bc07308ca01dc0d685f70b5e590c465880508ca065e9a1801280ef065c0d28c71283a012403b8b1d0393110422941a5832e076c03989e308ca183402484612ace232c40281a5002616cc1b18149020211e412a84bf2d45069623280490c1a559c4658805035a01cc6bf8012832f065c0da410d8c2644ec249877909ca1b741fe403388c200cc638861b0f261e8436e810d1076481401e81b5063611940e0861b0b96028c02481ad04be004cb0e8359118a23c42f380f51fb10436024831b08ca070430a810d038a53dc46288f10b221e4c30d80130e3a4c443d04197807a1182086c46503820c6c30a920514d6124424f8595097a043444b88c31da9043626f86dd017500ce230831b08ca070490283930b8203d400983592232230c40d88c1227222fc094803d036a192c3088197034a28346ee8b011f96116c23c87c1032607ac0d68fd7009208640e485db09ee08dc39f8741021a1dec3be80332eb91706009803d036a119412f920506b202ec23c86dd1f4e20ec08d84950f3e028a05dc0f501751196011809b163a00f40da85df240a278c07a893d05020a5c15f85c101da039c01481a908c9179e3db864f00462c740098571129652d43b1883b0b1a2fdc39e86688bbf114c0118b1d0bbb110402445c78ae2004a2e2c5b510ba25e22e1c3a52139170636e8023163a026c902831b23be0c7c0b989790e2a09642c68013035a0d642b8925d1076184c1f741098c3a0422232c6232a9511860118b1c87b7044c332436b8d8612da087c1f30c1102362fb8210807b0c6c01e846103821a7c024831b021e1704592864b0c1a48141e58623002602340d68465223222fc46088c501360a0407a893d057e218489c88f115c60a4c0938a3d286e179c1b5819307b61f5c9b9446188c20c6a2e0c31b0b8211840e045c18d3e48140d9879323990ee604d8210807b043c01e42518f2227ac1dc89d90f8a27bc12887011a120c722dec0f90b11163e14089a1088d118600983f500925ac4b0e435786b2004a1a5c1d301f20b4a050c2d3297e12e2009c0a10696004c119897d150e05f42c784612dd247bc8c493ab05821cf458c810106ae118c509891288c3118405045bb885e01222c7c013014211dc230cf5f00910d9e0f289d8843f03e42c2401381422d7c2c7810f00260d9c594821f08c247ec2dd436796be163c08780130696041c1ab8467255a0d9c0cf848516320fd42ddc88b150d04b6096971c8b73) (ReplayFast.packedGroup 6 0x15f4137835f10d6513c14194550f8213b203fc14102e60a442be91f500fd0a4613782a5046e25240a0829100260bdc7e9817324e2222414082831a161b04191832d1f9e1a947da86ff1cf202ac3658c57072e0d5c7e4839508990e5e19e931486af3f4ca608403058a210c46c86e6865b49c4034848d0a9a07ec1bb88b729f61a7c38192bb13fa108ca1c83e30f010c8e97583218a9a12d217bc13b0eaa3a0a148c26f054a2734009426f828205cc91b831f261a02fc15a91f500d2477c128d1ef024108de6ee822f86b6004a0efc755002507069d28122828300c40ef81c10282022a0cdc91b11aa21aa0c7c023166904d622784451669033e1c28828806304d47e88031031e4d22018c03100ba3efc11780cf054e066a117c05d1f7e0aa40cdc3351f59063e018805d1f7e0ce47d682a9054e033a09ac357016a01747ce80311ff23a6413d883110ea3efc1ff8023064a0c8c193832108a23c147f890031f5a599c11b4031816a017409a803101ff0c5c2ad930c8063004c02e80b5026a148407f86dd1d323e747df834f01ea0acc1548de51fce3eb401883a5066e205441983390a66008c7238147100a066a09ac0b500ba063c07f81350639063e07f94191bca0bdc35c805d016a3a647ce8fbf031e0c4474080ab0552115c7d6882b067245dc801822f080e56ba0c7c0ff00ba02d49868135809a4bda07fc05d016a3a647ce8fff01fe3f4418b930d0d7e156c02684b505ee4ec4a1a900281ff02d47ff805d01fe063c18e86bf026a0bdc02e80b5063a3a047ff805d016a3a647ce86a7006e09fc41a887b286a0fe4801422f858a1bdc3984135831e3a0405a805d063a3ffc07f8f9d0d4e3efc68a85210932074c128822f0f821efc8018855052227f41378134852302d47ce803700ba3efc0558e990066012406c843b2db609fa117c05d1f7e3fc427484070065063e7ff801301fe017405a8e991a2a013418890010e9a400c11780eb0ab2151c0e987bd0f82191c0d6818f04e600a4128c1f300c20b4a117c05d016a3a64188900100263ffc3a69003052201345d182f72b5e017405a8e991f3a3efc20382510f6e08bc80242f7816a3e741d883af200a149c7b04251886621cc4378b6722ee0944aba429180ba02d474c8f9d1f7e1b0c80287b707621f047f88407086621cc4378b6722ee18a4128c0031efd03fe05a8f9d0d4e03fc02e80b51d320c44800804d1f3a0ffc02487b7200a08e636184b7045f1e4c22640ff80ba02d474c8f9d1f7e0c7474086bf287e20c441988130a6603fc104c521034f008c17140ff816a3e7401b805d1f7e02ac74c84b50962014402385d31ec237941d7822f1eda01ec0d340b580ba3efc05a80ff0a7a0b9c1568e81055e033c2ad90e4826b0ce47d640ff816a0c3c800805d1f7e03fc7ff82a100263eb43a69003066a56ba07fc2af0169033e7ff8de504723fe205acfd104a203fc17b831320020a0c140805d1f7e02d415280ce816b3f9c17b81351fa20af414880b509160e9c1ca84d51ec103fe7e8805d1f7e0a8c067c3211f590176067801301fe4a6c02e83051fa23e741da91df08063a04104883110ea3f9c1d2848304b7008c2284209806e0ffc40a405d802603fc7ce80cf1d024004b5e8833236e033c740805d1bca082478280bf002603fc800831f253603d402487b7200a096c80191270f363ffcb368ff90d860aec03484f1176e2e74090425b8e9a1e6c7ff4209820204bc0ba405d802603fc7ce8fe7074a0174067839680bb033c00980ff25363e7418f8fe7074a400474096bd106221d41598fff0e9a400ca27840308660d3c03980f50202052438e87fb1092017c05f8121231220d443d82a71f5a0b04104881900ba31a2104c1cf07a6143a07fc0cf01fe0c041848fd105ee4004158829081ff114c067c25b01fe3f44128830706163e7480080cf005603b496c8a0707fe20c443a801304a20c2c1048363289e1184201871d0865033e00980cf01fe3f44128830b20020c1c7ce86ad04b60824a2784030f8256bc276847f251e3794a22883110ea118438e83ff065911860118b2e819f03fc7e88251061640041838f9d04b614841ff95d1106220d443a885b019e400ca27840308661edc80280130f360a4207fc25b0606510407f8e9084b73c142308fd104b609441838f9d07ff0e947f3425b81723c141389371200211847e8813504a20cac199832f07fe0c1c7d690031fe23e7403182ab0cf6096c8b795d100523f7c20183cb28da20aa230d37106063d5c748900305420d147d643979e0a0ed41cb830108a717341d19000872f3a0405380231f3a4a6c01b830520021ab413f88330a66038c18dc0130e3a012202ecf9d253609c4096831b058e02fc1da8f050f5e0a9c1598fad1ffe3f9c02e83a5265a0d041e5847b1fe10c6e0f4929b1f3a3a04138802902fe0c6c7b0818903520e5c226c02315f10c6e01b83af045e1e1217bc37301150a463ae932a84a30a44128845305ee22242ad831b013e269c16d8fbf02723bea18dc12711190bde9b8914707690a46226829105ee21aa148c44d06361182128c25105221136b93924a85230944230846510d60a44226804b051212d2232c25108c21cd43608889009612d416d8fbd09ae13647e082b11bb5118636682f505b6400439a8fbe84a3094417a82db05e6))) (q (ReplayFast.packedGroup 6 0x8c1a840db8046036a310c0231499187e0118fb68c3b008c6484619804649ba305c023249917d601192228bd7008c67b45e7804629822efc0232241176e01190328bab008c72345cd80464f622e0c02312a516be011938e88b3008c22c459d804646422cdc02312bd068601181a081c7008c07140e1804603822ccc023166116560118b508b23008c5ac457f804625c22bac023150915ae0118b0c8a7b008c599450f804629ea279c02312c113c6011895c89d3008c56844e58d7e1cca270d093080a429226ac88d003a101c20288cf20ed133636c92fd0c121e74a0244b1824e0aea254c1d30c1111ae2dc81d3024e140c22bc5270f410f8e142831e84d3008c347868304d21e5432f861b0dd657c4009848f15f2012410b846b01ea12a49dc80eb08ae2c1c25883e3093e130a1f1c023091e186c58392230b620f8a258ccb519de019c09043e3891e186c583945519de0f8c7a28909181e4dfc27944578046133426486d503ca04942d884568953008c009821708d603d40248af90d1e1a0c13487950cbe1bacaf8848f243a158c2b28ce10956127c2f485170b620f8c2668903024a115e22b844119210f8e0118af90c36123c6778b0707c651549118f39073e3bca235c023042e012457c868f0d0609a43ca861b0dd657c424781b525b21cf436a869f088211ac2b1835f19c2127c1638b31160e2b440888b350c9e1f42235c0230026085c07886eb036a1b5436b8af921be0adc1d3846b0b6212a47c48f870eb63dd2254c2690dd606d436a846b042e0c1c34f86830d1a303c1ae8a97084a25948d542698046004c26a835d152e158c2708af9042e03cc25884a90d3e0c1c21290df07520e9c7bd818904d112fe1ad85008963008c26a8563042e03cc57c84e10d064954258802315f23dc425f8f6a89c31a3c247868d141d1356347868d091e283c26a44df81ea16c44a890e289ab135426cd2310f41088611080288953008c10b804915f20c7c078835b0952431226ac02315f23dac011821715f212c40288f71097f123c0c481b7037e25ac04482ba89631a3c14c8cd689531edc1d890228917074c261446b83a6130c24f879885ef166417b44658b62303c49d44579e923d143a68f4688a738c40978f3e88a316c4227c17d006109ae0118af92d0609aa225c02322ce2cc2224d267264110f6515861d096d10ee0be807e886f3f6c1cf8f5c87ff008c15787c128aa488c18a43f983ca5cba1f1c48f031a24249ee43d3a90e2b221dac12707f90e360d7828b29220f22171cd3900510aae0ec808304210986b718029035e023c103410f83b2043a09cc281040e552c106932103b203d49af4137802616c409b8127055504de009826105c60a5418183b5026e04e41c683970e9e1d4c19f908c872f39543ac8e52871b0aa46ff8e19066e3822171c01306b6098417181370272389c3a78e2526e20cfc70542e3802616342d885bd06b609842d582ab1e6e1d3c79a93711e4a0ce478e82a51e260b84504838d1e5d0aae130801305561d5c3a787531e660ed47a642ab84c2004c7a7875f0eb23cdc1da8f50827309842c680130b6216f42d5859f02720aac1718397036a42fc9b883d32166004c6b28041079a0f8c4d98c7704de47cc92986c106ff0dfc90243d380260e362ad838c872f004c14a82a7076a0c0c1cb875920c60cdc8474397a0ca0cdc84842e38566004c2d885ab02720b8c020839701722b2c10d90b3060e0f4a1cbd073062e0a941cb42e384364dc41da90b320e60b8c1f1c31307a728248124397866e4152171c2b124410aae09c82610b1a004c3a7875305c64dc41da839705562dfa1dac29506210e5e9b8833f20dd0b8e17181b505562662171c295054e0acc1819061066e4232130c0130b6216ac1da839705c604e409983d30e9e1d4c1308ee905663b1a130c3f91d8a086c13082b11d824c341f18e8e87f30a54153830505663a8c19b8eb487a704cc09c80131d920a5415382b31d4e3bac3ac83371dda0c1475c42e38b1a004c01183b5072e16ac1e98e67027e3cdc14a82ad05663c6c7a787590d4e3d4417183051e4d0f4e00983b5072e1d5c3a7875307a63d341598f3487a7004c3a987570b1a16c41da83970b560f4c799821b05620984797930d1e260f8e50c8a0887a7004c14a82a7060a0acc79383391e410ed6009858d027a04dc21892e5052a1d3c3a98e651cc60c1415492df0672396a1cbc013076a1d3c3a983d3026611246dc8db7052a0c141548397066e36a21e9c0130ea61d3c4b18dc51b9e373414a830505520e5c19c8dc0876b36ec0998dd0872f36ac0998dc2871f00cc7158caf0812191c3888e12871310bc21d8c912e962cc21abcd490e4620ba198c3fd0f4204b40e9432d855e0cb40e987a0865b0abc15684b7065a289c2ea432d855e0ab421b888c85ef16bc4bd429183ca0b4a137c26f088a112c5f1426f98ba10f45f8423780962b2a0a0c40323bd04ee26d8e8280ff050403f826f02760e8c459413b846e05044a4801302763f544e6879b00d63f620e0d113024504ee09d87511d09050603f826f028205cc24682910d82463c140828306120cb40e987c105ee06b42be83570662007c0e0433186620e3c0148775017a3cf4a1a43578032019c1f68388865b05cc191c57d09890bde3de84e92646108a148c14102e6) (q (ReplayFast.packedGroup 6 0x64c057883510b620cc8db8533106221d4415881d0006383416d83011be60c0c6d78037007638d43bc8ca5195238bc29888771192038c2e98009015a02a40538dc7016202cc714907501f6100c037d44f1c6e2aac03740fb86ea10cc3b787b929e659aa059c3bb2c8102c60018e0d05b60c0c6d783011be600dc05788330a6600ec29880e3014e371c41a885b1c6a1a0c35b8e33038a2aac64a8e36815f000c70682db060237cc1818daf00765af471a4003807638d416086fb05d203ec6f9831d0d5a0b8436180031086211c5b3885b107e37542f48527098e148471887290eb201be3cd8e328007040c07d803b1c6a0ba41608003106202c408080af066e0cec32e8f7f1c0638b433d806f08060f8400c83bb286d000e17a803b1c6a03ec6f986ad05d220fc13f8dd500062f1c2018f7e8163371c16d80b1080e0bac71640b190ea0bd4160803b01f60c740648e3505d20b6c1a7806d194a32a47bf80b1016610cc3da87b9028618c217ac2e10d8603ec6f98393075e59042f48dd4820700ec71a82c105d20b6c0368e29081200cc7bf841d0206371c175d5e71bbd0b863cd803b1c6a03ec71981c500261d3415d8e3706f2371c104c33b03031f0471640fb807638d417482db061a0604717853101f506060c0803b1c6a0b6c3628053096a049c15080131c66380c3ac874d066e38c471b8aa51b8d060601d8e3505b601b429080fb1c5e0604b2782af0542127c0098e331c0616c43a683371c6238dc1918dc68303148407d8e2f00a600ec71a82e905b60c346d786c504da1bec1608e2908121bf40198dd5077a17a4b1f8a0b0d1e26ea07dc03b1c6a0ba416d830d1b5e02ac355803905d6176c46487ef0ba645dcb27867f1efd00ee16d806d00760c3c15783a305fa0dbc07d80938ab6071201dc2db1be600ec706830505f24dc46d7403b9be61af416d82e1062236bc01b80ab007638a483a8409075a06046ea82090baa148439885270dee38bc04982c484131fcc3f78b6722ee105c13f403b9be61af417a803b1be638cc35382db05c20c446d782090e610bd616d82e1062236bc05586f70e0238dc17a8e030f3638cc615882b22ee0b1419e8403112238b217ac701067238da01dc2c10d7a01b401d91231c6e1b4c1e142f3a226048216dce1b00260d6c03641c59c6238cc71784d7111904fe328888c80db01b470682db05ea0bcc71a8309057e07146d7806d1c1a0b6c1798e35061237cc17a8e1b002604fc71b87571c621e6c71c86b1076218dc6e3815d1bbd0bce17a8e1b05e6004a17ac2f51c6205c46ef42f580da383416d83051c6a0c04009874f0eb238dc0998e3285e71d443ad8e37027e38ca0e2c2db00da3834181830b060e386c71a82bf0266071471b42db80da383416d8e1b25c20bd417942db864a36bc16d806d1c1a05ac7ab80131c6238dc3a78e35064f1c1c8b8432580da383417c82ff1be60bce1d18e3485b738cc0368e0d05e63d5c16d8e3685e7386c17a93711c690b6e0b580130ea638c2036c2c100da4b9c17e82db05c2386c6f9816b055e49940098e311c661d4c71b406f8806101c2048e2d298238a2036c0f505e604fc15f806d1c720c941938dd5076601ba193c04f076e06f2192c06d1c720bcc07a813f1c520e84037c0bb089901b616080f505e604fc15f826d194e1b1405d8283057a1b5c192835f0e02074489187711c52102401989bb257608a4226806f00da0e7c30485e11ba90c9607a8e1b08a60c946e342f39c6e0c9c71880130ea60bcc7194453829e377a193ce3708a60c9c70d44538582057c32e42f385e60aa41e1c3391c050bce70d8757002500ee6f98e0d0da21a6c1e18b3b05e638e435882e1027e004c718866b0b6216ac9838e2f05ca18a401d80371baa36bc2f2855927750b961708833106a14cc42d85d51b5e0c4471a87b705c90f0e7068e29081200cc3e0841c826737cc71a82fb0d5a04fc00986d1194e3d5c38691511b5e00dc34d827f106220cc43a8533236e04cc6e3857d289e02fc71884030a5a10cc07087b70b6238e443b84fd1c5e04841e19112826704fc7ab8daf006e38d435682fb04fe20cc2998101014e1734099845301c61a7629085310b72128a34dcdf3076241d459d8e3885e70bcc6e3813f1c1a0aa419b8e0285e704fc3688a8d055215f492087372dd235241188e0d063a00cc684840900320e44714413f85e604fc34d81691bbd1a6e009835b1c3519fe2048e2885e704fc70d8e3100261d7471a91450d3637cc179852101e2156c2d88a091c5d0bce70d8e3100261d7434e8e34827f386c09f8e3506be0bcc33f8e3085e71b4464a8dc70f820cbc716413f827e0bcc6e3413f827e1c0470d8daf0da204c434e85b50e951a7635a943485e74b5409fc6b51c3636bc1798e31027e1a74070852128691a7670d8daf05e638c409f89790e021f04716847f0d6a1b443f987f516ce21d434e8df323be00dc201862904b638e489190748d3b386c17982a50612380234dd145062519fe3ae80128cd738c471c866b0cdb01ac71a466b8026329c63791451c1a0c441878daf1be602ac01b86b1076218a401188330b5614cc2ea46678072167232ecdc71c1a0cfc71b4657883a13540194651919e22d2325c0210249008e011947a8c6f008ca3840d18046034231ac0230c690f4601183d086a3) (ReplayFast.packedGroup 6 0x7440f7826d120e0a0405a80650b1a065c02986c7125e06843cd81d102fa03d415e801921a600a49e28247124e1a7a00cc01903ba4f120f7c60b089a10dcb4093dd08ee4e920e8c60b0092113412f84410a1e063c274856b0c2a193c9e88bcb117e064c0948437267a4f7407a80191a95068602986c7125e02d414089070cee1e8497b81270a9614fc6c780530d8e12d48f484b6832f014c363828104da1a7c0c0c67d058e0a7423a83e880cb0a0405a80530d8e241c13682ad05620a8c032943d0a9a153c2a5853f09420d7c25b81810c1626a460787370c16097c226869f074e0e5414e8f5a830301cc024844d03021104287818f1efa13a20c0c18102fa04b400b805f15461a7a0c0c16f02b2004c4fa87c313010196363828105460ac41568049089a02d40298065089e027c25a852101e2050c39b860b1da6416486e909d08820384195818f0a663cfca158853023622fc1b28599113e1d5495f414384be00c2032c281089a02d40a18065013e004c2d6818f07ee15d2032c1430502113405a806507a20fdc2ba85a91309019605a82810286182c3638053125e0ac43d0818105ee0194096418185020a8c029826d093e58fcb27877107d627cc34f4143850201cc024844d016a12440a184410a1e063c1e881ef178a06820a1c6c705620ab4029826d013e12d425b80130b5a165c8a5892f0f4225ec2a28789007a13244f040b58502014c483826d028606042a6854f0a96065c05a81d1091205c404d8c0f06be4c9498d81d5005219dc06140b5832e0a0405a82111202081a0e8c53f0a96014c483932103ae074460783770951074613693250cee0716990823f0c8d065e1408143030214fc2a5854f0a9a014c363890704da0ff415786eb0d9e0ac41af9623035619dc0618647106e065c12c85c5045a319420a8231147d068624f853c832f4c84113869e830306041da82810286065c13481810d8e014c21e826d096e197c90f81ab12d6022469c81a10d26051418380f126425ba434f41a18cbe0a04363890704da07443d09113055e25fc4c380f10a8e4c8434f8b9d10d9065e0c0814305021b1c029843d120e09b4189830f0aae15141da84b7243e0ff4158897f222619dc501864683031b1c029843d0502241c136818106260c3c0cb84b70d9e4b3cb1f85f705a61dc44bf89ab14062ad20cbc143030215142ab80530502241c13685e9264a19dc32389fd0d3d0606140814304d2014c363826d030212dc607865f0f124c940a281d101e20c3460b81d52b324c6c99082b1256206d421f869883030a040a182690d8e014c21e8907093e17dc09392cf2c7e2774b27834b05a61dc44d581bf1b3a061c8d18181036a45441af41818092014c13680f50602004c95d874b024a04dc1c48032828b09a42b2851503a1050e14086c700a612d42fb9319120e09b409383fd0a4e1e242f1931b264a0a1c0ea80290cee030c95d869e82670a5c14c89fd18ca26ec1f08aea816b0a042268073013617dc0248133016a16340a1964311962014220819709d1050e220818e816b026c2fb80b50b62004a099c6c700a617dc25b82b1087a075c10585e90f41048e23b803282070d7c3408c190a96197c0459431036903ee00b83da81671e841bd860881635bfc0248033124610bc27b853c81270d7c05f897e80df16cc2cf897a80d727244dd92bb0456089c11480850b8a0af41ee8978807711d4019400380760b6c036830f1c6a000c0358e3880db000c71c8df307621ac401d82db00da004c0378e350f6e024c71b86f90e9a1d3c7198e31016238341818daf006e09fc41a885b0d3a1caa058c01300de38d40498e370e9e38c43a68e33000638e43db8df3076200ec16d834f00da329465482c1063a032446b8e2f263e20c417288750a5e148c19f8433028a103420588010c61024e0c080031c7201bc71a87b71be60ec4358803b23261164418887508be10ca037c03b05b60c14037865d1b8e0824706406f80da004c01d82db060a38346f980031c720ec435883111b5e00dc13f82e50b5638c40378e370afa0d5a037c03b05b60c1470683111b5e02ac0018e391be60ec4358803704fe20ac8bb833d06721bfc7168e03058a01a420184091c5253041f09661280900ee16d803b1be60be46d781831bbd00ee01d82fd25ce0b6c15790e50a3e024a01dc0031c720e8c336400380da00ec71a80031c1a01bc17d82ff1be636bc02580af81722b2a037c03b1c6a0c6c05884030006383416d83011be602bc41a885b106614cc1818daf006e00ec71a80e3014e01bc6e340b18006383416d83011be602c46ea83af015e20cc299883110ea0c0c6d78037007638d421980cd01c6029c05940cd8e3a004a059c03b1c6a02bc41888750006383416d83011be602c46ea83af08661ee43da883510b620cc2998813060636bc01b86ad0ef20d3c0368ca51952038c00480ad0152432c0d088990c62184445588010292175c2c680cd092207140998e36816302bc4198533105620740018e0d05b60c046f983031b5e00dc138806d194e02c436180510bd2303c29380b30a4238a483a80e3014a00240538dc701f6100c1ba876b18ca074c0f282d50522444c58384a7024503ee0018e0d05b60c0c6d783011be600dc05788330a6602c4293852101c6029c6e3883510b600ec0378e348163))))) (q (q (q (ReplayFast.packedGroup 6 0x340af817b00260d3c00881fb0b1a006424881eb00da063c2878ed5117e232c4628849100a23c41a68599094e118476a88c511e22304485889b0092252c100406d83d6004425084a300320aec0af817d001a05ec009820b080601b47f28de11fea3fcc7cc874d074a2a4c7fb844d10620de443a8f010b4210cc02c854f06061c7404091c907ea073a036c20b08ea082c0f580110942128c00c815f001a05ec009834f0b1a01b42c69251033a073411688bf268e431c5ea849f130908b6094933d08ee11520cec58d07ea3b5445f81290b4a11dc283406d82fa01b47f48f971fd612140ce86a1152621f42ba8b17106a21840e5887b07be1b9a105c5bb006507ae00884a10946006415d815f001a05ec0f5820b08be00ca105c0110942128c00c82bb02be00340bd81eb02fa116c1058229052e22941bb81fb2a9e1eb41bc8ba7144a013423e8efe8453119c23185068417116c1bb81fb041611a488f93ab0c0a4acc18e84ed00a2129424c8d470aee11341df86612595082e22d91bf03c618fc30441eb88b60a4c0be8013069e16340c7850f1daa185445f88cb118a04a4424880511e208a4105918903d60de4b8a422989d24e4c99b8c39020e0324019856b063a4cd4aa7420b88d24eacb7491ef154a12642764209a31200ca0cec4851106476ca8d8048832f166c4bb819d01a2116c0d1400d801a00440cb854d0d7e0ddc10485cb0416178c39887010e065a4ca8a87c4841700440fd84a10946057c2a681970412129445285cb041600341bb8019045a08a42df843b060a50cc583426981a24322116c5cb02fa075c3044209801a00442a6815f09424de4104926702f908262a693790d7e0064104844d11fa277439842098a9a4de40068011032e1afc25184a100321cc438082bb077e47bc0e49196801b00440cb854d0d7e057c1bb8019045a196c006800f02420824398422da642128c0fd822d04d2351c22642698f260592116c54d08ad08a66a2844c8417004425184a100320c4415f42098e025a4a0cbc54d04c6057a0b5c54d0a9e0c720afc0110942006425180f5057d004600c801102be05a40b88bef032d057e008816b02be12dc35c836b07fa05f20afc05102be0044224817c82d705ac25585b882d716e4104815f002200642a7854b0a7e0c7413885cb02fa4c840eb816b041608a40e288870ced08a69908017224e0a1a105c415246505ae2e59321017e090460c87ad0c8d057e008932102fa006402381ff041244c40b286c306d6178c39084b50b960c7429f815f017e14ac02f824118324ac420d81c482bf011c00c801102fa07fc0b286c3096a14fc1048721063a0dac2f1817b2642057c26241659ed60f24226415f8b9607fc898804703ae022415389bf047e10542e587d91832007c64686768023082c00c801102be082418b831d02d6153c07b415f80220064026831d261a15342dc80f48023004416482710416059400c8229001a011c0af822d0a7e2fbc25684ab01ea1314090825304fe2b24375826884ff1134b208f9484a7473413f422d8452013400c85b901ea065e18f86bf032d057e1148019045a094c0af811b17de5192129c047009a03d40b9422d8022089c2dc84c50a9614fc8f7857d23c2094c302841484530044138820b02ca00641148029045a2a8c08b811f098908b600c8165002208a41168299089908b61168f68853305940f791cc845b23341c991bd27ba23f2114c229045a0df40c6844d238e2332116cf95089a07bc1e3422989da103c958401184160594114801105ae1a1425a84b72e061a7a114c229008e082c0b28019045a03d42dc854b0a7e12b425582d7224e1a4c38782990f2a0efc3e288fb25e90a668e6844d0f461f4a116c04d04160064a86831e8453082c00c822917de516a114c229041609c4014822d07aa1a0407a82878b72131408f96288453082c0b28019050e113426880f50b72131416b854b0e1e48b2105c019001e0824114820a850f07bc1e44229801e082400b8165003216e4262854f0a7e0c7416582c7017e08a4134812d1a8e188c384844c84ff23f4226426980320aec6a38f8d053211341e480790d86448a114c6b9096e351cb81844c82cb08a40b2801900a20824134854f063a0b1c60781930b1a124413f80490066248c34f842f2caa344c461853d116217bc287427f803209a407a8bee84d308a40b28051041200642dc820b81ce082a114c0510a9617942594165845216e40288229254a082400c80f5063e059415f4229981e014410482290032153c29f831d059209c413492cb0bfa2f94b4142699fc6408422642298032014410482290b72153c18e827105ae449c342870f096e172c262922d030e5a3c0148bff2c5105ee00c8bef02f508a60288209003208a42a7816b096a516418b422980a2082400c820b81ea0c7a104c6bf064105ee18f8317009a05ea0f7c79306d5074605f81a180be04920cbc4b5009a111a09ec037270a038a032c4411781006602986c70032019405a828104da004c0cb879b070a06043058003027a437c18983090876022cb74825e827b03d4186817d089e04f473d419780a61b1c4978281002619dc00c80b50f424bdc09386cf0cbe588c22893cb279a03c480991f10289006605a828103422a844838281016a01942c6819700a61b1c49781a10f36) (q (ReplayFast.packedGroup 6 0x151400c930d057e09d440692cb0f361dda135c403070908ee01781fd00d608ec986801917fa320c2118384847700bc03581fd045a1cbc11d817901ba017c05f8a3f28a61d2404889fe8477026c12f41fd80d600bc07481ed002600bc02480e912f2481410b8445142a07f4077883d239211bc2b541fd86be331480b82e083db07b42b1831f05922064363865f096d07b6077930d0d82499427a87c481df1c1c1d1917109ca0a72035c013005e03a403580ef02570bd466240ef81de0122035c02f0f821efc009845b009203a403581fd261a00645fe82e9025607b414b806d08820816140844c83db004c98687bf05960a040a181ed0d3e188c04d83fd084a0a6415e877328724f12095c02f261a0064174822d0e2a004c02480e90dba1e6c152879f1a6e0a6410281010256145c2b0864904d60b2c30c82b1050226b40a184bd089a367498d81c304760d64274423ba56e08ec48588272c62228c968426ba96a25ecad28ada840b00bc98682b112f107f6017822d074607f43cd879f02ca08144bc817903fe097a102c165058a02fc8ac812b081e0a641e0826a83fb00bc0fe822d0746123407480e513c2081436c82b6840b00bc0fe80e90db633bc2fc897902f2097c1fe8205011e0dac17440e58b9e0394304879d0eee23ec15b41fd85e225e40bc81fd04bd03962e7868f0bfe0a644ca406b805e08b43e087bf091a582c96084c913c201ac1d19159081e553c3bb907d0f360ada035c02f045a123496084c913c2582c08a8119261a00645fe87d901ca022c12f806b0f361ddc42b89aa80d74b04264860700d6582a072c045054600a4072847b070e4aea035c02f261a08b4397848d0116097c98d8283019e215c03542c986be4a7c11640e981d20b2417e8019013e049c15f42fd824e0b6a17bc9790492022a16dc09f11190b2607480f4851300641cc421b885e1104019844d05920f4a0cdc2c9006505ae3688d4882cf109c11886d1101a352416d856281d300bc02480e9069e004c04f9205088a059c2b1914d243a0d1c24f84990a7a05ac09a819b0e7a502431a90170349066e024866905c201b4a04416b863a1094221832c82cf0124222859b240a004c0b387010e061c1c334806d0d120abc038888d093e155c33c880f044e07cc33886350ad9059e8b884e5111903a6024802f00260d54074816702d619a4222806d1d9242fc1739295074641ca0b5c02f01d2059c63b8d4924ca1c040d2930d022a4b320b3c02f06be06d480b816a81d3004c02480e90ac60c7c1af8cc5043625fc80b844505c103a6009835500921ad48a28a190cd211140368ccf266100be0788049005e03a40b380130336053c2228289034a18d20cdc16701d200bc078804900261c7c1aa819b216e451433482f6833703c4074801305f600bc170914503350bee222804885ef0d5402490b9088a01b20b3c1670062059c074802f01e201240a7844500260a26024871f06aa42dc8a2960b00da42e20b3c0f102a3012400980ef8b5a04d2074c02f01e2012407480ef02a2059c0099205088a166c5518a1505ee18d414481a485ef0bdcb05859900da249217bce0f228a1722017c0f100920bdc009802f02ce111401882898b5a063a017c0f100260d54024871f05ee03a40778289005e15644a2855b01fe085c85e90b70d8e137425b89a5010a10b2017c0f101d20a240098355005e1402144d3711c1e06d2017c0f10092004c17b9205042e11142cd83550d4603a407880ef010a0a2401489fd0ba20df4017842515824eb217bc0f10092004c04f8445111a127c1aa853d05ee05440d2863500da502409a42f7802601242228355111a156c38f90b7069618d217ac3f3074622a2175ca2b0b6e12e2174c6330c761582172ccc302c90b860c785ad0cd218d2116c22d0ac503f607e821685b7006418e42cb8b2e16b41ac8c58858b52340218978853b0fcc26784d728150a66030911312f10a5e14b90bf09ae42e214bd10321661d7c87e4293858e00ca147cd5f1ac21d4c6b2427f97b613843a99097080a42aa12ec4cb02321612116c019063d0676163819c841701840964201969619a44bd41fba64200c20f5cf1f025e3a820cec9fd150505ee32f96f90d3d05ae04f897882bf3fcc7fb87dd1fe902068f7803280db1d0c2cc40119ed21132006c01109460ddc25081fb003212440af800d02f6004c0368081033a4c840eb81eb26360aec0c984f7037a0a3c253816b2516165408587430c12201c1468ce6837b01440d985e9089a06f47b841eb8102067499081d7094612840fd81eb162e552c15d829700a2004c251837703f60ff42938609094e05ac2e8928b12f60974085874319cd07ae040819d2642075c009834f094612842c6849108c64c6c0c981eb090a0fc422681b30b220a3c253816b12f60b04085874322ce2144425884f0be644e43ef94a90bb107ae251887d1102212440088f1069a25ec253828e833b004c25081fb122206740f58201132e2b6a100c4a103f6244458b84a3267a209c400884d11e20d343d0820712f6129c29341eb8942004c1bb8491132e081c0c9846b09ee127c2538ad90ae216520cec45b08d239241144081831e128c1bb84a103f612440408207032613dc29e85e907f902060c7932103ae1244106819300a213dc29e85cb0bd206cc47c844c80db) (ReplayFast.packedGroup 6 0x12242da80130092030c6518271004e011c0608445085e03c4019831f0f5a0b1c067817305720de48f785f8819f00bc042809113fa00a42e88f3c8183024c01784890b6a004c02480c3194609c40138599031e01b432787d1020204442749329240a03c418f817301be1544048822513b603ec30280c0818716341a780f5088a1c7c06d813481270124013802f002616d42448093018603d49028445042e04d4502819f185a166450a86130b5e49842b540c381260124013802f0026030c14083550e3e3f542aa83a302c630b490240c38186004c10b8283050a1134049826d004e011c06c81810c163f2c7f4875b1fd5030e33b844d04da009c01785550d82030c0b98739008a021439680cf1e7a27f406c40cfabe23aa2061c02f0d821534226809304da085c14180c31a6e06ec0139606818700bc0ac85510a9a19dc02385b52be23cf405e95fd2cee1a3c118920704960f7415e409384da009c023802f0912026c10883fd1326188c69c820703aa303c7e1804f077a305c0df802901ea19dc0b98bb3017a3cf2013c047005e004c2da84890b1a05a40b7815d02e2024c00680cf01860a0c140844d0092009c38a83a301ca1d5430c8071097a50a43278435117e2304019889f12165ba42b7825f0c5645b41fe40e5805e12242da804702d205bc0ae81710126003406180cf00260a0c14080270e2a0124226858d0882063c06dd429118a23c40368764804f0124226848d00260d7c06d80270d3e11043a687b9058e16640c780e90fa1036e024844d00261d5434f8441058e16640c784ff0c9e065427440c3819e024c017816902e212340ae80130b6a12242c680e501b60124140844d0d3e030c22082c70ea21ee42cc818f0fa20a0c074c11109fe13a206dc093019e03941848521005e1224023816902de05740b8800d004e3b147118f33215e038405387f301b620442e980490f6e4304b27909f212a0e542ef844d077a3dda072c02f091216d4023816902ba05c4009835f0e2a0394b568f3312465ba430f40e582e205a41af8715002616341ac861900e201b43128760819f00bc023816f02e20afa061c049089a110403685991a46063a049c02f02e205bc0b480470912024c18f940b0a9a0bb2049c02f02d205c401a816f008e122404980c30a9a0e8c4c140c381260da426d84d905dd024e44983a3070101ae1558260808f00bc2da80470e2a004c36e858d091201240b5806b00e250ac46288f10ec21d0c30c407186b2063a035c0490ed223d48ed942b12f6569456d91ef1245011e02380f5008e03c418f8281005e16d402380f1001a48a418f835f223a1aec37587c50f3606648f88c650d3d011e36e802f002612242c6804906aa1c7c3b488f523b650ac09a402f80e2011c035801301d200bc049806d0b32165c07a8c771a923b9c17382f921120e8c8234093809201ac03bc44501e901c6074806b008e01c40178563002603d410b80490e3e111403685990b2e442c2f8842700a612dc0f789a880e3011c035801301d200bc07a82af0be201242cb84450b31011e02380e9005e01c42b18ce10d7212dc0288053011501c6023804900d6004c01782af0d6a03d4222914514320b84a0340478a2601240358013069e03a401780470ac6158432f807101ea111409a853d0b5a1204a04873d0a1901c60178513008e158431c8563009201ac00980e902da055cb0585850c0e093c04d81430f8216b44918135060a4f22023c06b00e203d403582ad02ae582c02380e9005e026c049807719c1024e1b582e480e3144c12e806b019e039435f8557018609b400c807118ee024a061c06b005e05d4a2080c3005e05d408d806b258217fc30380f5041e32ea072c02f019e05d408a811b0092004c074914d243a338407784b700a2014c18e80e52582132482881431ee6086c17040e5805e039403540ef805e05d403586850d8e0c747dd80f4819f144c035802f02b6582c2c285ff019e03bc342868b0d861b1c18e810320362f9410b410381ea01aa077c02f019e3384035815b2c1603a425b800f00a6039616c80f4819f01ac0ad960b0d7e030e8c780f481271afc00c83a300a60dfc7c2408b8f360592035c02f00d61234067809302f2022c08b8113008e00a41ea85d10446483408188290aae332400c4093805e01ac06780e9012611dc17b8243240a011c3df8166812700bc03580cf01d203940499205045a1cbc00c8557096e4c348ef80df0b96449400b80c308ba19dc3d481e30722511a049c7ad147e089cb74816701de383c49b81ed0125059e116872f10aa172c25b40e5805e033c007804700a612b406f8979063e4c3450c8296819f00bc2b180e9019e4c3407780e502ce003c34a81fd01220a5a0fec09112f1059e017848d0ac603a4067930d01de320c07287c500d607f406e836d02ce4a2c15b41fd81ca00bc0748563019e4c340778c8300d612342768ba709fe055414b40e58f8200bc03580e9019e11dc06f800f0ac64c3407791df02f209641748c830abe197c072879b05c90396017806b08ee477cb05930d0e0e12340748179048e039434f89e1099a2b52067c02f0ac60e8c03596e9240a0e12035c02f00d607f411d8979019e0a5e116872f0f5a28fc14b80d705322ff4184842285334c3415f880d0706549a14bc7ad091a08b43978a3f0aae))) (q (ReplayFast.packedGroup 6 0x6015800d061e0c04914922b00010116013801306b602ac015800d0a42123403f8fcf1cf23bf401c80a701c61fcc5b3827b1f2601141408fcb030211341d483950c163f649358fc881d313140134093818600ac2c68027002e003c00f80210a2e024ca2a819d01bd024e010800f002e030c015858d004e037c4fe82c70f5a000607480ab00561f642128001063a0a04b2788572c0e1132000c0ab00560034290830f1e7a32f4688800101263412074c02700260d6c0558d0b06be1eb479e40df80660124491842f2a36563427440c38156030c06f943313b644cc30387c11a99037e06180ab005603f41c280ab018603f401981c9004e129c11980490b1a037c080919d0d3e248c8ca842f2a36184c074856b1186255c0e5881b00f648440f840df8b1a00ac00680270186004c1ad80ab01fa03bc4788801006603c406f84a7009214840a4814700f604149158103085e205a082c715060a1da426d86e1108a069c7de41038186047c2be857b015603f40e480f100560034914922b17260c743ec8c310d1a1a4c14f92f50f8a094c29281bb28060f02078c0c30156009c06f82a7055a01cc009835b005600342c680fd01de20040a48101233a1a7c8ca8a6b191a03a4ac340ef8092231407840df804e030c25380ab005601fc07780df01fb4ca42be91ee81bf0e1406f40ef802e003c08e82252daa04b2061c0ab005600340138521002613141ad80c3091a342c03f8fcf1cf2085404c81f707163f4c3528b07014a179a061c0ab0056163401380ef01fa040cb7480270b1a00ac05580c301de03f408180bf01c9040e009804900661a7c491842f0502546c18e88bf258e0b044248469089503f6013801306b60124015858d0e2a0c14b748033124610bc03696af0b3103be01380c3015600ac00686390c7e19149158227044a088c1258c7d024a1f140d687cd04620e42061c0ef004e02ac26280490056003429080fd049e47849158033061e10bc023861d018503f6300860701f7049c28140ef804e02ac07784c5005600340fb838b01320ab415380fb233a03f45c9831d04e22c1c1638bb30d3e4ff464640fd8156009c07d919d098a0f3404c802b0a820c1489b9329232a00a207dc073004e004c1ad80490b1a04040e8814910022314b7480f1aa36248a077c1d7098a0232074c1d704aa478407486650f8258a2074d58b0d3d0396906932900ce049206dc02b001a009c29094550bea3bdc061ca091e0503060198049232a248c21789d90c9e13a493a859881570304055802f804e05f4990802f0c8a1efc901402f804e05f42628a2b2642075c015800d005e18fc91582430c121cb43e281e50e9500be01384c5264205f49018479018617dc013817d2642480c51581d700560034093931b0a062294017860303e64f1415d40c3804e05f42628a2b2642075c015800d0bee049c281860303e64f1415d8301057902ae0608027264205f4015858d0a42129c289801306b6030c3e087bf08ee090c23c962902c21f6479e80331f1a012406d807303fe02ac1fe8779085e13c4279818f0a7a590c21a9169092e232c22688050502313c0a59437014e0414071817f23f9036e0098049070a05f499081d72636064c01982bb0dba10bc1ad9321031e184c92e87b7190903660c9842f019f32140c740c3804e05f499081d7092a480c32287c50c46557a060c02702fa4c840eb828d018215ec2be87c50c7a285a060c28d004e05f499081d70056003426280c30f5a2e9c06040c3804e05f42628a2b00360a3499081d70056003406780dd0182030c06c91f507d9030651580270036049406081f3100d006e00d864a819f009c0be84c514564c84120828d03ae033c06cc7c507f2481a067c469006628ac015800d0f7a08c4a2780c1003e0e440618f3d000210246b440c3803e003c015800d06be0c745d982ad05025aca060ca2b004e04940d081f3021e140c319863b04ea159a055c2b105660c7a049c6b3034d013e05380e2806b371479784db1e6500be01585210f82074c23c847723b200cc0178603047a3cf43fb8035009e024c05584091d9902ae3ee8e65066e3a92049c4091d9d013e75b8eb50fba3ae201ac02b004e148401a804f025e3cac79687dd1e51013e70b8e150fba386201ac02b001a009c290804f006a024c3ee84092199024e721812f1e85013e05585e70d561a948308339221d00be0e9802b001a140c304802f0d760b54a4240479bb23bdc0978e72806b420c20490ce805f0b543cd90568057009c14a8047005609b4049402b808e00ac029804f009600bc1af86c10aa20dc429084f51992499401a87c51a6e3aec64f86af1452127444788db0f061e1c3b684391ba602be2088032805f011c025800f005e0b3a023cca301fa15540234093812602bc902802f874600bc1b4802700260d84024871f1d8e04bc03f88e3202e0a3451f40af815e009a049c093005e15542a88027199248144fe822708764c840ec821081270d7c2a9930b004e481456587ad016d00be049804504da009c04982b1005e4c840be81d70186030456585530aaa150c4d38017261607143df89be8187009c04982b102fa28cc060c03507f9024e6518a33063e011e13285510e0e24a2017c02f194628cc91b402f805e009c56580b90aaa246a017c86b07462222013c093005e) (q (ReplayFast.packedGroup 6 0x61c10885f7098a19dc91640c1805217044bb94f913ad02ae0138001005601e499080650326012407980eb01de16342cd818f0a7a4ad4b108779089a0a040f38d010c460b8a03cc0650326004c024858d004e01e42cd818f0a7a5884226835b018101e60328001005603cc03c96830f9219dc20f407980ca064c2c6807912ee275ca7c857e80f3009c0098363000200ac02480c901e603ac2c680790c9e302c08080aa8183000401580490c9e03242c68027181619bc46588050296016403988c511e20a040328193002603cc07580ef0a4213dc95a877903ce34040f4862300521b9403d87670e7a0a1a03cc001005603cc07583d50502009c009836300ca012406480ef0b1a164432a8079005206e4044862300f613145ff80ab885e06fa03dc12703e6140a03cc1930352088c680817d0aea093c3bc8611020222ba032c013000200ac02480c901d61634013806502fa4c840eb9131263601cc03c83ab085e01f203cc18f0c9e19bc4658805265d0196015806504e601e4247406581d2009c000802b0156004c2aa85430aa603bc03d84c50182529403291cd13421e2c3cd89ef13990196024844d06b601947ac40c1861a0c0c12983e50f36233422689a10f1627ac4f784c90db6162c14d84ea80f701ec000802b0156129c060830d01b5030601380010056155400984a7024e034c0e985430aa603cc07785211f9e27346858a090f7a18247c986470daa07cc14280c101bd034e1a783631396063c2cc857309d101ee0748027000200ac05580130aaa032407980eb01de148430081c30c0a181c898890900f6129c09381c10a060184014818b083e01243de87bf00d205dc0af407b809216341058125031e15d456d9251162e0d8c30b807b01a50496327866f11962014092807b2af62e7c6f4875b0f363302092c45508e20732074c001005603cc07591c703aa07648988028815702ac4cb8001005603cc075913107aa00040158027015604b4186834f0092032407980eb02ca351c22683bf0392069c25380e9237212c2074d19d0cca03a409281f31cd1069e2c6807b0a1e15d43278c0b085e04040d341c9800200ac186854301e603bc01385211bc6326c6ec8a090f3a4bd486984c51336325c1f08f8c815700ac096834f0002012406480f301d61634013807322620f540a58801118a546c0c7842f015504b60098001005615542a1855301e603ac07780270a520f5410d812d0bee17b404484c50052199486485d12562304418b82b12c9e0ff2096c0ab025a07241358316825b273410a82870259086e000802b01e603ac2aa852907aa02ac0a18281077e328c38c82b481df00ac006402f880600ba072c40301dd00ce07280328183100c0604217a65200ca0bdc40302f504ce09980328163100c058420f88060e3a103c3d30065032e065803283fb27a4019414d829a00ca0cfc19f006507de27c803283eb100c29240dd880603720f8c403105107b6965803280fb01f401941e590c600ca0e5c413006507262018680837f13fc01941a7954600ca0d0c40305a1067651f80328333100c39d4195880648120c8c4031245005600a803283032904019417f983600ca06bc0d7006505e65d3803282eb44d4019416b95d600ca0b3cb9d0065058e57880328287100c34f413da96e00ca09dc403289d04d62019404824b100ca1b4117add200ca089d1b3006504465648032821f48cc0194105a90e00ca081c4030e2103f68e9803281e3064401940e9a3c200ca071d21b0065037e4fe8032818748ec01940aba41a00ca054c403178d024e201912680ff08ac01940698f5a00ca033c2270065013e2118032808f10840194045884a00ca00fc40f006500462398032800300ac000872f003e00ac000800d0e5e004402380bf060228ec0158001004e00343978011008a00bc5c9879d22260942023c72f07c501162be8426805f1a14b3e801f850a0c72008c047005600043978045063a003491592290d0a009c0be932124061f0401791ef25f24c743ec82d70bfe003c00f8a3b157e4f740df8010808f00ac000872f008a009c006831d0de21b24009922b0d0a1e448a7879d089a351c0dd8f651b3a5b5416b8047098a036a023c045089a351c015800d00021cbc5c9922b24521a1c28991f91f1a444416e84210f820c541a29028808b00040158284800300ac006858d004e02ac0618001094e004ca2a80df008a1eb406d830f06020ffc91584228003030c2c6802701be03a404980c30156009c023812100be01fc000802b0156030c2bd802701260484033805f00d24bd4677821127f6094a023c0e9002602ac015800d008a0004054830501c6011c72b8e77066e39d415382a902763692023c0270a42013c7c88ef7008e0a9c45d404f80721acc13d81a710663bec299804e81c7009c2908f031cfe3e6c7de812f034e378c37082b31ff502a60748045000202ac015800d0a4248a4915948701c602a47818ffd1f36029c09e96bc81c748a49159487002601247428e730f6e3a243cd879d1cf635541d289e9089902a601c80e90a2600ac00685670c92009c009835b009202ac2c6852101e2038c05480a7015a336466a8f090f6a1edc4048f0d0ffa1e6c0fa814881e3121c3f987f916ce09ec7d080470e361c5c15982a71f3e3e3c36f874d04ce1f547d1876b13dd) (ReplayFast.packedGroup 6 0x74c05580210065011e013835b004a12343e0802f000207ec2278d5f214a022431181d7012a01944df86090b020742017c04b005e000401380470b62114493381fa808f012c012802b0002011a025c025000e00ac000802700320a2425f402f804a00ac000802f008f074c1a5829100e900be0278057004e16c43de87c100c200bc000802706b6012a017c025000e00ac0008051096e1afc017921d008e0ff4a5740618f82009c2d8800100c2014425b868b084e0db40fd4061804a00ac000802705be15a4098804b809607ea02bc0270b620094003802b0002303c2b189170f82195c06b83050ce610c413b404f804e16c401280070002172c32f914f0c36018424780570f12303c0a28561009e278428b851328aa4c0436a8b0680c3197c00080272df2114202bc027005600041fe8450809f0094003802b0002009c2b18c830ac215a416f8643026204bc107850100ae0c14022404b804a001c01580010ac6140400e8305000200ac08b8407027d0086003872f004202f44f785cf10a900ce1108120804b004c00080270096013c0fd844f0c460d6c0eb8025000242946af860900ca09c400380330daa03cc000806122a10196afb811680c316041b6404f800e03ac079802b0002009c2d885b300de03e40d281d3069625dcacb80b680971f04019c025000e03ac0158001004e06d4009855b06b60a3c280804f0c46012c03087bf235a00ccb05824b024100ce0128001005606d40038013004e0d6c147804f00961efc8d6855b0a0201240758c7500de3cc40fd861d048610bc019404f80260136000802708a2113c334806e80970004012802b036a156c0038013004e0d6c280828f0e5a0c4c185862300c21f1403486770f52461c13f8a9b182e063438582b6804b004c0158007004e0004025845107fa1de418185b103f6045c012817b0099009600383030002009c02585b103f6045c22881d7069e032498d8073004a052a026c001004e07ec06c80488097009c00085210096167c2d9806f12ee080407c804d02fa00040d2800701e600ac3e0834b21924a3a026c02b000217dc288404b800200c4013800701e600ac000817d0bee28ac446829105a60d1c2ac85470c0607cc1a489d90389010631c8078800f013c009802b0002009c1b0804b000e06d402085b111aa08d2020c0010056001c0da804b11aa009c02580010056001c0da8041009a156498580650f8203f456540b7960e0bca032c02700020d84003802b09f60b0c83840418002001c013836106ba2a5c0208235062e167c05585ff01f209bc032843908563172032c02b222e0112020c007000200ac0da88d50095001e02593710096000401383610056156c28080410aba001c7378fe1281a494c3de8064815700ac000848a800f012c000802706c200ac2ad8501008215242ae8203000e1c0c032c0b71595012e0158001004e012402581b5198a0d7c22285b1202e06941a8404b8092000401382f50b620194932930d202e06940254065804e16c402480010cd2012a015c02700260d6c0558001004e004c05c818f0b6607ec0eb80490c9e00ac03286dd0286221c093931b296a064c3db80ce81730124217802a80cb004c013835b0562004c01381270b62019415980490056000484e901f032a10bc05581e90f36100485d8865105a464a055c001004e004c2288126805700ac00940798002190c54b83110ac100ae01580270b62049a025c44506a100ae000802700560d840278d5f00f23f8411a88a90096157410181f7159501e6015804f00020c9c66280b90056009c000804f046e126a027c295004d00ae015804f06060c441a780c90dba0004013879b00f2421c3b488f510060aa482e8337028d01e602480010f6e422c00082a920be0cd487983390f824432032c00100ca40bc1d8879b21c50196000879b12a1013e027802706b6000484e83a900c9013e226828100561b74013804f00f20c5c1ad8715089a012400085211abe407c84e90ad0ed21acc98f803f260e23bc4188833227221d48db825b093a11f432a860f214a072c51e407980920004013830b06b642dc3db80658f3642ea027c02b089a000401385590a8e03fc1ad8d5f018100ae36e8001004e00ac38a804900ca013c2268205261a02ac1ad8d5f1d861da401b88ef227201e485685570a8a03060f6879b078101e6000909d0a421acc98f9307106220cc43a91b704b6127423e86550c1e429400f8a3c809f01940158001004e01e4055830900322ff41588c83009e25fc1b98249264102ae000802706b6407a03cc001004e0d6c2e1406580020a24032879b12cd0196015844d0f36275c09e872d141d00ae000822d004e158c00c831d03361ae48a6921d020a012409386eb0222113423284df0f6e26ba012c80101c9000603c80ef004a29ac2478d370f12453c30d8065000200ac075802703561fb441b8d93264201ec28284c480f3000401580ef004a29ac226848f1a6e1e248a7806503260124079858d036e050c220818f0a1e193c33786151186206c9a8856b0266139a012c065000200ac02480f300f202ac06081bb12b606e414081851a021e44069879d0049034e0139321094e036a012c5d1004a009c0008553098a10bc0b140c1804e00040158079264201940c9855301e603ac2c686231a7203042e881d50352)))) (q (q (ReplayFast.packedGroup 6 0xbc02a80ab026d00be025809e801f012c007402d814e1882007c0f50003021c03d802f00023d5c0c1900a8003012c043807b002e00bc007858d0dba00040ab9017034a429c26e84e30309003e0078e0f17ba014c8824001805e005c03d80870dba01045ee8f51220a3bb415686c705420694000906521d200b41a0805b21f20f2c1e790d10342007a020c02f0dba1c34853858d0082054410f81d305221d2a020c2ad02da3dca017c0170152021c2c6813f2162405c46a831f0d8e014c4bf804b0002027a00bc04b09ae163436e849105b5004635f80b8800700bc0be862300e200bc0be932103ae004403a82fb017a02cc044820d00a2005c020847d043a000a020c0e5118a23c400e8041009a1f0472640418e7a16ec0404017811200bc0be932103ae1774226888715c6268c17d828101660834028801101ca231447888cb110a184c0388075017a1b740b1804d0e2a5aec046847d002e0104736831e802f1cf437580e5118244e446188bf00ea0aa403e8d3d20b6381c124834903d6182456380f7002e265203ec44d0502184c03a8663012a092404c87e500f9026630980750cc60f641eb83cf1c560d147a08ce326ad025671e8d8521da40e426985fb2361023605e8485213a0aa41a1905881130044017817d2642075c05980e51196201403a80bd00e602240ff8095029244c4080823f24060124045c42f024501f60cd865312e501c6017817d2642075c0e080b280830a044d180f7063d00be0088075006207040178a2b037203e417d800d0bee03ea017c01100ea00c40e081b901f20bec006802f03a6049c2818073008201c40af845502ee03bc1fb88c10a0e113489c940100922b6421781e480e3004405e8071020e03fa038c0710265010600880750062070417d800d024e06e407c81d30a0602640398041005e02f40cb807d0092546c32788cb0fc22214038848480fb004403a82fb017a057c22a80ef0346141c22d845f144a01a40bc407188ce1152017c01100ea01c2008c137157a02f40088adb03f6041c23381c1024e00bc03985f718f615d2017c1c105f60712008c137157a00bc008844f013a06e2008c02f002211340c88112802300bc0f180b3038204dc55e84290c46078c05e80670022059ca928cdb00fa0a5415382a902d64b243d086c3043a11f400e407d90fe4272017c08d02fa075c3118b17026e2af44bb80b3038202d404481ff011600bc14a82ad12761134024842f00fa0a4c08b402f817a42746af802f07e24f145bb844c81170ac404540b582fa02cc0e0862308c604dc55e80bd26360bec0c98051016a1b74092897b0e8a03042c8973907560122060c6dd23d6225205ac193038205f409b8abd12ee140400e95e70ad2042c4bd80b50b22124c8ab8e41115a04bc44e81470a7102d60d581b10f822b1a028c051016a033c0de81a68167188c09385f726360bec0e282d3111a180c06080b2838b06e400680f913f5023609b8abd0062070404680718b7601c2046c1d7011901c6227817d0372085c2be8080802701c400941c386aa004a036c06d0025000600084b4838300042dc41bf800251920dcc00104c506de000858e81ef000407b41b59282004a0d4c2190025069e00084b2834b0e5c00940a1800202820cdc001039d06560008914831b0004475418b8002111a0c3c001116d061600980010b2505ee000869682ef431c00940c5800203120b1d25d0025057e000894c82970004b9341478002250a0a2c9470025035606a8012827f12bc009413d9296004a09bc001169504ce6eb801282632944009412da1aa004a095c00112d1049629b801282434b4c009411188e2004a07fcd71002503f6692801281e70004a7040ef8d22004a075cbcf002503a600096e681cb40d400940dd80023e2a06dd52f0025036600094de81af0004a7d40d3a96a004a068d36b0025033e00092f68183000429340bd86c6004a05cc0010e6102de00089848157168c00940a98ebe004a043c759002501ee3a9801280f3169c00940758b66004a037c00107cd01963b0801280c31d9400940578002198202ac5ad0025013e0008460809b1d9c009404b8002004c2d985ab1695011e3e2864109c501060e983cd03e601ec00682d2805f00041b7812a805753bcb384027917e04a48cc4025955a0f12010c001020211842b59173117e04a444f83c50b32046c274801b88de5a7a003c28b00a900060098021005600040138025005e001cb058669258216c430381fb07fa4c6c10880810152303c12480dd09a9001e0178027004a0104a2a81d700364c04010802b0002188c1fe931b04220204054824901ba13543e28807000e1b0c1b34041809200840008027008204dc04081fa808304dc1c4402580420094026402f80420132012c001004e17dc2d881fb012a02240248021004a00ac19880810ef21e9400385630e2a06443278a112ca9001e0038001004e0064232823880430094003802b0002009c01787c100420a2402386230bee02541fe85b103f601040ff9131127611343cb878b03de27bc17492ab00e901060eb8007238e4a346078040808f00bc3e08001004e00ac228844f02fa0f3404c85b300de03441348331031e2b6c2ba87470e9227ac0e3808722a50086012848d0002001c11687bd005e009c023806f0b62069407c83cd0132) (q (ReplayFast.packedGroup 6 0x132c08d93c50c26008c00a873d0c0e012406a80fd0f820d3c36e89bf01220af2011c015118a23c4460890b0bfe020402480cd000a10e43bc813d0286267c14080d70269008600a818f02ee22fc44f86070036008c2cc8021024602042c0810e804706d400a4021802a063c03c8177118a23c4460890b0bfe08bc024813d0009006e2b584e9005600540c780790c9a00bc30186070bfe13a42b580270b3203e426589df117e23044628129121623c49e28021241e18bc00d825f006215e40248ef9019a008c3dd4027831e13a400a802702ed00d606f8029022a146c14980e72032191a017c18f09d215ac017825f0037012400a8177117e04a4907801b0c5e00543118177118a23c4460890b00f2193406687bb0ef204f41fe8333006d00be00a802f031e05dc46288f11182242c44d88bf025201e432684e90ad600c40e08021241e18b43178049019a1eec29a853b0ef2124424980c90a7a33bc8bc861b26fe04f41a78172805f00540c78177117e04a403c84e90ad600bc12f8031006a00ae00a802b031d00be00a856b031e05dc45f812900f21934274802f0062044401a40378dba04c2017c0150ad6012406681d3031e05dc45f812909d24c84017803587de46642cc402f802a16dc46288f11182226c0c780790c9a0bac16984910dba14d427780650a12166439e800a805b124c29e4023869e04f200ac0150091007618f818b01ba1ad4a6d4015809e10bc011801d04be00b4011815f009e04ac00e81370b8e01bc3118003088a03d404d8441089a2afc14081fd0316549c0b48014805b013c01680c3075500b6011825f0039008e0278003003a096409b80b72c3a232c442802301d611040cd81130899008e217804e803b013c00e81372c3a232c442842f088211340cf80eb0335007605b804f00060ee40278003088a076c0ec8441089a03d4140809b26bd005e07a818680231cf4040400f81b61662005c3ef09c500260248005085e06440cc890f00f22bb2002c7a5085e013c0668ba48003001400b800f02960c2c1d1830500020654004800b001a0042005c00102960c141d1830b001e005c002819500121a9c016832f001500260a586a7005a077c77783b1001100460a5830b002e1a9c0078005005a0044195832f0f823a7a008c14b0616005c353800f000a00b494583ef0f8200441978ed680231a9c01684db065e36c40b78e7c80171f0476c400982961a9c13c88330fd618dc0ef8ee7001a3b8401f800902de45ac6dd400983be3a1a002c00f03be0014004815902de3c2c004814b060a00140078017012202140b7815906160e8c138800b052600a4353814b032a00443f1814b04b611fc3e08f0080230ebc1ce83b11dea062479d400b8012001400b86a702de05640a5830b1cae1884052809280131b740a583a3060a0afa002c7070dba0014011800f002e077c0a5830b060a25e40048a91106221d41d180010dba002c726819502761f0400e847f04b64b241d890fe80171c1c008400982960c2c38380010dba004416f4005801e005c0a5830b07461c1c182800104e20044042809f012200dc353814b0e2a39847a08a910c4206544188833014a001400480ad1e96236c299802900160ec40708ef320a606243c1876d1e71005e00b800f03be0e8c000802f208e00d4807803906563c6201cc001005e005c01bc15500b900d63838011074640fc0a5830b1d2e00e4182819500c64abc3e083cb207240bc23f895107f6219443887f104b616740a08f18805f005c00781df074605bc7d1802f002e05bc00783a3006a0cac7c740358746005c0b781591ded00be00b808502de05643838011001e0e8c9578f9b1dee0f2c0a5830b07460c140a581950f8228341978e9306a640b44338666802f003c0ef814b07460c1436e8017005e003491f8035006e136c78b87c1065e40da01bcdbf0f820cbc6fa4035a3ea0ae2017c01707461c1c0008df909b6004481f40178e0e1b7400b80238022223200bc00f03be052c18583a30dba00341f7801700464a2c0178dbf065637ba017cdb3005e3c3c19487c11e2900be13e87e70fe21674517402383be410c6fe8f1b1d3a00e413e95370b39005e0a583a3060a057415c83791f45003e0a5830b07460c1400086dd001e407c006901d002e37c426d83ef00460ae41bc85f90ce60202011c14b001a40746f884db1d1e3c4c2f587f30fd259fa00bc14b060a003c1d18001203e05bc7c9400f82960c2c007830500023b0c00b8dad02de39e200bc14b060a003c18580011d86003476084db2d12016472f815d1cf1003e0a58707060a1b7400b800f029600bc0528022805f1a9c310402382960c1400680a700463cbc0ae8fce8047029c00286dd02960c1400b800d0046136c01a815d1bb9008e0a583a30e0e0c141f796891b8a0ae49458c310bf1005e0a5830b07460c140ca86a7029600b4000814b060a1c1c00880170d4e008c798816f1df9008e01b814b06160e8c182827102b202fc85d83b10c52008c41580050012207402f800b1eea010c014818921261db40f88374802f42b40ac8f2e800302a400b800102960c1438383a3061600bc0088ec1203a012c35380410c6e3cbc0aa8fce80830e9484d402f8002052c38383050152163436e800f80221402000c0a9010e003c01780172162000400c927e805f) (ReplayFast.packedGroup 5 0x22007c6c101b100260088060800b00540c7800f09d200142cc806d2509001600a800f09d2063c03c864d000a002400d821311ba143c0ed821308da4a2403981330771006e00a800f09d2063c03c864d00121cf4010801b03b6143ca6b88dd117e23140cf812911e2012422680cd2a0e18bc31381212ab9008600a818f00f200142bc8030803733bc29e8049002a063c03c9347118244e445f81290c1a003c27480050012035411781c30772143c982932703ca1132007c015031e0014004859b041211e4b8a81e304aa008c39e8101272e16642c0802a800b063c00a800f000a002412f817d08f2078c00d96a3092a095c39e864311e6166405185ff013a161200dc0150202046c0128598801f005400280090b36076c0c78177118a23c4024800f01c6084c01d8181089a1cf43bf80fd11e614f436e859907fa1e3c065400f802a00140c7800902ee230c44b81db0156050ca0e853d0926043403980b0800b005402480090b36063c0bb88bf1182231444f890b11e20014274932104be003c0ed81d301f233bc00d400583a6063c004859b08f2001405180f9013a00840234005802a074c03c80090b32009c28581750f421de400240218056125200dc1db0b6e03e41f781092942554405083190c7600f2004c0150036063c03c802100120124017802d268e30cc29e850f03ae33ba017c015001216640c7806d11e500b600a80cd0b32063c460889b09de124446288f11216074c01387a10986140c3bc8005037205640b78216804f005436e806d01f9002600480270042006c01681d70c4618243e08494805b005400487490e8e1cf4013801b031e01e42cd850f0c2a4f9c46088c5121623c43e0804901fa035436e834f038645bc141802d0502050c087402d809218040f087a10ef227ac371800502fd002600a8027003600840c780790c9a0204b49858b02c2040c28486410f8a07d4024850f019a30cc46088c50012226c47885350a7603240c3834f027a074c30d802c804f00840c7801b0b36009c015c015023608bc08f811d00f21cf42be844f03ae00ac51586090066173c04b89ef063212e2015c0150c2603540244027802a006c08d8021031e01e4013802f0056070422785830c76285a017c24d0f8900ae00d8021023608bc0138015031e01e402487c503a6020412687a519de14f49a38145118a23c409e4027823618f432087a900d230f42c181c103a61824122824d03ba1aa40d64023802a063c03c889f117e4d1ca74853d0c2a143c4f881428043005425d818f02ee22fc44f80210b3201b49894021802a00840c78177118a23c430186070bfe01e400d859b01f2))) (q (q (ReplayFast.packedGroup 4 0x3c00980f52151002e1d58004800f000412f8005088210bc1098445089a001c0ad8155029e06dc0028623088a0634166893c800f0014220844d088a0a04002842f00d2084c3118441089a002c00680110366015c0ff8007033a111405d800508821134217879b0782007c0578017261a03140b486470982357a00bc077000900460028445052601fc0738045018e58241db851d0f4203a418e400d800a188c000844500220034047813880230764041931a801b001489880f1088a00a406f829301ce031c28e8016800f0014078862300d211140088161003205a40b8800d02de05ec00d8acf000e00d200dc0f10c4601a40fc81af0c12132c01a401981e2188c03485870b12190c28d85190992132c082820711c200a2008c005088a056c08a8155023205ec1c680288017001400a84450b1a02ac0e980110b6e0614084800b0b7a00649bb815b029e0c7a008c25f00030014000808b001f0014001844501b203cc00786b507fa1e840b2861b03760b9402180ba80030054002842f00ce01a40828123019a11040008003089a053458b84631fea435c12c92508013000c0024001800a10bc0048123022e020439e8015000a01e4066951b0262231436e800111e201841a7847f090604b2004c005002a01e432c80cd017a0344462842f11e2) (ReplayFast.packedGroup 2 0x11147e581a90502536c00e80e9024e106407380ed02a61c141cd81be800f001400480768007001400a80090002111406680f5000a19d47ea4001800a000c00a8005085e000406680070e7a1f04005819f04be08a400680792a3604c446286dd11e20ff403080f30906435a006c015000a00041148445019a)) (q (ReplayFast.packedGroup 1 0x24226819f00060374003817b0016120c14094db003a1b7409380e701a601ac928400b800a00040038a0d0f8205ec00180dd085e1104226819f0012) (ReplayFast.packedGroup 0 0x9200540028441085e111432c80cd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41848 : (runProg 6 (evenMask 217) (s41848,get4 s41848 0) p41848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 15] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s41848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R Z7384 u16 16),(R u1 Z3 1)⟩,⟨Z604,(R (R Z4582 u96 96) u126 126),Z604,Z604⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5663 u96 96),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u107 Z2230 107),Z6794,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R Z165 u20 20),Z3617,Z7613,(R Z165 u20 20)⟩,⟨(R u84 Z920 84),(R Z4914 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1630,(R Z5819 u120 120),Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R Z6926 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3849,Z7823,Z300⟩,⟨Z1122,(R Z5120 u78 78),Z1122,Z1122⟩,⟨Z1886,Z6222,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z7060 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4176 u78 78) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,(R Z5268 u96 96),Z1292,Z1292⟩,⟨Z2041,(R Z6562 u92 92),Z2041,Z2041⟩,⟨(R Z2968 u60 60),(R Z7251 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z7429,(R u65 Z29 65)⟩,⟨(R u45 Z637 45),(R Z4751 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1515 u94 94),(R Z5710 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),Z6823,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3682,(R Z7648 u92 92),(R u84 Z187 84)⟩,⟨(R u84 Z1016 84),Z4993,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1769,Z5982,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6953,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4010 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1149 23),(R Z5140 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1943,(R Z6286 u16 16),Z1943,Z1943⟩,⟨Z2750,Z7090,Z2750,Z2750⟩⟩,⟨⟨Z480,(R Z4246 u126 126),Z480,Z480⟩,⟨(R u30 Z1314 30),(R Z5433 u96 96),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2060,Z6694,Z2060,Z2060⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z7303 u16 16),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7470,(R u65 Z62 65)⟩,⟨Z752,(R Z4811 u126 126),Z752,Z752⟩,⟨(R u30 Z1532 30),(R Z5753 u96 96),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2325 109),Z6863,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,Z7680,(R u65 Z233 65)⟩,⟨Z1042,(R Z5042 u112 112),Z1042,Z1042⟩,⟨(R u43 Z1793 43),Z6046,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),Z6975,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z372,(R Z4116 u126 126),Z372,Z372⟩,⟨(R u23 Z1165 23),(R (R Z5160 u78 78) u112 112),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1972,Z6390,Z1972,Z1972⟩,⟨(R u23 Z2794 23),Z7152,(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R Z511 u78 78),Z4472,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5481,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6734,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7327 u16 16),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7557,(R u65 Z116 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4872 u120 120),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1575,(R (R Z5775 u96 96) u120 120),Z1575,Z1575⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6895,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z271,Z3811,(R Z7756 u92 92),Z271⟩,⟨(R u30 Z1100 30),(R Z5089 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1859,(R Z6130 u92 92),Z1859,Z1859⟩,⟨Z2640,Z7019,Z2640,Z2640⟩⟩,⟨⟨Z390,(R (R Z4151 u78 78) u96 96),Z390,Z390⟩,⟨Z1217,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1217,Z1217⟩,⟨Z1991,Z6474,Z1991,Z1991⟩,⟨(R Z2861 u64 64),(R Z7182 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4545 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R Z5609 u96 96),Z1397,Z1397⟩,⟨Z2197,(R Z6771 u16 16),Z2197,Z2197⟩,⟨Z3339,(R Z7349 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3405,(R Z7389 u16 16),(R u1 Z12 1)⟩,⟨Z613,(R Z4608 u120 120),Z613,Z613⟩,⟨(R u30 Z1471 30),(R (R Z5667 u96 96) u112 112),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z6803,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩⟩,⟨⟨(R u84 Z175 84),Z3632,Z7620,(R u84 Z175 84)⟩,⟨(R u84 Z924 84),(R (R Z4919 u78 78) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5833 u120 120) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6930 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3868,Z7834,Z309⟩,⟨Z1128,(R (R Z5125 u78 78) u126 126),Z1128,Z1128⟩,⟨Z1890,(R Z6242 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7064 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4184 u78 78) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,(R (R Z5272 u96 96) u112 112),Z1301,Z1301⟩,⟨(R Z2047 u111 111),Z6610,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u124 Z2975 124),Z7279,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7441,(R u65 Z34 65)⟩,⟨(R u109 Z663 109),(R Z4757 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1520 30),(R (R Z5715 u96 96) u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2301 45),(R Z6829 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3708,Z7663,(R u1 Z199 1)⟩,⟨(R u84 Z1022 84),Z5003,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1774,(R Z5991 u92 92),Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6959,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4044 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1153 23),(R (R Z5144 u78 78) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1955,Z6306,Z1955,Z1955⟩,⟨Z2757,Z7102,Z2757,Z2757⟩⟩,⟨⟨Z488,(R Z4331 u96 96),Z488,Z488⟩,⟨(R u30 Z1320 30),Z5446,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2064,Z6717,Z2064,Z2064⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7308 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7477,(R u65 Z66 65)⟩,⟨Z758,(R Z4839 u96 96),Z758,Z758⟩,⟨(R u30 Z1536 30),(R (R Z5757 u96 96) u120 120),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨Z2329,Z6869,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3763,(R Z7694 u92 92),Z247⟩,⟨Z1077,(R Z5058 u78 78),Z1077,Z1077⟩,⟨(R u107 Z1827 107),(R Z6062 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,Z6979,Z2574,Z2574⟩⟩,⟨⟨(R Z378 u16 16),(R Z4131 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1171 23),(R Z5166 u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1979,Z6418,Z1979,Z1979⟩,⟨(R u127 Z2830 127),Z7160,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4476 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5486 u126 126),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6741,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3318,(R Z7332 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z7570,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4892 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1583 23),(R (R (R Z5784 u96 96) u120 120) u126 126),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R Z2456 u64 64),(R Z6901 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z277,Z3818,(R Z7763 u92 92),Z277⟩,⟨(R u30 Z1104 30),(R Z5093 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1866,(R Z6170 u16 16),Z1866,Z1866⟩,⟨(R u124 Z2662 124),Z7027,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z394,(R Z4158 u78 78),Z394,Z394⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5220 u126 126),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z1995,Z6502,Z1995,Z1995⟩,⟨(R Z2866 u64 64),Z7191,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z565,(R Z4554 u96 96),Z565,Z565⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z5613 u96 96) u120 120),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨Z2201,(R Z6775 u16 16),Z2201,Z2201⟩,⟨Z3353,(R (R Z7357 u16 16) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7411,(R u65 Z21 65)⟩,⟨(R Z617 u92 92),(R Z4680 u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1504,(R Z5678 u126 126),Z1504,Z1504⟩,⟨(R u43 Z2246 43),Z6811,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3639,Z7627,(R u84 Z179 84)⟩,⟨Z934,Z4931,Z934,Z934⟩,⟨Z1731,(R (R Z5855 u112 112) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z6936 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3881,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1137,(R Z5130 u78 78),Z1137,Z1137⟩,⟨Z1913,(R Z6266 u16 16),Z1913,Z1913⟩,⟨(R u113 Z2726 113),Z7069,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,(R Z4215 u96 96),Z455,Z455⟩,⟨Z1306,(R Z5283 u126 126),Z1306,Z1306⟩,⟨Z2051,Z6638,Z2051,Z2051⟩,⟨(R u124 Z2987 124),(R Z7294 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7449 u92 92),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),(R Z4761 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1524 30),(R Z5728 u120 120),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2312 45),(R Z6842 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3716,Z7669,(R u1 Z211 1)⟩,⟨(R u84 Z1031 84),(R Z5012 u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1778,Z6007,Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z6964,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z4056,Z356,Z356⟩,⟨(R u23 Z1157 23),(R (R Z5150 u78 78) u96 96),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1962,Z6338,Z1962,Z1962⟩,⟨(R (R Z2781 u120 120) u126 126),Z7112,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z500,(R Z4356 u120 120),Z500,Z500⟩,⟨(R u30 Z1325 30),(R Z5464 u96 96),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2068,Z6723,Z2068,Z2068⟩,⟨(R u109 Z3151 109),(R Z7317 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,Z7489,(R u65 Z70 65)⟩,⟨(R Z773 u111 111),(R Z4859 u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u30 Z1540 30),(R (R Z5763 u96 96) u112 112),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2333 45),Z6874,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z257,Z3773,Z7727,Z257⟩,⟨(R Z1090 u87 87),(R (R Z5063 u78 78) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1837,Z6090,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6993 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z382,(R Z4142 u78 78),Z382,Z382⟩,⟨(R u23 Z1203 23),(R Z5172 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1983,Z6434,Z1983,Z1983⟩,⟨Z2844,Z7167,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z530 43),(R Z4513 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1364,(R (R Z5504 u120 120) u126 126),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6745,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3322,(R Z7337 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3599,Z7574,Z139⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4904 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1595 u63 63),Z5796,(R Z1595 u63 63),(R Z1595 u63 63)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6910,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3829,Z7803,Z289⟩,⟨Z1108,(R (R Z5097 u78 78) u112 112),Z1108,Z1108⟩,⟨Z1875,Z6186,Z1875,Z1875⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7037 u16 16),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z399,(R Z4166 u78 78),Z399,Z399⟩,⟨Z1276,(R Z5245 u126 126),Z1276,Z1276⟩,⟨Z2018,Z6522,Z2018,Z2018⟩,⟨(R u113 Z2924 113),Z7200,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4564 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1414,(R Z5636 u126 126),Z1414,Z1414⟩,⟨Z2205,Z6781,Z2205,Z2205⟩,⟨Z3373,(R Z7371 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,Z7419,(R u65 Z25 65)⟩,⟨(R u45 Z628 45),(R Z4733 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1509,(R (R Z5700 u112 112) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2270 107),Z6815,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u84 Z183 84),Z3661,(R Z7644 u92 92),(R u84 Z183 84)⟩,⟨(R u84 Z971 84),(R Z4981 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1754,Z5962,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6941,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z333,Z3984,Z333,Z333⟩,⟨Z1144,(R (R Z5134 u78 78) u120 120),Z1144,Z1144⟩,⟨(R u109 Z1930 109),(R Z6277 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2742,Z7076,Z2742,Z2742⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1310,(R Z5301 u126 126),Z1310,Z1310⟩,⟨Z2056,Z6662,Z2056,Z2056⟩,⟨(R u43 Z3019 43),(R Z7299 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7462,(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R (R Z4766 u78 78) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1528 30),(R Z5741 u126 126),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2317 109),(R Z6846 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z7675,(R u65 Z226 65)⟩,⟨(R u84 Z1038 84),(R (R Z5017 u96 96) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z6968,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z363,(R Z4082 u96 96),Z363,Z363⟩,⟨(R u23 Z1161 23),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1966,Z6370,Z1966,Z1966⟩,⟨(R Z2785 u126 126),Z7122,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4429 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,(R (R Z5468 u96 96) u112 112),Z1342,Z1342⟩,⟨Z2082,Z6727,Z2082,Z2082⟩,⟨(R u30 Z3178 30),(R (R Z7322 u16 16) u92 92),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R Z7525 u92 92),(R u1 Z89 1)⟩,⟨Z808,(R (R Z4864 u96 96) u120 120),Z808,Z808⟩,⟨(R u30 Z1545 30),(R (R Z5769 u96 96) u112 112),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u45 Z2337 45),Z6886,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z267,Z3795,(R Z7746 u92 92),Z267⟩,⟨Z1095,(R Z5067 u78 78),Z1095,Z1095⟩,⟨Z1850,(R Z6107 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z7010,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,(R Z4147 u78 78),Z386,Z386⟩,⟨(R u23 Z1210 23),(R (R Z5178 u78 78) u112 112),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1987,(R Z6454 u92 92),Z1987,Z1987⟩,⟨Z2852,(R Z7176 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),Z4520,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1369,(R Z5598 u96 96),Z1369,Z1369⟩,⟨Z2177,(R Z6764 u16 16),Z2177,Z2177⟩,⟨Z3326,(R Z7341 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z156,Z3610,(R Z7589 u92 92),Z156⟩,⟨(R Z905 u20 20),(R Z4910 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u127 Z1617 127),(R Z5805 u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2495 49),(R Z6920 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z296,Z3842,Z7812,Z296⟩,⟨(R u30 Z1112 30),(R Z5116 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1881,Z6206,Z1881,Z1881⟩,⟨(R u49 Z2682 49),(R Z7054 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z403,(R (R Z4172 u78 78) u112 112),Z403,Z403⟩,⟨Z1283,(R Z5256 u126 126),Z1283,Z1283⟩,⟨Z2028,(R Z6546 u92 92),Z2028,Z2028⟩,⟨Z2946,Z7234,Z2946,Z2946⟩⟩,⟨⟨Z592,(R (R Z4572 u96 96) u112 112),Z592,Z592⟩,⟨(R Z1434 u20 20),(R (R Z5648 u120 120) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2224 43),Z6787,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3380,(R Z7377 u16 16),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R Z7385 u16 16),(R u1 Z4 1)⟩,⟨Z606,(R (R Z4583 u96 96) u126 126),Z606,Z606⟩,⟨Z1466,(R Z5664 u96 96),Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R Z6796 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z172,Z3618,Z7615,Z172⟩,⟨(R u84 Z921 84),(R Z4915 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u30 Z1636 30),(R Z5826 u126 126),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2506 113),(R Z6927 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3854,Z7824,(R u23 Z303 23)⟩,⟨Z1124,(R Z5121 u78 78),Z1124,Z1124⟩,⟨Z1887,Z6226,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z7061 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z429,(R (R Z4181 u78 78) u126 126),Z429,Z429⟩,⟨Z1293,(R Z5269 u96 96),Z1293,Z1293⟩,⟨(R Z2043 u111 111),Z6602,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2970 u60 60),(R Z7255 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z7430,(R u65 Z30 65)⟩,⟨(R u109 Z657 109),(R Z4753 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1516 u94 94),(R Z5711 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6824,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z189,Z3684,(R Z7649 u92 92),Z189⟩,⟨(R u84 Z1018 84),Z4994,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1770,Z5986,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6954,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z348,(R Z4012 u96 96),Z348,Z348⟩,⟨(R u23 Z1150 23),(R Z5141 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1949,Z6294,Z1949,Z1949⟩,⟨Z2754,Z7091,Z2754,Z2754⟩⟩,⟨⟨Z483,(R Z4248 u126 126),Z483,Z483⟩,⟨Z1317,Z5435,Z1317,Z1317⟩,⟨Z2061,Z6713,Z2061,Z2061⟩,⟨Z3105,(R Z7304 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7471,(R u65 Z63 65)⟩,⟨Z753,Z4826,Z753,Z753⟩,⟨(R u30 Z1533 30),(R Z5754 u96 96),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2326 109),Z6864,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,Z7682,(R u65 Z237 65)⟩,⟨(R u23 Z1044 23),(R Z5045 u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u107 Z1815 107),Z6050,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6976,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4124 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1166 23),(R (R Z5161 u78 78) u120 120),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1973,Z6402,Z1973,Z1973⟩,⟨(R u23 Z2797 23),Z7153,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z512,(R Z4473 u96 96),Z512,Z512⟩,⟨(R (R Z1356 u92 92) u94 94),Z5482,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6735,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u127 Z3252 127),(R Z7328 u16 16),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,Z7558,(R u65 Z117 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4878 u112 112),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u23 Z1577 23),(R (R Z5777 u96 96) u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6896,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z272,Z3813,(R Z7757 u92 92),Z272⟩,⟨Z1101,(R Z5090 u78 78),Z1101,Z1101⟩,⟨Z1862,Z6145,Z1862,Z1862⟩,⟨(R (R Z2650 u20 20) u60 60),Z7022,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z391,(R (R Z4152 u78 78) u96 96),Z391,Z391⟩,⟨Z1221,(R (R (R Z5188 u78 78) u120 120) u126 126),Z1221,Z1221⟩,⟨Z1992,Z6478,Z1992,Z1992⟩,⟨(R Z2862 u64 64),(R Z7183 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4546 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,(R Z5610 u96 96),Z1398,Z1398⟩,⟨Z2198,(R Z6772 u16 16),Z2198,Z2198⟩,⟨Z3341,(R Z7351 u16 16),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3410,(R Z7392 u16 16),(R u1 Z18 1)⟩,⟨(R Z614 u92 92),(R Z4636 u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u30 Z1474 30),(R (R Z5668 u96 96) u120 120),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨Z2242,Z6806,Z2242,Z2242⟩⟩,⟨⟨Z176,Z3633,Z7621,Z176⟩,⟨Z926,Z4924,Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5839 u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6932,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3874,Z7837,(R u23 Z310 23)⟩,⟨Z1131,(R Z5127 u78 78),Z1131,Z1131⟩,⟨(R u45 Z1892 45),(R Z6246 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z7065 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4212,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1302,(R (R Z5273 u96 96) u120 120),Z1302,Z1302⟩,⟨(R Z2048 u111 111),Z6614,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u124 Z2976 124),Z7285,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7442,Z35⟩,⟨(R u109 Z664 109),(R (R Z4758 u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1521 30),Z5717,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2309 45),Z6833,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,Z7664,(R u1 Z200 1)⟩,⟨(R u84 Z1025 84),Z5004,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1775,Z6002,Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6960,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4050 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1154 23),(R (R Z5146 u78 78) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1956,(R Z6310 u92 92),Z1956,Z1956⟩,⟨Z2759,Z7103,Z2759,Z2759⟩⟩,⟨⟨Z489,(R Z4332 u96 96),Z489,Z489⟩,⟨Z1321,(R Z5452 u126 126),Z1321,Z1321⟩,⟨Z2065,Z6718,Z2065,Z2065⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7309 u16 16),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,Z7479,(R u65 Z67 65)⟩,⟨Z764,(R Z4847 u126 126),Z764,Z764⟩,⟨(R u30 Z1537 30),(R (R Z5759 u96 96) u126 126),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2330 45),Z6870,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z249,Z3764,(R Z7695 u92 92),Z249⟩,⟨Z1078,(R Z5060 u78 78),Z1078,Z1078⟩,⟨(R u107 Z1828 107),Z6074,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z6980,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4132 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1172 23),(R (R Z5167 u78 78) u112 112),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1980,Z6422,Z1980,Z1980⟩,⟨(R (R Z2836 u87 87) u120 120),Z7161,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4480,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,(R Z5497 u126 126),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6742,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3319,(R (R Z7333 u16 16) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3586,Z7571,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4894 u112 112) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1584,Z5789,Z1584,Z1584⟩,⟨(R Z2457 u16 16),Z6902,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z283,Z3823,(R Z7764 u92 92),Z283⟩,⟨Z1105,(R Z5094 u78 78),Z1105,Z1105⟩,⟨Z1869,Z6174,Z1869,Z1869⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7028,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z395,(R Z4160 u78 78),Z395,Z395⟩,⟨Z1254,(R Z5237 u96 96),Z1254,Z1254⟩,⟨Z1996,Z6506,Z1996,Z1996⟩,⟨Z2893,(R Z7192 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z573,(R Z4556 u96 96),Z573,Z573⟩,⟨(R (R Z1410 u92 92) u123 123),(R (R Z5615 u96 96) u126 126),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨Z2202,(R Z6776 u16 16),Z2202,Z2202⟩,⟨Z3357,(R (R Z7358 u16 16) u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7413 u92 92),(R u65 Z22 65)⟩,⟨Z618,(R (R Z4702 u112 112) u126 126),Z618,Z618⟩,⟨Z1505,(R Z5685 u126 126),Z1505,Z1505⟩,⟨(R u43 Z2247 43),Z6812,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z180,Z3641,Z7637,Z180⟩,⟨Z936,(R Z4935 u126 126),Z936,Z936⟩,⟨Z1742,(R (R Z5858 u120 120) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6938,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3976,Z328,Z328⟩,⟨Z1140,(R Z5131 u78 78),Z1140,Z1140⟩,⟨(R u109 Z1918 109),(R Z6269 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,Z7070,Z2731,Z2731⟩⟩,⟨⟨Z459,(R Z4216 u96 96),Z459,Z459⟩,⟨Z1307,(R Z5290 u126 126),Z1307,Z1307⟩,⟨Z2052,Z6642,Z2052,Z2052⟩,⟨(R u124 Z2988 124),(R Z7295 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7450 u92 92),(R u1 Z39 1)⟩,⟨Z724,(R Z4762 u78 78),Z724,Z724⟩,⟨(R u30 Z1525 30),(R Z5730 u126 126),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2314 109),(R Z6843 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7670,(R u1 Z213 1)⟩,⟨(R u84 Z1034 84),(R Z5013 u96 96),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1779,Z6010,Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z6965,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z4072,Z357,Z357⟩,⟨(R u23 Z1158 23),(R (R Z5151 u78 78) u96 96),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,⟨(R (R Z2782 u120 120) u126 126),Z7113,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z501,(R Z4362 u126 126),Z501,Z501⟩,⟨(R u30 Z1326 30),(R Z5465 u96 96),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2069,Z6724,Z2069,Z2069⟩,⟨(R u30 Z3165 30),(R Z7318 u16 16),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z7508,(R u65 Z71 65)⟩,⟨(R Z774 u111 111),(R Z4861 u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u30 Z1541 30),(R (R Z5764 u96 96) u120 120),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2334 45),Z6875,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z258,Z3774,(R Z7742 u92 92),Z258⟩,⟨(R Z1091 u87 87),(R Z5064 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1841,Z6094,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z6995 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z383,(R Z4144 u78 78),Z383,Z383⟩,⟨(R u23 Z1204 23),(R (R Z5173 u78 78) u112 112),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1984,Z6438,Z1984,Z1984⟩,⟨Z2846,(R Z7173 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),(R Z4514 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1365,(R Z5588 u96 96),Z1365,Z1365⟩,⟨Z2155,(R Z6748 u16 16),Z2155,Z2155⟩,⟨Z3323,(R Z7338 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3601,Z7575,Z141⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1610,(R Z5797 u112 112),Z1610,Z1610⟩,⟨(R u49 Z2490 49),(R Z6917 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3830,Z7806,Z292⟩,⟨(R u30 Z1109 30),(R (R Z5098 u78 78) u120 120),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1876,Z6190,Z1876,Z1876⟩,⟨(R u84 Z2670 84),Z7047,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z400,(R Z4167 u78 78),Z400,Z400⟩,⟨Z1278,Z5247,Z1278,Z1278⟩,⟨Z2020,Z6526,Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7215,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4566 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1416,(R Z5638 u112 112),Z1416,Z1416⟩,⟨(R u43 Z2212 43),(R Z6783 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3375,(R Z7372 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,Z7420,(R u65 Z26 65)⟩,⟨(R u45 Z631 45),(R Z4741 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1510,(R (R Z5703 u120 120) u126 126),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6819 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u84 Z184 84),Z3672,(R Z7645 u92 92),(R u84 Z184 84)⟩,⟨(R u84 Z972 84),Z4985,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1755,(R Z5966 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6942,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z335,Z4000,Z335,Z335⟩,⟨(R Z1145 u94 94),(R (R Z5136 u78 78) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1931 109),(R Z6278 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2745,Z7079,Z2745,Z2745⟩⟩,⟨⟨Z472,(R Z4234 u112 112),Z472,Z472⟩,⟨Z1311,(R (R Z5303 u112 112) u120 120),Z1311,Z1311⟩,⟨Z2057,Z6674,Z2057,Z2057⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7300 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,Z7464,(R u1 Z43 1)⟩,⟨(R Z749 u16 16),(R Z4774 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1529 30),(R (R Z5743 u112 112) u120 120),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2322 109),Z6856,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,Z7676,(R u65 Z227 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5019 u96 96) u126 126),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1784,Z6034,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z6969,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z365,(R Z4084 u96 96),Z365,Z365⟩,⟨(R u23 Z1162 23),(R Z5157 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1967,Z6374,Z1967,Z1967⟩,⟨(R (R Z2786 u120 120) u126 126),Z7126,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4430 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,(R (R Z5469 u96 96) u120 120),Z1343,Z1343⟩,⟨Z2088,Z6728,Z2088,Z2088⟩,⟨(R Z3179 u64 64),(R Z7324 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,Z7540,(R u1 Z91 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4866 u96 96) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1572,(R (R Z5770 u96 96) u120 120),Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z6887,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z268,Z3797,(R Z7748 u92 92),Z268⟩,⟨(R u30 Z1097 30),(R (R Z5068 u78 78) u112 112),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1853,Z6110,Z1853,Z1853⟩,⟨(R Z2626 u123 123),Z7012,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z387,(R Z4148 u78 78),Z387,Z387⟩,⟨(R u23 Z1211 23),(R (R Z5179 u78 78) u120 120),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z1988,Z6462,Z1988,Z1988⟩,⟨Z2853,(R Z7177 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z548 107),Z4524,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1381,(R Z5603 u112 112),Z1381,Z1381⟩,⟨Z2178,(R Z6766 u16 16),Z2178,Z2178⟩,⟨Z3327,(R (R Z7343 u16 16) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3613,(R Z7591 u92 92),Z159⟩,⟨(R Z906 u20 20),(R (R Z4911 u78 78) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5807 u112 112) u120 120),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2496 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3843,Z7819,(R Z297 u78 78)⟩,⟨(R u30 Z1113 30),(R (R Z5117 u78 78) u96 96),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1882,Z6210,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z7055 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z404,(R (R Z4173 u78 78) u120 120),Z404,Z404⟩,⟨Z1284,(R Z5258 u96 96),Z1284,Z1284⟩,⟨Z2029,(R Z6550 u92 92),Z2029,Z2029⟩,⟨Z2952,Z7236,Z2952,Z2952⟩⟩,⟨⟨Z593,(R (R Z4574 u96 96) u120 120),Z593,Z593⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5653 u96 96),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u43 Z2225 43),Z6789,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3392,(R Z7378 u16 16),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R Z7386 u16 16),(R u1 Z8 1)⟩,⟨Z609,(R (R Z4584 u96 96) u126 126),Z609,Z609⟩,⟨(R u30 Z1467 30),(R Z5665 u96 96),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2234 107),Z6798,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u84 Z173 84),Z3619,Z7618,(R u84 Z173 84)⟩,⟨(R u84 Z922 84),(R (R Z4916 u78 78) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5828 u112 112) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6928 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3861,Z7827,(R u23 Z306 23)⟩,⟨Z1125,(R (R Z5122 u78 78) u112 112),Z1125,Z1125⟩,⟨Z1888,(R Z6234 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z7062 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4182 u78 78) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,(R Z5270 u96 96),Z1296,Z1296⟩,⟨(R Z2044 u111 111),Z6605,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2971,Z7266,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,Z7431,(R u65 Z31 65)⟩,⟨(R u109 Z659 109),(R Z4755 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1517 u94 94),(R (R Z5712 u96 96) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),Z6825,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z194,Z3686,Z7661,Z194⟩,⟨(R u84 Z1019 84),(R Z5000 u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1772,(R Z5989 u92 92),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6955,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z349 u87 87),Z4020,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1151 23),(R Z5142 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1950,Z6298,Z1950,Z1950⟩,⟨Z2755,Z7095,Z2755,Z2755⟩⟩,⟨⟨Z484,(R Z4329 u96 96),Z484,Z484⟩,⟨(R u30 Z1318 30),(R Z5441 u126 126),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2062,(R Z6715 u16 16),Z2062,Z2062⟩,⟨(R u45 Z3115 45),(R Z7305 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,Z7475,(R u65 Z64 65)⟩,⟨Z755,(R Z4828 u96 96),Z755,Z755⟩,⟨(R u30 Z1534 30),(R Z5755 u96 96),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2327 109),Z6865,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,Z7683,(R u65 Z239 65)⟩,⟨Z1067,(R (R Z5049 u112 112) u126 126),Z1067,Z1067⟩,⟨(R u107 Z1818 107),Z6054,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6977,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z376,(R Z4129 u78 78),Z376,Z376⟩,⟨(R u23 Z1167 23),(R (R Z5163 u78 78) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨(R Z2808 u63 63),Z7158,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4474 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1357 u92 92),(R Z5483 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6736,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z7329 u16 16),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,Z7561,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4879 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,(R (R (R Z5779 u96 96) u112 112) u120 120),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6897,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z273,Z3816,(R Z7759 u92 92),Z273⟩,⟨Z1102,(R Z5091 u78 78),Z1102,Z1102⟩,⟨Z1863,Z6154,Z1863,Z1863⟩,⟨(R Z2651 u20 20),Z7023,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z392,(R Z4154 u78 78),Z392,Z392⟩,⟨(R Z1227 u20 20),(R Z5212 u96 96),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1993,Z6482,Z1993,Z1993⟩,⟨(R Z2864 u64 64),(R Z7184 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4547 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,(R Z5611 u96 96),Z1400,Z1400⟩,⟨Z2199,(R Z6773 u16 16),Z2199,Z2199⟩,⟨Z3351,(R (R Z7354 u16 16) u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R Z7393 u16 16),(R u65 Z19 65)⟩,⟨(R Z615 u92 92),(R Z4644 u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 Z1475 30),(R (R Z5670 u96 96) u126 126),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2243 43),(R Z6808 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u84 Z177 84),Z3635,Z7623,(R u84 Z177 84)⟩,⟨Z927,Z4926,Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5841 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6933,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3875,Z7840,(R u23 Z314 23)⟩,⟨Z1133,(R (R Z5128 u78 78) u96 96),Z1133,Z1133⟩,⟨(R u45 Z1904 45),(R (R Z6254 u16 16) u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R Z7066 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4213 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R (R Z5275 u96 96) u126 126),Z1304,Z1304⟩,⟨Z2049,Z6618,Z2049,Z2049⟩,⟨Z2982,Z7288,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7445 u92 92),(R u1 Z36 1)⟩,⟨(R Z665 u78 78),(R Z4759 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1522 30),(R Z5723 u126 126),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2310 45),(R Z6840 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3712,Z7667,(R u1 Z201 1)⟩,⟨(R u84 Z1027 84),Z5006,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1776,Z6005,Z1776,Z1776⟩,⟨(R u49 Z2529 49),(R Z6961 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z353,(R Z4052 u78 78),Z353,Z353⟩,⟨(R u23 Z1155 23),(R (R Z5148 u78 78) u96 96),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1959,Z6318,Z1959,Z1959⟩,⟨Z2770,Z7104,Z2770,Z2770⟩⟩,⟨⟨Z495,Z4338,Z495,Z495⟩,⟨Z1322,(R Z5454 u96 96),Z1322,Z1322⟩,⟨Z2066,Z6719,Z2066,Z2066⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7314 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7483,(R u65 Z68 65)⟩,⟨Z767,(R Z4849 u96 96),Z767,Z767⟩,⟨(R u30 Z1538 30),(R Z5761 u96 96),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2331 45),Z6871,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z255,Z3765,Z7714,Z255⟩,⟨Z1088,(R Z5061 u78 78),Z1088,Z1088⟩,⟨(R u107 Z1830 107),Z6078,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z6987,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z380,(R Z4138 u78 78),Z380,Z380⟩,⟨(R u23 Z1173 23),(R (R Z5168 u78 78) u120 120),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1981,Z6426,Z1981,Z1981⟩,⟨Z2841,Z7163,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z525 43),Z4484,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1361,(R (R Z5499 u112 112) u120 120),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6743,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3320,(R Z7335 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3587,Z7572,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4896 u112 112) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1586 23),(R Z5791 u112 112),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6904,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3826,Z7797,Z285⟩,⟨(R u30 Z1106 30),(R Z5095 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1870,Z6178,Z1870,Z1870⟩,⟨(R u84 Z2664 84),Z7031,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z396,(R Z4164 u78 78),Z396,Z396⟩,⟨Z1266,(R Z5242 u112 112),Z1266,Z1266⟩,⟨Z2006,Z6514,Z2006,Z2006⟩,⟨(R u49 Z2902 49),Z7195,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,(R Z4558 u96 96),Z579,Z579⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z5623 u126 126),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨Z2203,(R Z6777 u16 16),Z2203,Z2203⟩,⟨Z3359,(R (R Z7359 u16 16) u92 92),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7417,(R u65 Z23 65)⟩,⟨(R u45 Z622 45),(R (R Z4704 u112 112) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1506,(R Z5691 u126 126),Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z6813,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u84 Z181 84),Z3653,Z7638,(R u84 Z181 84)⟩,⟨(R Z960 u20 20),(R Z4956 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1745,(R (R (R Z5864 u112 112) u120 120) u126 126),Z1745,Z1745⟩,⟨(R u113 Z2516 113),Z6939,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z330,(R Z3978 u78 78),Z330,Z330⟩,⟨(R Z1142 u94 94),(R Z5132 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1924 109),(R Z6270 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z7074,Z2734,Z2734⟩⟩,⟨⟨Z463,Z4220,Z463,Z463⟩,⟨(R u30 Z1308 30),(R Z5296 u126 126),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2054,Z6646,Z2054,Z2054⟩,⟨(R Z2997 u126 126),(R Z7296 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7451 u92 92),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),(R (R Z4763 u78 78) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1526 30),(R Z5736 u126 126),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2315 109),(R Z6844 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7673,(R u65 Z221 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5015 u96 96),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1780,Z6014,Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z6966,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z4076,Z359,Z359⟩,⟨(R u23 Z1159 23),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1964,Z6354,Z1964,Z1964⟩,⟨(R Z2783 u120 120),Z7114,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z505,(R Z4364 u126 126),Z505,Z505⟩,⟨Z1327,(R Z5466 u96 96),Z1327,Z1327⟩,⟨Z2076,Z6725,Z2076,Z2076⟩,⟨(R u30 Z3167 30),(R Z7320 u16 16),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨Z87,Z3553,Z7509,Z87⟩,⟨(R Z775 u111 111),(R Z4862 u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u30 Z1542 30),(R (R Z5766 u96 96) u126 126),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u45 Z2335 45),Z6878,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z261,Z3793,(R Z7743 u92 92),Z261⟩,⟨Z1093,(R Z5065 u78 78),Z1093,Z1093⟩,⟨Z1847,(R Z6105 u16 16),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z6997 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z384,(R Z4145 u78 78),Z384,Z384⟩,⟨(R u23 Z1205 23),(R (R Z5174 u78 78) u120 120),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1985,Z6442,Z1985,Z1985⟩,⟨Z2847,(R Z7174 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z542 107),(R Z4515 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1367,Z5592,Z1367,Z1367⟩,⟨Z2175,(R Z6754 u92 92),Z2175,Z2175⟩,⟨Z3324,(R Z7339 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z148,Z3602,Z7576,Z148⟩,⟨Z883,(R Z4908 u78 78),Z883,Z883⟩,⟨(R u127 Z1611 127),(R Z5798 u120 120),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2491 49),(R Z6918 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3831,Z7808,(R Z294 u78 78)⟩,⟨(R u30 Z1110 30),(R (R Z5100 u78 78) u126 126),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1877,(R Z6194 u92 92),Z1877,Z1877⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7051,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z401,(R Z4168 u78 78),Z401,Z401⟩,⟨Z1279,(R Z5248 u96 96),Z1279,Z1279⟩,⟨Z2021,(R Z6538 u92 92),Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z7232,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4568 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,(R Z5641 u126 126),Z1419,Z1419⟩,⟨(R u43 Z2214 43),Z6785,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3376,(R Z7373 u16 16),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,Z7427,(R u65 Z27 65)⟩,⟨(R u45 Z633 45),(R Z4747 u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1513 u94 94),(R Z5708 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2272 107),Z6821,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z185,Z3675,(R Z7646 u92 92),Z185⟩,⟨Z982,(R Z4989 u126 126),Z982,Z982⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6943,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z4004,Z341,Z341⟩,⟨(R Z1146 u94 94),(R (R Z5138 u78 78) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1936 109),(R Z6282 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2748,Z7083,Z2748,Z2748⟩⟩,⟨⟨Z475,(R Z4236 u112 112),Z475,Z475⟩,⟨(R u30 Z1312 30),(R (R Z5305 u112 112) u126 126),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2058,Z6678,Z2058,Z2058⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7301 u16 16),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7466,(R u1 Z44 1)⟩,⟨Z750,(R Z4782 u126 126),Z750,Z750⟩,⟨(R u30 Z1530 30),(R (R Z5745 u112 112) u126 126),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2323 109),Z6857,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3756,Z7678,(R u65 Z231 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z5021,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u43 Z1789 43),(R Z6038 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6971,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z4100,Z366,Z366⟩,⟨(R u23 Z1163 23),(R Z5158 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨Z2787,(R Z7129 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z509,(R Z4431 u96 96),Z509,Z509⟩,⟨Z1353,(R (R Z5471 u96 96) u126 126),Z1353,Z1353⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6732 u16 16),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3239 127) 128),(R Z7325 u16 16),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,Z7553,(R u1 Z100 1)⟩,⟨(R (R Z825 u78 78) u112 112),Z4868,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1573,(R (R Z5772 u96 96) u126 126),Z1573,Z1573⟩,⟨(R u45 Z2339 45),Z6888,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z269,Z3800,(R Z7754 u92 92),Z269⟩,⟨Z1098,(R (R Z5069 u78 78) u120 120),Z1098,Z1098⟩,⟨Z1856,Z6118,Z1856,Z1856⟩,⟨Z2628,Z7016,Z2628,Z2628⟩⟩,⟨⟨Z388,(R (R Z4149 u78 78) u96 96),Z388,Z388⟩,⟨Z1215,(R (R Z5181 u78 78) u126 126),Z1215,Z1215⟩,⟨Z1989,Z6466,Z1989,Z1989⟩,⟨Z2856,(R (R Z7178 u16 16) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z551 107),Z4532,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1382,(R Z5606 u126 126),Z1382,Z1382⟩,⟨Z2180,(R Z6767 u16 16),Z2180,Z2180⟩,⟨Z3328,(R Z7345 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3614,Z7608,(R Z162 u20 20)⟩,⟨(R Z907 u20 20),(R Z4912 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u30 Z1626 30),(R (R Z5809 u112 112) u126 126),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2499 49),(R Z6924 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3845,Z7820,(R Z298 u78 78)⟩,⟨Z1114,(R Z5118 u78 78),Z1114,Z1114⟩,⟨Z1884,Z6214,Z1884,Z1884⟩,⟨(R u49 Z2693 49),(R Z7056 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z405,(R (R Z4174 u78 78) u120 120),Z405,Z405⟩,⟨Z1286,(R Z5263 u112 112),Z1286,Z1286⟩,⟨Z2032,(R Z6554 u92 92),Z2032,Z2032⟩,⟨Z2963,(R Z7238 u92 92),Z2963,Z2963⟩⟩,⟨⟨Z596,(R (R Z4576 u96 96) u120 120),Z596,Z596⟩,⟨(R Z1436 u60 60),(R Z5658 u112 112),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2226 107),Z6790,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3393,(R Z7379 u16 16),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3403,(R Z7388 u16 16),(R u1 Z9 1)⟩,⟨(R Z612 u92 92),Z4600,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u30 Z1468 30),(R Z5666 u96 96),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2239 107),Z6800,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z174,Z3620,Z7619,Z174⟩,⟨(R u84 Z923 84),(R (R Z4917 u78 78) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5830 u112 112) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6929 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3866,Z7833,(R u23 Z308 23)⟩,⟨Z1127,(R (R Z5123 u78 78) u120 120),Z1127,Z1127⟩,⟨Z1889,(R Z6238 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7063 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4183 u78 78) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,(R Z5271 u96 96),Z1299,Z1299⟩,⟨(R Z2046 u111 111),Z6606,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2972 u60 60),Z7278,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R Z7434 u92 92),(R u65 Z32 65)⟩,⟨(R u109 Z660 109),(R Z4756 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,(R (R Z5713 u96 96) u120 120),Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z6826,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,Z7662,(R u1 Z195 1)⟩,⟨(R u84 Z1021 84),(R Z5002 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1773,(R Z5990 u92 92),Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z6956,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4036 u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1152 23),(R (R Z5143 u78 78) u112 112),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1953,Z6302,Z1953,Z1953⟩,⟨Z2756,Z7101,Z2756,Z2756⟩⟩,⟨⟨Z485,(R Z4330 u96 96),Z485,Z485⟩,⟨(R u30 Z1319 30),(R Z5444 u96 96),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2063,Z6716,Z2063,Z2063⟩,⟨(R u45 Z3124 45),(R Z7307 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z7476,(R u65 Z65 65)⟩,⟨Z756,(R Z4836 u126 126),Z756,Z756⟩,⟨(R u30 Z1535 30),(R (R Z5756 u96 96) u112 112),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6866,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z244,Z3762,(R Z7689 u92 92),Z244⟩,⟨Z1076,(R (R Z5052 u120 120) u126 126),Z1076,Z1076⟩,⟨(R u107 Z1819 107),Z6058,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6978,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4130 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1168 23),(R Z5165 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1976,(R Z6410 u92 92),Z1976,Z1976⟩,⟨(R u127 Z2827 127),Z7159,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4475 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1358 u94 94),(R Z5484 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6738 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3317,(R Z7330 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3583,Z7567,(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4881 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1580 23),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6898,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z276,Z3817,(R Z7760 u92 92),Z276⟩,⟨(R u30 Z1103 30),(R (R Z5092 u78 78) u96 96),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1864,Z6158,Z1864,Z1864⟩,⟨(R (R Z2652 u20 20) u60 60),Z7024,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z393,(R Z4156 u78 78),Z393,Z393⟩,⟨(R u84 Z1239 84),Z5214,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1994,Z6486,Z1994,Z1994⟩,⟨(R Z2865 u64 64),(R Z7186 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z559,(R Z4548 u126 126),Z559,Z559⟩,⟨(R (R Z1408 u92 92) u123 123),(R (R Z5612 u96 96) u112 112),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨Z2200,(R Z6774 u16 16),Z2200,Z2200⟩,⟨Z3352,(R (R Z7356 u16 16) u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7405,(R u65 Z20 65)⟩,⟨(R Z616 u92 92),(R Z4668 u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1503,Z5672,Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6810,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z178,Z3637,Z7624,Z178⟩,⟨Z928,(R Z4927 u96 96),Z928,Z928⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5843 u112 112) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6934,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3878,Z7843,(R u23 Z317 23)⟩,⟨Z1134,(R Z5129 u78 78),Z1134,Z1134⟩,⟨(R u45 Z1905 45),(R Z6262 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2725 113),Z7068,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4214 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1305,Z5277,Z1305,Z1305⟩,⟨Z2050,Z6630,Z2050,Z2050⟩,⟨(R u124 Z2986 124),(R Z7293 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7447 u92 92),(R u1 Z37 1)⟩,⟨(R u30 Z688 30),(R Z4760 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1523 30),Z5725,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2311 45),(R Z6841 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3715,Z7668,(R u1 Z206 1)⟩,⟨(R u84 Z1028 84),(R Z5010 u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1777,Z6006,Z1777,Z1777⟩,⟨(R u49 Z2530 49),Z6963,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z354,Z4054,Z354,Z354⟩,⟨(R u23 Z1156 23),(R (R Z5149 u78 78) u96 96),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1960,Z6334,Z1960,Z1960⟩,⟨Z2779,Z7111,Z2779,Z2779⟩⟩,⟨⟨Z499,Z4340,Z499,Z499⟩,⟨(R u30 Z1324 30),(R Z5462 u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2067,(R Z6721 u92 92),Z2067,Z2067⟩,⟨(R u109 Z3150 109),(R Z7316 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,Z7484,(R u65 Z69 65)⟩,⟨(R Z772 u111 111),(R Z4857 u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u30 Z1539 30),(R Z5762 u96 96),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u45 Z2332 45),Z6872,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z256,Z3771,Z7715,Z256⟩,⟨(R Z1089 u87 87),(R Z5062 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6989,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z381,(R Z4140 u78 78),Z381,Z381⟩,⟨Z1201,(R (R Z5170 u78 78) u126 126),Z1201,Z1201⟩,⟨Z1982,Z6430,Z1982,Z1982⟩,⟨Z2843,Z7164,Z2843,Z2843⟩⟩,⟨⟨(R u43 Z528 43),Z4492,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1362,(R (R Z5501 u112 112) u126 126),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6744,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3321,(R Z7336 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,Z7573,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4899 u120 120) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1589 23),(R Z5792 u120 120),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6905,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3827,Z7798,Z286⟩,⟨Z1107,(R Z5096 u78 78),Z1107,Z1107⟩,⟨Z1874,Z6182,Z1874,Z1874⟩,⟨(R u124 Z2668 124),Z7034,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z397,(R Z4165 u78 78),Z397,Z397⟩,⟨Z1275,(R Z5243 u120 120),Z1275,Z1275⟩,⟨Z2017,Z6518,Z2017,Z2017⟩,⟨(R u49 Z2911 49),Z7196,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4560 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1412 u123 123),(R Z5628 u120 120),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2204,Z6779,Z2204,Z2204⟩,⟨Z3372,(R (R Z7360 u16 16) u92 92),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z7418,(R u65 Z24 65)⟩,⟨(R u45 Z625 45),(R (R Z4716 u120 120) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1507,(R Z5696 u126 126),Z1507,Z1507⟩,⟨(R u43 Z2251 43),Z6814,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z182,Z3654,Z7640,Z182⟩,⟨(R u84 Z970 84),(R Z4964 u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1746,Z5954,Z1746,Z1746⟩,⟨(R u113 Z2517 113),Z6940,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,(R Z3980 u78 78),Z331,Z331⟩,⟨(R Z1143 u94 94),(R (R Z5133 u78 78) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1925 109),(R Z6274 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2736,Z7075,Z2736,Z2736⟩⟩,⟨⟨Z466,Z4224,Z466,Z466⟩,⟨Z1309,(R Z5299 u120 120),Z1309,Z1309⟩,⟨Z2055,Z6658,Z2055,Z2055⟩,⟨(R u43 Z3015 43),(R (R Z7297 u16 16) u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7461,(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R (R Z4764 u78 78) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1527 30),(R Z5738 u112 112),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2316 109),(R Z6845 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,Z7674,(R u65 Z225 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z5016 u96 96) u112 112),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1781,Z6018,Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6967,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z4080,Z360,Z360⟩,⟨(R u23 Z1160 23),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1965,(R Z6362 u92 92),Z1965,Z1965⟩,⟨(R (R Z2784 u120 120) u126 126),Z7115,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4422,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1341,(R Z5467 u96 96),Z1341,Z1341⟩,⟨Z2079,Z6726,Z2079,Z2079⟩,⟨(R u30 Z3176 30),(R Z7321 u16 16),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨Z88,Z3555,(R Z7523 u92 92),Z88⟩,⟨(R Z776 u111 111),(R (R Z4863 u96 96) u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u30 Z1544 30),(R Z5768 u96 96),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u45 Z2336 45),(R Z6885 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3794,(R Z7744 u92 92),Z262⟩,⟨(R Z1094 u87 87),(R Z5066 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1849,(R Z6106 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z7009,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z385,(R Z4146 u78 78),Z385,Z385⟩,⟨(R u23 Z1209 23),(R (R Z5176 u78 78) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1986,Z6450,Z1986,Z1986⟩,⟨Z2850,(R Z7175 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z545 107),(R Z4516 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1368,(R Z5596 u126 126),Z1368,Z1368⟩,⟨Z2176,Z6758,Z2176,Z2176⟩,⟨Z3325,(R Z7340 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z150,Z3603,Z7583,Z150⟩,⟨(R Z904 u20 20),(R Z4909 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u127 Z1614 127),(R Z5803 u120 120),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2492 49),(R Z6919 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3832,Z7809,(R Z295 u78 78)⟩,⟨Z1111,(R Z5115 u78 78),Z1111,Z1111⟩,⟨Z1879,Z6202,Z1879,Z1879⟩,⟨Z2681,(R Z7053 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z402,(R (R Z4170 u78 78) u112 112),Z402,Z402⟩,⟨Z1281,(R Z5253 u112 112),Z1281,Z1281⟩,⟨Z2026,(R Z6542 u92 92),Z2026,Z2026⟩,⟨(R Z2942 u123 123),Z7233,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4570 u96 96) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1425,(R (R Z5645 u112 112) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2223 43),Z6786,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3378,(R Z7374 u16 16),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7428,(R u65 Z28 65)⟩,⟨(R u45 Z634 45),(R Z4749 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R Z5709 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6822,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u84 Z186 84),Z3680,(R Z7647 u92 92),(R u84 Z186 84)⟩,⟨(R Z988 u87 87),(R Z4992 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,Z5978,Z1768,Z1768⟩,⟨Z2522,Z6951,Z2522,Z2522⟩⟩,⟨⟨Z344,Z4008,Z344,Z344⟩,⟨(R Z1147 u94 94),(R Z5139 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1939,(R Z6285 u16 16),Z1939,Z1939⟩,⟨Z2749,Z7089,Z2749,Z2749⟩⟩,⟨⟨Z478,(R Z4240 u120 120),Z478,Z478⟩,⟨(R u30 Z1313 30),(R (R Z5308 u120 120) u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2059,Z6690,Z2059,Z2059⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7302 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7468,(R u1 Z45 1)⟩,⟨Z751,(R Z4803 u96 96),Z751,Z751⟩,⟨(R u30 Z1531 30),(R (R Z5748 u120 120) u126 126),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2324 109),Z6858,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z7679,(R u65 Z232 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z5027 u126 126),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u43 Z1792 43),Z6042,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),Z6974,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z369,(R Z4108 u120 120),Z369,Z369⟩,⟨(R u23 Z1164 23),(R Z5159 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1970,Z6386,Z1970,Z1970⟩,⟨(R u23 Z2791 23),(R Z7131 u92 92),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4432 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5479 u126 126),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2098 u120 120),Z6733,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u128 (R u127 Z3241 127) 128),(R Z7326 u16 16),(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,Z7555,(R u65 Z115 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4871 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u23 Z1574 23),(R (R Z5774 u96 96) u112 112),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2360 109),Z6889,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z270,Z3810,(R Z7755 u92 92),Z270⟩,⟨Z1099,(R (R Z5071 u78 78) u126 126),Z1099,Z1099⟩,⟨Z1858,Z6122,Z1858,Z1858⟩,⟨Z2634,Z7018,Z2634,Z2634⟩⟩,⟨⟨Z389,(R (R Z4150 u78 78) u96 96),Z389,Z389⟩,⟨Z1216,(R (R (R Z5183 u78 78) u112 112) u120 120),Z1216,Z1216⟩,⟨Z1990,Z6470,Z1990,Z1990⟩,⟨Z2859,(R Z7180 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z554 107),(R Z4540 u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1385,(R Z5608 u96 96),Z1385,Z1385⟩,⟨Z2195,(R (R Z6769 u16 16) u92 92),Z2195,Z2195⟩,⟨Z3337,(R Z7347 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3616,Z7612,(R Z164 u20 20)⟩,⟨Z908,(R Z4913 u78 78),Z908,Z908⟩,⟨(R u30 Z1627 30),(R Z5818 u112 112),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2502 49),(R Z6925 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3847,Z7821,(R Z299 u78 78)⟩,⟨(R u30 Z1115 30),(R Z5119 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1885,Z6218,Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R (R Z7058 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,(R (R Z4175 u78 78) u120 120),Z406,Z406⟩,⟨Z1287,(R Z5266 u126 126),Z1287,Z1287⟩,⟨Z2038,(R Z6558 u92 92),Z2038,Z2038⟩,⟨Z2965,Z7246,Z2965,Z2965⟩⟩,⟨⟨Z602,(R (R Z4581 u96 96) u126 126),Z602,Z602⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5661 u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u107 Z2228 107),Z6793,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3394,(R Z7383 u16 16),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41848 ok41848)
