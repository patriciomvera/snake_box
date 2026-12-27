import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288798956634136) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 123156577386536) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 936836692819181580) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1098971775351849002) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342651529) (lf 954870335600754742) (lf 11342651529) (lf 11342651529)) (node (lf 25841409253391) (lf 837769594571014198) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 765699907515662356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880247)) (node (node (lf 1220629) (lf 783709901133545496) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 116562057658446) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272277) (lf 792724804620124198) (lf 15101272277) (lf 15101272277)) (lf 3375389)) (node (node (lf 10551960982613777399822) (lf 123153624596508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565801365684) (lf 720652915320127496) (lf 105565801365684) (lf 105565801365684)) (node (lf 1892581) (lf 765702100364902436) (lf 1892581) (lf 1892581)) (lf 3359055))) (node (node (node (lf 1204363) (lf 107212987154460) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 13690830892) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 6567806579146423091212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233612) (lf 103365904629808) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 42333143932933) (lf 918841539252813888) (lf 42333143932933) (lf 42333143932933)) (node (lf 96218744414351) (lf 123157516910646) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 7674584206371291693076) (lf 14027432137) (lf 14027432137)) (lf 17114816747)) (node (node (lf 1237015) (lf 8264979098121896673304) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 1004417075240370184) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 614427) (lf 1044928582776586282) (lf 614427) (lf 614427)) (lf 3211559)) (node (node (lf 123708011454617) (lf 7084369466302363254814) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638576082975) (lf 1044923083607834632) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 7674647265562168016932) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 878304192522305566) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8265006131814288850990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 103363488759820) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 103366038896690) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745353871) (lf 1008922877850550356) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783081) (lf 1008908579434659898) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726246480931749908) (lf 8707655917696434176020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1148555360443678942)) (node (node (lf 10330573011789929414664) (lf 123155503644696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135252212596886) (lf 12617777247) (lf 135252212596886) (lf 135252212596886)) (node (lf 6510321749) (lf 1098976176351641650) (lf 6510321749) (lf 6510321749)) (lf 3326259)) (node (node (lf 125906229436549) (lf 112160789856286) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953551008) (lf 103363220324360) (lf 12953551008) (lf 12953551008)) (node (lf 16443547845) (lf 7674728330355460833316) (lf 16443547845) (lf 16443547845)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 1144006675268616232) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 6125057700878335901710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 112434676543674628493180980) (lf 1044949475376562256) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11879587981) (lf 17047249022) (lf 11879587981) (lf 11879587981)) (node (lf 102816619585683) (lf 112163608428616) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777815) (lf 1098959680723992596) (lf 1777815) (lf 1777815)) (lf 3318163)) (node (node (lf 10671579283) (lf 12214255644) (lf 10671579283) (lf 10671579283)) (node (lf 11511025036863824265240) (lf 1004399485335765034) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778271) (lf 134151156957246) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 127005875364007) (lf 810740300225347624) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 6493920523659648335884) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059760200) (lf 936852087726800934) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 878304192119652376) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 1144006672785571880) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 1098966279404814348) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 1044938479052324906) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 8265006136212335362102) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 103364831641620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443580633)) (node (node (lf 46732801187861) (lf 10200907800) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995749) (lf 1144027563506499662) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 936839992696242214) (lf 15101272265) (lf 15101272265)) (lf 3522845)) (node (node (lf 999887088878043286) (lf 756691607138664478) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738356244535) (lf 846754804398145544) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876131) (lf 8781415881189735350308) (lf 1876131) (lf 1876131)) (lf 3539279))) (node (node (node (lf 1597587) (lf 107215269134364) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 15033172012) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 8707628891700623392780) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 103365904678960) (lf 1957999) (lf 1957999))) (node (node (lf 112159649513604) (lf 12886237248) (lf 112159649513604) (lf 112159649513604)) (node (lf 792729753094504590) (lf 1144014369366966326) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 696403) (lf 6494001592850987663380) (lf 696403) (lf 696403)) (lf 8389615733)) (node (node (lf 10268893331) (lf 8265006119719660945432) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 1004396184787566604) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 96767761121328) (lf 1810635) (lf 1810635)) (lf 3244331)) (node (node (lf 319523) (lf 9371765731446508404766) (lf 319523) (lf 319523)) (node (lf 69823216672815) (lf 7674584199774221926408) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258149) (lf 90164114685988) (lf 7047258149) (lf 7047258149)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 1008913529518686238) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 112161863598126) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114947084) (lf 1062952875548573708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372022478413690945710) (lf 114361826410552) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9597722761) (lf 14228676692) (lf 9597722761) (lf 9597722761)) (node (lf 105564995961000) (lf 109964048269376) (lf 105564995961000) (lf 105564995961000)) (node (lf 8117540287063797563540) (lf 801722101693562900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1148555360443678942)) (node (node (lf 88520954912905) (lf 1143997876692549656) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558581) (lf 950356289404665892) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 127554087092280) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 8265096195010743402526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 1071960074534895624) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 9003074047650059616292) (lf 7449944167) (lf 7449944167)) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 954870335063883822) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 113261777895476) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 846767998940528654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 1071984267280367720) (lf 16443547829) (lf 16443547829))) (node (node (lf 14027071625) (lf 6420178589958019465240) (lf 14027071625) (lf 14027071625)) (node (lf 8929043885775664726162) (lf 123158724870216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826967) (lf 792723705108496420) (lf 1826967) (lf 1826967)) (lf 3293449)) (node (node (lf 12550627467) (lf 12482723868) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 122607358115888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826975) (lf 1062977066146562152) (lf 1826975) (lf 1826975)) (lf 3195205)) (node (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 8707529812508821061644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059530792) (lf 8781695105466144456742) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 918841536568459288) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 918833285130780716) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485861384) (lf 738667308461096972) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 1071950177185021994) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 107214598537270) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585039) (lf 900819989354315830) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 1062937482922655764) (lf 53331750412361) (lf 53331750412361)) (lf 135256306680024)) (node (node (lf 99516071190661) (lf 95667712540696) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 15033401440) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 1098969579281874982) (lf 14564270233) (lf 14564270233)) (lf 3473695)) (node (node (lf 10805829785) (lf 1144001175226777630) (lf 10805829785) (lf 10805829785)) (node (lf 35738356211759) (lf 738678308946083848) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892515) (lf 846773497975144484) (lf 1892515) (lf 1892515)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 123158389325852) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957384) (lf 98967723868206) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772262603) (lf 792710503989641228) (lf 15772262603) (lf 15772262603)) (node (lf 13503584176538450182190) (lf 1062952877964492848) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 43433863667727) (lf 1144019869408149568) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 8265042167208377647162) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728707) (lf 765693304271880212) (lf 1728707) (lf 1728707)) (lf 14020088513050675347548)) (node (node (lf 10671546515) (lf 109961363914776) (lf 10671546515) (lf 10671546515)) (node (lf 65424767508519) (lf 1071979316391034894) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1044931881311469616) (lf 1826971) (lf 1826971)) (lf 3178801)) (node (node (lf 1368227) (lf 837756400431480862) (lf 1368227) (lf 1368227)) (node (lf 35738356228145) (lf 8781397851398063046664) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 103365099372580) (lf 7852564549) (lf 7852564549)) (lf 3490145))) (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578863022218) (lf 123156980039726) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 720657313769357326) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 134153036005432) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805698697) (lf 15033720928) (lf 10805698697) (lf 10805698697)) (node (lf 92487031319406406334308386) (lf 113262583201856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974937) (lf 103364025581588) (lf 974937) (lf 974937)) (lf 8389402689)) (node (node (lf 972865490711134344) (lf 11274616860) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35737953558553) (lf 116011094540324) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 107764757299268) (lf 6241755165) (lf 6241755165)) (lf 3211577)) (node (node (lf 88859811120685952419553314) (lf 10604216350) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 8707800026287440527368) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 846773498109362214) (lf 16577798375) (lf 16577798375)) (lf 3342703))) (node (node (node (lf 79791760605869319544422404) (lf 1008913530995081268) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026184060971) (lf 123157382692916) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 103363622977550) (lf 61028331806735) (lf 61028331806735)) (lf 7986896951)) (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 113263388508236) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002143725928598) (lf 90170691403812) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178773)) (node (node (lf 1279072873654468628) (lf 1008911876090232860) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399648923) (lf 1062972119552196658) (lf 103916399648923) (lf 103916399648923)) (node (lf 8302034753247350751392) (lf 6272640672762163413028) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3342661)) (node (node (lf 26940786663461) (lf 837761897989619752) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 747685508469276684) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 792726997066711082) (lf 15638241481) (lf 15638241481)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 900822184887795756) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 8781388846397831544844) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 9003074050948594499626) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221931) (lf 8265096208204882935862) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027448525) (lf 6567779561946705330196) (lf 14027448525) (lf 14027448525)) (lf 8523849851)) (node (node (lf 954846693886673028) (lf 7822239225953552613400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859460757) (lf 1004392885984198664) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007709) (lf 103365502828586) (lf 1007709) (lf 1007709)) (lf 3195173)) (node (node (lf 15100813471) (lf 783713204902936606) (lf 15100813471) (lf 15100813471)) (node (lf 69823350956063) (lf 801728703729385480) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 9002803831672416895012) (lf 1990851) (lf 1990851)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 13087244316) (lf 4630618117) (lf 4630618117)) (node (lf 32438613270539) (lf 7527109347266800336942) (lf 32438613270539) (lf 32438613270539)) (node (lf 42336231399437) (lf 9002803818478277361676) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 103366038847538) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892706443) (lf 954875284275494988) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132681343016) (lf 113262180548666) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327135043605) (lf 9002776801278559600660) (lf 64327135043605) (lf 64327135043605)) (lf 8523800639)) (node (node (lf 12282159239) (lf 927825094444171288) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 122606553661476) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 103366039699506) (lf 1663131) (lf 1663131)) (lf 3195187)) (node (node (lf 29140078370853) (lf 8265006123018195828766) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 7674638242969750470664) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 1062952877159186468) (lf 15638241445) (lf 15638241445)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 7379517383576880857140) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 765699907113009166) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329300565) (lf 130854501072958) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14027202703) (lf 123158389555296) (lf 14027202703) (lf 14027202703)) (node (lf 100617462112403) (lf 123158187999296) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777875) (lf 103364025630740) (lf 1777875) (lf 1777875)) (lf 3227907)) (node (node (lf 1946378259) (lf 360476) (lf 1946378259) (lf 1946378259)) (node (lf 31339638497305) (lf 1062972118612672548) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832804045) (lf 130854501482606) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 100617059377319) (lf 11274649640) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 720654015100207116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 103365233541158) (lf 16040911015) (lf 16040911015)) (lf 3277173))) (node (node (node (lf 92919001325703) (lf 837769597188259894) (lf 92919001325703) (lf 92919001325703)) (node (lf 34637904994319) (lf 7527109351664846848054) (lf 34637904994319) (lf 34637904994319)) (node (lf 100948774286038799349235726) (lf 1071960074937548814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2089207)) (node (node (lf 10403094675) (lf 8264898033328603856920) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 1008918475039309900) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 1062939682751217700) (lf 5973385241) (lf 5973385241)) (lf 3375385)) (node (node (lf 1302559) (lf 13690830876) (lf 1302559) (lf 1302559)) (node (lf 1126003273486450858) (lf 129756533588076) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876647) (lf 8560036937906308562980) (lf 876647) (lf 876647)) (lf 3375437)) (node (node (lf 31339370061863) (lf 113260972589096) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 87970325921804) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 8707664936990316838954) (lf 1925227) (lf 1925227)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 819744752580083736) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1008898683830009896) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 1044923083876270092) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 103365502025770) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490135177) (lf 1008906383028650038) (lf 13490135177) (lf 13490135177)) (node (lf 61026049810471) (lf 9371783759039157452854) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 792721505279934484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114783975)) (node (node (lf 29139004497941) (lf 837753097467297816) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 123159127523406) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 801732003874881574) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 86441664369572064459407374) (lf 1015836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12886450362) (lf 846753704886501384) (lf 12886450362) (lf 12886450362)) (node (lf 1925349) (lf 846770199440212004) (lf 1925349) (lf 1925349)) (lf 3408207))) (node (node (node (lf 1335435) (lf 100066497314844) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 13825065004) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 765688906225369100) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906717900) (lf 1044931877552980016) (lf 15906717900) (lf 15906717900))) (node (node (lf 42334217805837) (lf 954870336271843392) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971431) (lf 1008906380411404342) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 8707601874500905631764) (lf 15101206733) (lf 15101206733)) (lf 17114816699)) (node (node (lf 2080579607) (lf 102264782405656) (lf 2080579607) (lf 2080579607)) (node (lf 1098977826827436180) (lf 1004384090159480844) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007643) (lf 1062942981286101034) (lf 1007643) (lf 1007643)) (lf 3326247)) (node (node (lf 15101075617) (lf 7822239229252087496734) (lf 15101075617) (lf 15101075617)) (node (lf 69823216705583) (lf 1062937482117349384) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315726437) (lf 8707664933691781955620) (lf 7315726437) (lf 7315726437)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 900827138461597726) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 105564793733166) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947140) (lf 882808890453426188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1076488969238724782) (lf 1062952878098710578) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892837519) (lf 14227767331) (lf 13892837519) (lf 13892837519)) (node (lf 11879702697) (lf 12483264570) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206549) (lf 8781442893991406600212) (lf 134705007206549) (lf 134705007206549)) (lf 140204511772894)) (node (node (lf 10330573028832560988180) (lf 1008889887736987672) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107986125593821334) (lf 130852622024787) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 12617777208) (lf 6510321741) (lf 6510321741)) (lf 3375413)) (node (node (lf 810740302977712260) (lf 9371864810638310735902) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953452704) (lf 936852085713534984) (lf 12953452704) (lf 12953452704)) (node (lf 16443547813) (lf 8707745998485074772004) (lf 16443547813) (lf 16443547813)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 107214866432044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 8117504253868195217548) (lf 6272631653468280750094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662549) (lf 1062963873886077008) (lf 16443662549) (lf 16443662549))) (node (node (lf 14027071629) (lf 139651063988348) (lf 14027071629) (lf 14027071629)) (node (lf 133603213631667) (lf 918844283468480584) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023635) (lf 9003074038853966594068) (lf 2023635) (lf 2023635)) (lf 3326211)) (node (node (lf 10671579275) (lf 864793387331960860) (lf 10671579275) (lf 10671579275)) (node (lf 11511056563710483300376) (lf 122606955511850) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1843423) (lf 1062957274937262148) (lf 1843423) (lf 1843423)) (lf 3506497)) (node (node (lf 127005875298439) (lf 9371756729744811786280) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 6567707499954620760076) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760168) (lf 1044938478783889446) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 864780748853870616) (lf 548875) (lf 548875)) (node (lf 31338833158153) (lf 810743593928343596) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 6272631652368769122316) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1062952877561839658) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 105565330604086) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 87970862841876) (lf 1712209) (lf 1712209)) (lf 135256306680024)) (node (node (lf 83418980840614172431630340) (lf 6862972505321892069400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 123159530176596) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843417) (lf 1044926383753330726) (lf 1843417) (lf 1843417)) (lf 3359007)) (node (node (lf 999887088878043278) (lf 837756396002181150) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 35738356244527) (lf 7674485120582419595272) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925351) (lf 9002776810074652622884) (lf 1925351) (lf 1925351)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 112163272884252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 1015852) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302231115) (lf 8781415867995595816972) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324303) (lf 882808892869345328) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866342) (lf 8265006138411358617658) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 942163) (lf 846767999343181844) (lf 942163) (lf 942163)) (lf 8389615725)) (node (node (lf 10671562903) (lf 105563317338136) (lf 10671562903) (lf 10671562903)) (node (lf 65424767508531) (lf 1004396184921784334) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056413) (lf 103365905481776) (lf 2056413) (lf 2056413)) (lf 3260715)) (node (node (lf 352291) (lf 7822257243650597011486) (lf 352291) (lf 352291)) (node (lf 69823216672799) (lf 8781388844198808289288) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852630117) (lf 1044925280483213348) (lf 7852630117) (lf 7852630117)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 918829989817319470) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939107644646129676) (lf 1071960074803331084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852679219) (lf 127555966140472) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805698701) (lf 116561319788628) (lf 10805698701) (lf 10805698701)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 7674647256766074994708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523849825)) (node (node (lf 720660063086346376) (lf 954849988058529820) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772813353) (lf 1004399484933111844) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369941) (lf 129753110380600) (lf 8389369941) (lf 8389369941)) (lf 3408183)) (node (node (lf 1026919682161262724) (lf 116558836432926) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 936823494652968968) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 846770199574429734) (lf 7047274535) (lf 7047274535)) (lf 3211631))) (node (node (node (lf 9740061028098481635332) (lf 1008913530592428078) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189349415) (lf 116560312827956) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 846770197963816974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443416757) (lf 1071986466303623276) (lf 16443416757) (lf 16443416757))) (node (node (lf 14027202697) (lf 6862900447727854010392) (lf 14027202697) (lf 14027202697)) (node (lf 8929061900174174208146) (lf 13422788680) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023623) (lf 801730904363253796) (lf 2023623) (lf 2023623)) (lf 3326217)) (node (node (lf 15944730714125) (lf 102262903357468) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957843482) (lf 116011094638640) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 1099005863165591656) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 8486322021408760414342) (lf 819747499480105000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 8781316788803793485836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353596925313064) (lf 6567833617236861780010) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 12080021548) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035271) (lf 846766899294666764) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 7674728333653995716650) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 954870335869190202) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 112162400469046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395977) (lf 1098966279941685268) (lf 53331750395977) (lf 53331750395977)) (lf 16510681304)) (node (node (lf 117110136316053) (lf 7379508360984463310872) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 139653010145376) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777817) (lf 792727003643379754) (lf 1777817) (lf 1777817)) (lf 3490079)) (node (node (lf 106113677910169) (lf 6715398556030482104350) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356211743) (lf 747685508200841224) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 792723698531827748) (lf 1990891) (lf 1990891)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 1335324) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915941000) (lf 6863008546213539004462) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13758980235) (lf 846773496364531724) (lf 13758980235) (lf 13758980235)) (node (lf 13503516619794991923246) (lf 1071960077219250224) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105863866925062) (lf 954873085252239432) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 846770198366470164) (lf 1990867) (lf 1990867)) (lf 2089087)) (node (node (lf 12282159251) (lf 900803496679899160) (lf 12282159251) (lf 12282159251)) (node (lf 34638307680295) (lf 1004392886789505044) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056403) (lf 1062946279820984368) (lf 2056403) (lf 2056403)) (lf 3211569)) (node (node (lf 1400995) (lf 9371783745845017919518) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 846770197561163784) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 882808892064038948) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 89620801880094) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 11677958190) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 846758103335731214) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056519836713138) (lf 130849266188344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879440521) (lf 15033172035) (lf 11879440521) (lf 11879440521)) (node (lf 92487031301390908245950482) (lf 8265096213702441074752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729111) (lf 81368021663764) (lf 729111) (lf 729111)) (lf 3162371)) (node (node (lf 972865490711117960) (lf 92367298560028) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 31339772715033) (lf 122608164306980) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369885) (lf 114361827065936) (lf 8389369885) (lf 8389369885)) (lf 3277113)) (node (node (lf 88859811084653856798556166) (lf 139648580960286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 8781587002582412951560) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 8560081975002093977638) (lf 15638257863) (lf 15638257863)) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 12080930868) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637904994343) (lf 12080611380) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197556295) (lf 882808890587643918) (lf 61028197556295) (lf 61028197556295)) (lf 8523800631)) (node (node (lf 1543675923) (lf 711652312329994264) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 927853681746493516) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 882795697656070180) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 1279072873654468620) (lf 12885426204) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399583387) (lf 14161510456) (lf 103916399583387) (lf 103916399583387)) (node (lf 1013431976714764448) (lf 6494001601647080685604) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408201)) (node (node (lf 31338833174565) (lf 105564391079976) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302198343) (lf 765699906978791436) (lf 5302198343) (lf 5302198343)) (node (lf 15638241449) (lf 8707655929791062081578) (lf 15638241449) (lf 15638241449)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 12482723884) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668971721) (lf 9002749775282748817420) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429720636300764741676) (lf 801737494453698608) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7453250302387237781643) (lf 13087752250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 116560447045686) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 738671706507608084) (lf 14027448521) (lf 14027448521)) (lf 8389615675)) (node (node (lf 954862087250813074) (lf 8264961083723387158552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 1004399483054063624) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 93469226287146) (lf 761883) (lf 761883)) (lf 3260709)) (node (node (lf 123708011454623) (lf 98966650126366) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576148527) (lf 87970057486344) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990819) (lf 801730897383931940) (lf 1990819) (lf 1990819)) (lf 3539287))) (node (node (node (lf 4630683653) (lf 139648916504604) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 7822257252446690033710) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 8707664920497642422284) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 97860696080434) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 13691805772) (lf 10671480967) (lf 10671480967)) (node (lf 11215908654132681343016) (lf 8265096210403906191418) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102762974726248130400632900) (lf 6567833605142233874452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523735103)) (node (node (lf 6715326495144419672198) (lf 9371873814539030609944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 10738098232) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056347) (lf 936846589766008882) (lf 2056347) (lf 2056347)) (lf 3227955)) (node (node (lf 88255274378863047984037892) (lf 105563719991326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 7674647250169005228040) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443613413) (lf 1071960076413943844) (lf 16443613413) (lf 16443613413)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 7527091336166825705524) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 792721504877281294) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 936856487249707076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805682313) (lf 1335420) (lf 10805682313) (lf 10805682313)) (node (lf 133602945179827) (lf 1008911877969543232) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827033) (lf 1062952876085444628) (lf 1827033) (lf 1827033)) (lf 3252619)) (node (node (lf 1946378251) (lf 11677319196) (lf 1946378251) (lf 1946378251)) (node (lf 35737953443865) (lf 1004396186532397094) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 134153036365940) (lf 794719) (lf 794719)) (lf 3506491)) (node (node (lf 100616656707719) (lf 95668786282536) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 846754804666581004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1044926379994841126) (lf 16577781927) (lf 16577781927)) (lf 3309941))) (node (node (node (lf 10268778629) (lf 878304194132918326) (lf 10268778629) (lf 10268778629)) (node (lf 61027123601455) (lf 7822257256844736544822) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644899552838074382) (lf 1071934784022233102) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023655)) (node (node (lf 12013707411) (lf 92369177608216) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 13691224140) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 1071946882005975076) (lf 6510288969) (lf 6510288969)) (lf 3408153)) (node (node (lf 34636696870927) (lf 13825064988) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126003273486450842) (lf 129757338894444) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942183) (lf 8781397866791225835556) (lf 942183) (lf 942183)) (lf 3391821)) (node (node (lf 26940786663433) (lf 8265096200508301541416) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 103364831576076) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 9002812842170206535722) (lf 7449976939) (lf 7449976939)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 878301993096364056) (lf 286725) (lf 286725)) (node (lf 31339370061861) (lf 11275305000) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 1062937482385784844) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 882808892466692138) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490266249) (lf 1008913531129298998) (lf 13490266249) (lf 13490266249)) (node (lf 34637770743823) (lf 7379562420672666271798) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 801728704534691860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114783927)) (node (node (lf 46731190542357) (lf 954846689523761176) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716797751741530132) (lf 13825441870) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777877) (lf 91270202982438) (lf 1777877) (lf 1777877)) (lf 3440925)) (node (node (lf 88521357582479) (lf 17046683676) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685099188) (lf 7674476113383164837896) (lf 12685099188) (lf 12685099188)) (node (lf 1990885) (lf 765702100767555620) (lf 1990885) (lf 1990885)) (lf 3440975))) (node (node (node (lf 1597579) (lf 107214597963804) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 1008922871206674476) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 846770197829599244) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833233612) (lf 1062946276330897456) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13758472331) (lf 1008911880586788928) (lf 13758472331) (lf 13758472331)) (node (lf 131403384971407) (lf 12214829110) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206729) (lf 8781388850795878055956) (lf 15101206729) (lf 15101206729)) (lf 16846315707)) (node (node (lf 3691192343) (lf 837753101896597528) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 950349690724188172) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1098971778305130538) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162411)) (node (node (lf 1008911880453079192) (lf 100066161770526) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823216705567) (lf 1098966279136378888) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852597349) (lf 9002812838871671652388) (lf 7852597349) (lf 7852597349)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 954870333990141982) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 7527172397661583638574) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344237589254090412032012) (lf 936852085981970444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696787118) (lf 1098981675117740082) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 13892968591) (lf 14228414548) (lf 13892968591) (lf 13892968591)) (node (lf 12953460911) (lf 139650460008506) (lf 12953460911) (lf 12953460911)) (node (lf 134704470204565) (lf 801722101290909716) (lf 134704470204565) (lf 134704470204565)) (lf 140204511707358)) (node (node (lf 10330573028832560988168) (lf 10201563160) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135252212498582) (lf 1004393987374891044) (lf 135252212498582) (lf 135252212498582)) (node (lf 8389402717) (lf 10737926200) (lf 8389402717) (lf 8389402717)) (lf 3424565)) (node (node (lf 1026919682362613922) (lf 113260301500446) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115489988768) (lf 1044938476770623496) (lf 106115489988768) (lf 106115489988768)) (node (lf 15369543845) (lf 8781695104366632828964) (lf 15369543845) (lf 15369543845)) (lf 3178861))) (node (node (node (lf 1122313) (lf 1335340) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707800064226900869260) (lf 846766899428884494) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662517) (lf 1098992670905106512) (lf 16443662517) (lf 16443662517))) (node (node (lf 14027202701) (lf 864774695634042904) (lf 14027202701) (lf 14027202701)) (node (lf 6863008549520194945170) (lf 113263120072776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728663) (lf 747687708834709540) (lf 1728663) (lf 1728663)) (lf 3350935)) (node (node (lf 12550660251) (lf 954865381221548060) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 1071979318270083114) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1044949473497514064) (lf 1827023) (lf 1827023)) (lf 3547567)) (node (node (lf 6715398561535624495238) (lf 7527091329569755938856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 666609714423037964) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 1062952877293404198) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490654584856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 11677319212) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 6493992581253686394892) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1071960076816597034) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 13087719478) (lf 10403029131) (lf 10403029131)) (node (lf 61027123585063) (lf 864791192335286326) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523156041) (lf 936836693356052500) (lf 44535523156041) (lf 44535523156041)) (lf 16510779624)) (node (node (lf 99516071190675) (lf 7084333434206809341976) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460787) (lf 14228095060) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272217) (lf 1062940782262845478) (lf 15101272217) (lf 15101272217)) (lf 3408159)) (node (node (lf 999887088878010510) (lf 1008893184392396830) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 35738356244511) (lf 720657313366704136) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 6567833613938326896676) (lf 1990887) (lf 1990887)) (lf 3391829))) (node (node (node (lf 1089541) (lf 116561319460892) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 17046683692) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291179273090748661770) (lf 9002776796880513089548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 936852088397889584) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43432789794827) (lf 105564056027200) (lf 43432789794827) (lf 43432789794827)) (node (lf 8781442908838841073806) (lf 105565599039546) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 679955) (lf 6494019607249497178132) (lf 679955) (lf 679955)) (lf 8389566573)) (node (node (lf 10268893319) (lf 864774699660869656) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930791) (lf 1004399483456716814) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 882802294725836848) (lf 1810587) (lf 1810587)) (lf 3309867)) (node (node (lf 417827) (lf 8264979101420431556638) (lf 417827) (lf 417827)) (node (lf 69823216607263) (lf 846767998537875464) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693637) (lf 1062939679261130788) (lf 7315693637) (lf 7315693637)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422562) (lf 8265096203806836424750) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100344827939109294114897932) (lf 1062926485121646604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 129754989428792) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879440525) (lf 1144030866671910996) (lf 11879440525) (lf 11879440525)) (node (lf 32439284441139) (lf 918839885421969472) (lf 32439284441139) (lf 32439284441139)) (node (lf 9002984002601856041108) (lf 8707664924895688933396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523849793)) (node (node (lf 972865490711134356) (lf 10603446300) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 31339772813337) (lf 1004400584444756004) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 134151156957240) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 30239724216359) (lf 123155906297886) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 7674728314962298044424) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 765703200279183398) (lf 7449927719) (lf 7449927719)) (lf 3244399))) (node (node (node (lf 9740205143286557491204) (lf 11678277678) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637904994347) (lf 954862085371232308) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523139599) (lf 846773496498749454) (lf 44535523139599) (lf 44535523139599)) (node (lf 1103514964915290292) (lf 1099008064067895404) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14027202721) (lf 7822131139562495524888) (lf 14027202721) (lf 14027202721)) (node (lf 8929061901273685835922) (lf 139651399532616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 90170691354660) (lf 1630359) (lf 1630359)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 927847081589604380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104749883086422042) (lf 1044957720908464176) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517712) (lf 1099008062188847212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260741)) (node (node (lf 8486322024707295297670) (lf 8264979106917989695528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 9002677717688710758412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 792726996664057898) (lf 15638257865) (lf 15638257865)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 1008895936929988632) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 1008906378532012076) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 738667308863750156) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 8707746001783609655338) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 1008908582051905594) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 918834387863830582) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858317001) (lf 6272631656766815633428) (lf 114912858317001) (lf 114912858317001)) (lf 16376463576)) (node (node (lf 117110136283269) (lf 7822230218754297856024) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 1144037459111149664) (lf 103915996881045) (lf 103915996881045)) (node (lf 761939) (lf 801734202898137130) (lf 761939) (lf 761939)) (lf 3522847)) (node (node (lf 123705863954585) (lf 6862972508620426952734) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956087) (lf 765699906710355976) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 8560081973902582349860) (lf 1925315) (lf 1925315)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 1597468) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8264961095818015064110) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 792710504392294412) (lf 13893197963) (lf 13893197963)) (node (lf 140203773485263) (lf 8707746005082144538672) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671480971) (lf 13423370312) (lf 10671480971) (lf 10671480971)) (node (lf 35737416622125) (lf 112162668904506) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 765693304674533396) (lf 1728659) (lf 1728659)) (lf 8523833407)) (node (node (lf 10671546503) (lf 112160387203096) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855638) (lf 90170691575844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1098975076840013872) (lf 1728667) (lf 1728667)) (lf 3244337)) (node (node (lf 1466531) (lf 7379562407478526738462) (lf 1466531) (lf 1466531)) (node (lf 4362592305) (lf 7674611221371986198536) (lf 4362592305) (lf 4362592305)) (node (lf 16443580645) (lf 936852087592583204) (lf 16443580645) (lf 16443580645)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 107212987924510) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131685) (lf 139649654702126) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 738678309348737038) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 134148203724856) (lf 2007157) (lf 2007157))) (node (node (lf 11879587983) (lf 15033983072) (lf 11879587983) (lf 11879587983)) (node (lf 92487031319405306755432466) (lf 116561118134336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 680007) (lf 1062930883168108564) (lf 680007) (lf 680007)) (lf 3187075)) (node (node (lf 1269787) (lf 102258474057756) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 1044957720103157796) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 127555966599272) (lf 15101305045) (lf 15101305045)) (lf 3326265)) (node (node (lf 88859811120682653817520134) (lf 1144001175227432990) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 9002947931467330224136) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257831) (lf 801731996895559718) (lf 15638257831) (lf 15638257831)) (lf 3178869))) (node (node (node (lf 9740205152083657170948) (lf 13087703092) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941189316623) (lf 139650057355316) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556239) (lf 1044938477173276686) (lf 61028197556239) (lf 61028197556239)) (lf 7986798647)) (node (node (lf 3422724115) (lf 6641584554839210524696) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 116561923440716) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288981) (lf 936838893184614436) (lf 6510288981) (lf 6510288981)) (lf 3293461)) (node (node (lf 10478164980977407000588) (lf 105561438289948) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001394393259) (lf 127558314950712) (lf 138001394393259) (lf 138001394393259)) (node (lf 1013431976446263456) (lf 747687701855387684) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457353)) (node (node (lf 22542605918217) (lf 864783495753891880) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912811079) (lf 792721504743063564) (lf 6912811079) (lf 6912811079)) (node (lf 15638012073) (lf 9002803834970951778346) (lf 15638012073) (lf 15638012073)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 89620399226904) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 12885426220) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 846767998806310924) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307833233612) (lf 8707664940288851722288) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1155085) (lf 102265521143866) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 954863184882860086) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206735) (lf 846766899831537684) (lf 15101206735) (lf 15101206735)) (lf 8523833403)) (node (node (lf 954862087049461892) (lf 100065759117336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 846776247694688404) (lf 122604673761288) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 680011) (lf 882798996190953514) (lf 680011) (lf 680011)) (lf 3309861)) (node (node (lf 12953329817) (lf 9371756724247253647390) (lf 12953329817) (lf 12953329817)) (node (lf 34638576148511) (lf 103364831543304) (lf 34638576148511) (lf 34638576148511)) (node (lf 1597603) (lf 846774597486788644) (lf 1597603) (lf 1597603)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 107212987269150) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 102266258800686) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 103363488710668) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773255855) (lf 1062947375842525234) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11745222791) (lf 112163273277516) (lf 11745222791) (lf 11745222791)) (node (lf 1369129474381430824) (lf 116560715481146) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 102762089264516544363790356) (lf 792714902036152340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457101795695841518534718)) (node (node (lf 1253401) (lf 8265096191712208519192) (lf 1253401) (lf 1253401)) (node (lf 100617260679318) (lf 12617777235) (lf 100617260679318) (lf 100617260679318)) (node (lf 9224371956932425629850) (lf 1044932980823097394) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277107)) (node (node (lf 88255274414891845003001860) (lf 864777998195752990) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115489988768) (lf 103363220275208) (lf 106115489988768) (lf 106115489988768)) (node (lf 15906676933) (lf 1098981674178215972) (lf 15906676933) (lf 15906676933)) (lf 3228009))) (node (node (node (lf 13355835527) (lf 92369916493864) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 100067638165556) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 103364831592462) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936101522781798452) (lf 1062957276816310340) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11879424137) (lf 1597564) (lf 11879424137) (lf 11879424137)) (node (lf 133603213615283) (lf 12885917760) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777863) (lf 1098981673104474132) (lf 1777863) (lf 1777863)) (lf 3285391)) (node (node (lf 3959660571) (lf 12080021532) (lf 3959660571) (lf 3959660571)) (node (lf 11511056563710617616424) (lf 1004399485067329574) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778319) (lf 129753110380606) (lf 778319) (lf 778319)) (lf 3522875)) (node (node (lf 127005875314855) (lf 8264952085320225423400) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 720657313635139596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 103365233590310) (lf 15503777959) (lf 15503777959)) (lf 3342709))) (node (node (node (lf 13490004101) (lf 864791194952532022) (lf 13490004101) (lf 13490004101)) (node (lf 61026184060943) (lf 8264979114614571089974) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967751) (lf 738678309751390228) (lf 131405666967751) (lf 131405666967751)) (lf 2023607)) (node (node (lf 12013723795) (lf 756688308603781144) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 1098968479770247204) (lf 6510288921) (lf 6510288921)) (lf 3424537)) (node (node (lf 10551960965571011592206) (lf 14227767324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126002723126591642) (lf 130856849883198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942147) (lf 6494019616045590200356) (lf 942147) (lf 942147)) (lf 3457357)) (node (node (lf 57727649128487) (lf 116559507521576) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 87970325970956) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 103365501976618) (lf 7315742763) (lf 7315742763)) (lf 3539327))))) (node (node (node (node (node (lf 90119) (lf 837759151089598488) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 139649252048936) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 1071944681640542220) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 936852087995236394) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 12214255651) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585067) (lf 7527136373262611120182) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125265038) (lf 87970862792724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577781943)) (node (node (lf 46732801155093) (lf 1008889885857513496) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716797751741415444) (lf 139651802185806) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564368537) (lf 103365234393126) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 8191075032088930599054) (lf 92369580261406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12886450356) (lf 720654014831771656) (lf 12886450356) (lf 12886450356)) (node (lf 1876163) (lf 8707628904894762926116) (lf 1876163) (lf 1876163)) (lf 3457359))) (node (node (node (lf 1335443) (lf 105564055535644) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 14227767340) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 765688906628022284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906668748) (lf 1098975073886732336) (lf 15906668748) (lf 15906668748))) (node (node (lf 13758472325) (lf 1008913531800387648) (lf 13758472325) (lf 13758472325)) (node (lf 131403384938639) (lf 139650191573046) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229322191048) (lf 9002749779680795328532) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846250171)) (node (node (lf 3691241495) (lf 7822284261949826400280) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930803) (lf 1004392886252634124) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810643) (lf 801737501433020464) (lf 1810643) (lf 1810643)) (lf 3195179)) (node (node (lf 303139) (lf 819742001921966110) (lf 303139) (lf 303139)) (node (lf 34638307647519) (lf 846766899026231304) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258181) (lf 103365099323428) (lf 7047258181) (lf 7047258181)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 1008895937332641822) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649227) (lf 109962840309806) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344827885064449117683724) (lf 1044938477039058956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712428351662) (lf 12616974392) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842271574514024582) (lf 14227767363) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460905) (lf 8265042170506912530496) (lf 12953460905) (lf 12953460905)) (node (lf 9003002018649834406084) (lf 846774596413046804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204243271902)) (node (node (lf 88520954929301) (lf 139648178307096) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 1004396186398179364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 114359947362360) (lf 6510321693) (lf 6510321693)) (lf 3506485)) (node (node (lf 1026913085091496068) (lf 9371873817837565493278) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 1062952875280138248) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8781713118765142343716) (lf 1892455) (lf 1892455)) (lf 3195245))) (node (node (node (lf 40133852209159) (lf 1597484) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403915789) (lf 9371864822732938641460) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 8781388847497343172622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547861) (lf 1062977068025610344) (lf 16443547861) (lf 16443547861))) (node (node (lf 11879587977) (lf 10200776728) (lf 11879587977) (lf 11879587977)) (node (lf 8929061901273753084066) (lf 116561655005256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023647) (lf 765702107344224292) (lf 2023647) (lf 2023647)) (lf 3178761)) (node (node (lf 12550627475) (lf 1008908577555300380) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 1004400585250062384) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 1098992669026058320) (lf 2089183) (lf 2089183)) (lf 3178821)) (node (node (lf 8486322024707362447522) (lf 8264961092519480180776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172896167502018) (lf 846758103201513484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 1071960076548161574) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 900827138058944536) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 819754091852234796) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 6567779557548658819084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 1062942977796063274) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 100066497888310) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 109963377180726) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 1044923084413141012) (lf 53331750412365) (lf 53331750412365)) (lf 16510779608)) (node (node (lf 117108257235091) (lf 8264925054926368129048) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777865) (lf 1071947981517602854) (lf 1777865) (lf 1777865)) (lf 3440927)) (node (node (lf 999886538786652302) (lf 10603560990) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956091) (lf 7674512142180183867400) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 792723698129174564) (lf 1892547) (lf 1892547)) (lf 3424597))) (node (node (node (lf 872488965) (lf 123156241842204) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957412) (lf 7822230230848925761582) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893214411) (lf 6567833600744187363340) (lf 13893214411) (lf 13893214411)) (node (lf 69826438094895) (lf 1044938479454978096) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789794823) (lf 107215269625920) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071953480082866318) (lf 864793391358541882) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1745107) (lf 6567806583544469602324) (lf 1745107) (lf 1745107)) (lf 8389501021)) (node (node (lf 12282175639) (lf 8265042148516679974936) (lf 12282175639) (lf 12282175639)) (node (lf 65425170178103) (lf 122605076463630) (lf 65425170178103) (lf 65425170178103)) (node (lf 2056415) (lf 936845490254381104) (lf 2056415) (lf 2056415)) (lf 3457327)) (node (node (lf 1351843) (lf 102265185058846) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7674593206973476683784) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1098968476816965668) (lf 7315693605) (lf 7315693605)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 10603749406) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 116559910174766) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886871749) (lf 8781713105571002810380) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 130854501072952) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026924173) (lf 15033172003) (lf 14026924173) (lf 14026924173)) (node (lf 92484965266054652776169490) (lf 8265069192104676802624) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002017000365523092) (lf 9002812830075578630164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523620417)) (node (node (lf 972861642219094152) (lf 86869740339228) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558569) (lf 122606552809508) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369933) (lf 12617777214) (lf 8389369933) (lf 8389369933)) (lf 3178809)) (node (node (lf 88858040197222780681601030) (lf 1008893186271871006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 792724797640802342) (lf 16040927463) (lf 16040927463)) (lf 3285391))) (node (node (node (lf 9740205152082650513412) (lf 13087653934) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189349391) (lf 9371900851529957670964) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806791) (lf 103363622928398) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 8707800059272789360708) (lf 2023543) (lf 2023543))) (node (node (lf 936845489046913160) (lf 8264852997332330070040) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1482805) (lf 1144024264971616328) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 103365100175396) (lf 2023575) (lf 2023575)) (lf 3293455)) (node (node (lf 10478164980977407000588) (lf 954868679756480540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648939) (lf 1071979318672736304) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013431976714764496) (lf 1099009161700474990) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293509)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 738678309214519308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257833) (lf 846773498377797674) (lf 15638257833) (lf 15638257833)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 12214255660) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 8707601870102859120652) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429645) (lf 8781713122063677227050) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476885643) (lf 1008913531397734458) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 113261912113206) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573325) (lf 6493992585651732906004) (lf 123709085573325) (lf 123709085573325)) (lf 2056315)) (node (node (lf 810731505810817156) (lf 98966247473176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 17046683772) (lf 134702859460773) (lf 134702859460773)) (node (lf 761931) (lf 93469226237994) (lf 761931) (lf 761931)) (lf 3178789)) (node (node (lf 12953329823) (lf 95668115193886) (lf 12953329823) (lf 12953329823)) (node (lf 35738356146207) (lf 792721504474628104) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925283) (lf 8707655926492527198244) (lf 1925283) (lf 1925283)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 10939760668) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 100067235512366) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 8707655913298387664908) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 9003074054247129382960) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 954875282128011340) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622121) (lf 918836586887086138) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 8707628896098669903892) (lf 1744981) (lf 1744981)) (lf 8523800687)) (node (node (lf 12282224791) (lf 113259898847256) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407757334) (lf 90170691674148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 97867272749106) (lf 2056395) (lf 2056395)) (lf 3162419)) (node (node (lf 1351717) (lf 7527136360068471586846) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 846773496096096264) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 1044938478649671716) (lf 15638241477) (lf 15638241477)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 1008898686447255592) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131661) (lf 1144009971320455214) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 747685508603494414) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329415253) (lf 129754989428798) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14027071631) (lf 123156242071648) (lf 14027071631) (lf 14027071631)) (node (lf 102816619602099) (lf 954868682440998976) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038938879508502) (lf 1098959680723943444) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3219847)) (node (node (lf 2080612379) (lf 123151745122332) (lf 2080612379) (lf 2080612379)) (node (lf 35737953542169) (lf 1062965521542905892) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305037) (lf 129754989854828) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 88859811120685952352403462) (lf 954855485616783400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336097181701) (lf 8781695088973470040072) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911047) (lf 846774597621006374) (lf 16040911047) (lf 16040911047)) (lf 3195253))) (node (node (node (lf 10268778631) (lf 107214464319540) (lf 10268778631) (lf 10268778631)) (node (lf 61026184060967) (lf 1144013269855338548) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 1062952875682791438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023667)) (node (node (lf 10134659219) (lf 7379454317788934766616) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 123158993305676) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 1044925284241702948) (lf 5973385289) (lf 5973385289)) (lf 3326229)) (node (node (lf 1279072873654419468) (lf 13422362652) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 846779546229620890) (lf 129757338239032) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843877) (lf 846768000416923684) (lf 843877) (lf 843877)) (lf 3195211)) (node (node (lf 57727112241189) (lf 112161460944936) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528711) (lf 801728703997820940) (lf 4899528711) (lf 4899528711)) (node (lf 1049465172316979368) (lf 801734195918815274) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 107212585271320) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 13422362668) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 6494019602851450667020) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906717924) (lf 9002812845468741419056) (lf 15906717924) (lf 15906717924))) (node (node (lf 42333143932939) (lf 107214866972730) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221903) (lf 9371900852629469298742) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 738671706910261268) (lf 123709085556937) (lf 123709085556937)) (lf 17114816755)) (node (node (lf 954862087250813060) (lf 7822257240352062128152) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098981675319574692) (lf 950373879711924232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 679963) (lf 936842191719497770) (lf 679963) (lf 679963)) (lf 3162407)) (node (node (lf 15100813465) (lf 6863008537417445982238) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705591) (lf 936836692550746120) (lf 69823216705591) (lf 69823216705591)) (node (lf 8929278100447367282850) (lf 801730897786585124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 837759151492251678) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 837765196524503086) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928820162573) (lf 1062926485121597452) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983758) (lf 1098976173398360114) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892706439) (lf 13826023502) (lf 13892706439) (lf 13892706439)) (node (lf 1369129474381414440) (lf 123157785346106) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974726248130400632852) (lf 846773496901402644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204578889967)) (node (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 135252212596902) (lf 14161510560) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810525) (lf 1062947379332612146) (lf 1810525) (lf 1810525)) (lf 3309875)) (node (node (lf 125906229469349) (lf 109961766567966) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953551024) (lf 936823494652919816) (lf 12953551024) (lf 12953551024)) (node (lf 15906676901) (lf 1062939679261179940) (lf 15906676901) (lf 15906676901)) (lf 3260777))) (node (node (node (lf 11208417415) (lf 107213659013160) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 102266661453876) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629901) (lf 1098966279539032078) (lf 130306960629901) (lf 130306960629901)) (node (lf 13724904574675183108148) (lf 1071964476071067716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026907785) (lf 17046986878) (lf 14026907785) (lf 14026907785)) (node (lf 133602810945683) (lf 139650862661696) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023641) (lf 1062930883168157716) (lf 2023641) (lf 2023641)) (lf 3293443)) (node (node (lf 3959676955) (lf 864791188308672540) (lf 3959676955) (lf 3959676955)) (node (lf 11511056563710617616408) (lf 122606687027238) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1040479) (lf 130852622024766) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 100617059360903) (lf 98967321215016) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 6051198665889813790732) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 882808892198256678) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 954863187500105782) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637770743847) (lf 102266795671606) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532684431) (lf 747685509006147604) (lf 131405532684431) (lf 131405532684431)) (lf 17114783987)) (node (node (lf 12013756563) (lf 9371702677753190219800) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 1144026463994871884) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 765703206855852070) (lf 5973286937) (lf 5973286937)) (lf 3473689)) (node (node (lf 10551960982613777399830) (lf 15033171996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557187765) (lf 1062957271447396420) (lf 106115557187765) (lf 106115557187765)) (node (lf 106994141370981130044981282) (lf 6567806592340562624548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490125)) (node (node (lf 31338833174537) (lf 9371900844932887904296) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 882793497290637324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 1062942977796014122) (lf 7449960491) (lf 7449960491)) (lf 734173610880778264))))))
set_option maxRecDepth 524288 in
private def p24282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc23f805b171511fe5da81c1177206bc1348e9f04e207a42ec8bd2884f17e4213836505de06bc5df847f17763ad45ea83011d713ad60d78eb49d732e3c02580fb0396161417542e5835e0b92759c7e30e3d17e60d68bbb03562ed417781af1d662e3c02580fb0396161475c82ea884f109c2fc4eef835e013c2e281c88bf33bbc5ea82ef035e070c02585f9171d3bbe1778e73835e170c0e24427884e2eec5df847f85de06bc17982f5171e2f5402585c3039501761e6805d08fe175c1ff442785de07045dc81af084e2e3c02580fb1ce6072c2c285bf05d62f4477a8ef91dee09a4777824f012a2f2c13c8b8a9df3096477c4ef783de0aec39886d50e4a3bdc77cceb917693bde2fe823e9deb07045dc8bcb07622efa779c7250daa1cc415d4ef18c06181429e4eef976a3bb65dc8eeb84da2f2a772c12f0689078e2cf802b03c6167c01586871d6f04e41a24427884e2ed4759c1af05de3ada37ac047170a00440e08bb9035e09945e18bd106de1bd22fcc301177d11ae0d785c30c9a072c00982e8884f2efc180842717a908f604382570479109e0f782ef03822ee40d785c30396011c5c2808704ae2f2c136823d0e4a1b543988bbf07620aea0e0c1af177e11ac5c7842705de0bcc759830103822eec5da8bd503de0864113864d0356170c5d78bcf0396172c009804703ae0ba45c28365064a2f2c77281d10bf21c8475dc7e50e4d109e5e584271dd608640e08eed1d753b0610c81af052a3bbc0e385810b063b02775c219038206bc0d581ad176a2eec14a8eef038e16042c181e705ae3baa777c00f002207a42c5824e9ddb08640e081af06ca3b3c5da82951dd6092c2c18011038d3b3e1b38ece9dd70a5412641c19d7a2f340d781c50382070a75dcbbf1d760c9c767cecf17753aee235842704323af45e68ebb1d9e2e3c5ea84b90b622eec3258ee90e6e3b9e36a87d50cbd3aee21382190e7306bc2e181c5062e2f0a213c46b171e2efc0d78baf0352109c5ea85c317960cb45e18317038a072c0f782270022004c023804f179e2e142e58ee71dca074439086d70e4e1ce42fc8bb51dd23aec5dd4ee981ea0b3a2fcc087048a17e42fe861f17a13b9613f8ee517693b9e5e68b8506ca075c5dd8367176a09443038bd108ca1104532473d8dba1cf2772c269051a0a2c7574ee3849e18345e94ee186ba3b7e39b8edd8fc61d3a76dcbb50c0e187a213cbaf177e109c76cc32d17953b5e1e5804f0b8a0faa76ac5930c3d3b4e25b84b9179a1dae1e5804f0b8a0fb237ac60704a1109e5d786f5044e2f3c2e581ef03521dac36a871f084d3b4628284cc8ed7169452d46f5977e3af45e685b10ed62f3c2e582011d622efc10081a9084d1b8637086f48ed71dac5dd81af0b720714767c30917853b363f187249d97181c310476b835211ac5c78bbf01ea192c19482d30e6e1b543ea876b1d7a2f342d884b90cbd1dae5df83290352192c2358b8f01ea0b4c39c86d70e4207bc1138bcf084f109c02a8b9f01aa2e2a235c1af009611ac5e885bf0ed6072a764c7211d8f1f9439c4ec5864e2f2a761c1ad04020ca4762446b88d62e140708b9e9d631c7c36a8a5b8f72178a235c613009606bc04e846b176a1dac0e581c31d6616142dc85c50b8608645e68465178611047588bbf175e2eec1948ec314b53b16213800980120b4a761c67d068613843484ec183d23afe00c824e88d7097c235876b862a2f0a235c09d0c26012c5df81af0396070c2c285b90b8a170c10c8bcd17aa11042328a1105ea2eec738867d0d2213841a2446588d614a423242438fbe1daa0ebc64d05d507060258b8f008e2e14016801300220f1c0d785830b0a16842dc85bf0b8607045e78bd117aa110425c83dd0ece1b5438f87250f6a075c5da81ab0bfa021c12f824306ca0e145e141d7849e09a414c8297052a2f4c5c58baf0bf6172402a81a90afe075c325832505d22eea75ec1af009e17140e34ebb8c9a0dbc1754eb39d662e3c75bceb7177d3ae61b78bc29d6f0bcc1808bc317762f541b78eb58b861934175801303953ace02581cb0b0a170c5df8bd505ea2f0c5dd8eb186de03ec1754eaf97162f4c04a8ead8c1a093a3e2c61b0e4a1f8c3e242e585ca0b9c009858503953aae10e8317179e2f542d285c90bc53aa62aa85010ae1188e31185830c4d3a9e0d580550502074a752c7f30e153a8e26b870f0fc21e62750c0530b96074a3bac7d30ee93a7e5d78bb904d62ed274ec5630a1212942b84e9b8ac612bc28084f09d33158c28585729d1b159474646a78c1a190a352c6a70d4a167a74bc1630055109e2e581d48843109c26e84208c17182c304853c8a2314440a845eb8fd61e322f4c5eb0aee17a274ac54d097a05bc749c78f0fc21c12748c7030fd61eb2747c42b088912562b283f9085e12542414e8d87f2121a745c6a30d89127e2b1849f0aae15ba744c6a30ca20baa323c60d04a51916323858b0c893a1e38587f30df13a1628981509d071c4c3d987fa86f305741b441538c2214f204bc09704a20dd429e414b82a613840a5409786e6025c128437786f214ec1bb4e81826205840c74e7f854e07b273ec56102ae39d273dc165031139e61a48389059a0cd273bc2cd060939d61c98091824e05fa046c08d012214f2739c5970b06012c0e54e7181f60ba20ddc1a70375) (q (ReplayFast.packedGroup 6 0x13c23a7c60d0c811cde35187318d0a1b0a003c1b10bba001a393c5970b1601640f44725808a02a2390c5bb0c3d1c7e35d86308e33181c04782508deb1f1438c46e5861a0ae236dc58b0c3d1b5e28784f08dab144c0a7433b8bb2183475f81ec847b06d4327833b047a07aa369c5851da9189e0da86268d2b17fc144808904811a3614d85d504423ae2313c0fb0626075a2d8c5550995114633e84278a1e17d43484273812a09ca1f7c3c708820f72172c7a90edd09ce14b824e847f0f1c25c83da847b006c17641c18b6a17da004c04d098a0472003c06103d500160038273176a001421381c1177206bc00485fd0bfe2f445e985bf047a072c0238451054e3bac505423d801215e45df8bc306122eec76285b080171b943ee4009978608f4003821d179e002c2e48bd3177e09cc5da81ab000a07bc21381c11772002411f8a0b054e2f2c5c583b101123bcc120423f84e62ed40e08eec8013002c2bd8577047a001c10e8bcf04e62ed40d581ef084e0c2418a831717762e3c5ea80f5047e002419282d30e6e1b543dc87d507de17a211fc309177608fc5e542b98d1a137c34a423f847a2efc1398bb5035600140f7842703822ee41d88ecf064e08fc1ae8edd0e49002e1398bb503822ee45e18bcb04da0ae4184800b17750ae611e8007177e07045dc8bcb076209cc5da826d035600140f7842714160764507832717760b941b282b88b6309cc5da81ab084e0c5418b8b8f17aa03d432586f50b61002e11e8007043a2f3c1398bb50356001418a8317171e2f5432585a50b621b5439287b50482002c2bf45b1847a001c10e8bcf0b4a07bc21387b90faa179c1f7c65f08023b4a15ec7df0f7900260038273176a07045dc81af00110ae6779823e839f05a40b3802a801309c41378bd31716176402d8e7e800f08f40f78bbf175e2f2c196842703822ee41d88273176a06ac74f800703a2002438f4007975e15e411e81c1177e09cc74f8bb5035600140f784271772001c0238b85010e09045e5872507620cb4004c6d50e9e0d72003c57b047a070411885b904e63a7c5d78bb5035607bc21381af0396073c5e183091dfe2eec5c7800901ea001c15c41cf977e3b645d7400984e6070474f8baf176a06ac002823d03de109c2bc857b04821c9c39486d70db62efc390873b065200240e742bb8b26190215cc2d31d92073a13cc6d3001909ce0e08bb9177e09cc1d88bca84e72f2c5df823d03de07045dc81af04f21b5438f82b9175e06a4139832d057a07440e785cd00aa3aba15cc2bb0572023c04a84508573001411e81c1177206bc50b83ef03b20ae21f7ca0d03b2285a15dc3ef177e00140e0832717760c241df8a1c857309ec77142798e620aec002823d03de07045dc8095171609e415c42bb8e62001411e81ef03822ee42d8860d17a609ec15d45b18e6208f400281ef03822ee40d7824f04d20aea228c1c101dd0fbe002842714250b460d4832905a1025e2df861e800b2efc0e08bb9000a16fc5e88259176a160c0d78265170a023c1288bcb1df22eec1b285c317aa08f40f78427012e0ec41938ee0800b00145e142bd84d206a419681d1039e173402a8bd3054a2e2a04bc1ad0c963b14168400583822ee40d78eff171e0fbc0018005005a00dc01d81cb170a2f3415e8bd104b2025c5da42bd88ba189a04bc31717aa0c245dd864b177e08f40f7842703822ee40d78b1f1642023c054845b08a2025c307853d06e6092c1348edb057a1cc436a87371d8a0b4a1f7ceff171e07045dc81af07de2f441328259170a2ed4023808f039602a41848bbb01ea0c5c5ea864b035a2efc047823d03de109c0e08bb9035e2c7c59085b109722f3422d8451012e183c306853d17a60dcc12582691db60af439887350daa1b6c39b87bd05a60ca47558bae8b6310dc5e885ab011e08f40f7842703822ee40d78b1f16423bec7808bcd08b6114404b860f0a7a0dcc12582690b620af476dc3af070516c632587330dae1f5c32f43ef9dfe2e3c21381af1db62e1402381cb062e0c245ea8bbb07de189c21b845d179a16c477d8f009e071f5c3f287ba87df12dc25c8bcd079611741f74f01878e16c425c83dc9dff06bc025831503953b6e0e08bb904ae3b6a37ac6d50e6e0b4a11ec42703822ee40d7823d1d7a2f341e38f01038e0714016804700962e145c7825704ca2ed45e88bc30dea181c18b8bbb17aa18942d884b91dfd3c0611e8ebd179a0f1c21381c1177216842df85c317a22f541328259170a2ed45e180471dee023c18a8309171e2eec05484b900763bfe21b8efb07b93bf63f187369dcf14dc2334a118dc21f6a11ec23d1785275e1e583ee8fb3018427847398b9e17da23fc7cf0fb108f639c8bd503822ee40d78b1f14220c545c78bbf047a011c0e38ebd0b722f345e784b904263b444eb423d94220c245dd8315171e1ce45ea8427170a00dc75e8bcd078e16c425c8efb07ba10dc11e844117a216fc765423d970a3af45e6873917aa16c45088315171e12e421383091776192c5da847f1dce28441848bbb035a07045dc8725047a3b3c5e54efb8c961b763b686dd0fb2197a508c4271dde2f3477a85bf17a23bdc5c284650882284277bc1af008e070a2fcc5fd0356021c22085f89deb06bc0e24eb980b607a23e2c7e50e6517e63e2824088ff2ed40e08bb91d3e) (ReplayFast.packedGroup 6 0x172438f45f984be17e23d9c3491ced0fbe2d683ee867706cc19d47a98c06187a0d6c1ad1dd11d961018ea0830315840c046bd836239fa169c1ad05a50b560d682d4859f06b416741d38352074a0e8c1a903a109060d58240848b06ac12243d9878e0f621edc3c707b50f761e383dc88f3157423c44bf895212fa25dc4a90975130625484c0830715840c1417d8ac205f223dc55f0d7911de2ae847a837b157423b41a7834e06f23aec7650eb91e6e3d9879a8e0f1ecc38346d98fbe1b62216c7e508591e9e3f287d68ed31f943b447a58fca1f1a3bec7d30ef91b8e3f086e28e8b1f843a247778fd61dda3bdc7eb0ef51e663f987988eaf1fcc3ab475f8ebe1f423d1c75f0f851dc63af87708ddf1ea437746e98f521ba23a9c7cf0ea51bce3e786f284f31f8c13c47a18fc61f222bfc7b70afd14963d385248f3f1e8c292479d8f4214923cdc7a50a491e663ce85248eef1e7c29244d78f36135a371c79909ad10b63bb842c801b1b8c00646d98db200320eac1a903a93dde093817f8ac205fa7adc4fd0adb156c2b644c78a0615642634f218256062273ac5611ce92ed62b38bb49e3f158c7904f018a263d6a11ec5db04793ae601d8f008d2b06ac34a4273836609ca75ac1b11d711dbe0d9876e83af06d40eb4e8b86223ad2235c31108d53a262b38e8a975306d474446478366191a0e5c1af039507260d781c887cf0f2c1f343ed87960fb2329c4b30ca5071e0d781c6838706bc0e141eb836207aa0f6c1b103d9092e0d9824a8ae7158c2b945718ac615c22b7c5630add07a60d881e883cf06c40f341e583620792267c4af099d132625784c8899b12bc26643e987960fa21f5c3cb07d5120e2b284828aeb158c2ba43ff879a0ffa129c1b304a509360d9824c84a306cc128424f8366093a242c565090912062b28480890f159424344898aca1222360c5670d811b162b386c4800b00145d442eb836a0baa176c1b505d90ba60da82e885cf06d41734e71836a39c278cc12f1d0906362b4818c830f15a40c341898ad206220c5c56903151b1e2b386c68cff19fc78c471983661c62346c1b10d19127e284849e9d0315a4740418f8ad2063a3dec3f9093610920a2c12509fa156c0a28f1f0f793dd62178466976b1a0c5da4f738aca0fe42784f7186020c0c6d34f6f8eb21c32087c14d02a2043c3a54ebf8ad23afa7b6c13706813dae33c86929ed3154c7874f658cb63d923bfc7b30efd3d9e2dc85f6816b02d405d802a9ecb154c7a94f63825639ea7b0c561024605fa7afc54d020a3c3a7aec909020a289a0e2c1af03891d8e24c8460897b12a40828f0f1d2612f2389c7130ec60ee2384c7650e113d2e1a78f4a8e771f7c39d4f5b8cfa1a4a398c5690e613d66053802a9eaf12a425e4e9d833e3a725ddc54d17753d56289868e9ea704245dd4f518cf21a3a7a7c10902e11b7e00687a90dbd3d360918142812315841d580908e6f159c39b4bb18106052a3c9c7b30f252eae5eb8bab03ee2ec23c0c7f30f013abe0d98eae9e67158c0ca8f328a47148c28c8170866f134c2688336898f12bc26347b5895e1ed27a5c2b707220ee27a4c4e109de1a3a7a3c2d717153cae27c8f2a9e8b379421f8c1c9e8704ac2b48191030e05440a680b5021a1d2a397c7d30e5d3d060828170899712bc2654f3f8aa6040c7918f3d9e16050a79dc15d1e450cfe27684eb06810cf619e84ef067d3aa62b48ea89e73158c7994f37810614423a5c07b00ee00aa19ac33506d21d2c3acc7eb0eb13cd625483d309751d263f987489e6714342b94f318c6e3cb2797c3f30f2f1fcc3cb84d69e5b19fc341859e8ff31fe43c3c7d30f0d3cae08281429e530b341bc44cb8226132a793c5d50bed3c9633e868e9e47040c0b841c58b72071273dc5691cf516c625785b08e2b1d9438a4f218aae128c2b8474d8fc21d3278fc7af0dfb1f8437e4ed38cf619dc2cf46c38ace062429d86c29d9f156c0af856d0f561fcc09183a11d9d1c2e769870a9e3b1a8434f859e9e37011408b802101513c66259869f0ca53b462578ed09c670a2471946c98ace1a8c3644f17895e15642654f15895e132a263c3df098d3c4e2d9861e9e2312bc26347b18f661ec2787c15d02e13c360b88f0b8e061bea784c15702462c7c0bf4e879d0e050a783c1230f193c162d985f69df30a741a24eed8c6e18ec2cf4eeb8cca19a42cf4ee3820a2eee2548bba9dc31a4c2da866c9dbb0b5c1bb4ed9859a39021bdc2d706f53b56289814c9da71fcc3d54ecf8e1605fa764c569026e06225d7c513175d3a7e2b18e9e9d8b1ecc38381709d7f058c05a818697a713e42548bd28ec71ecc3b14eaf8c0e093a3f8c7f30fe13ab633e81371d570b5c1a04ea9826e39ea74fc5050aaa15ca5eac15f0d36158409382cd073a0da43ac87eb0e1a05fa3f4c7eb0fd11e362b0838d02be05fa3b9c2c507851046208878d0fd61dca3c7c7e10f1d2f4e25f814317a31e343f586fa979f1a8c5e6c6791797159c3614bbf8f1a1fac3864bbb897e2ee63c787e10e0a05c25dac5cf0d812ebe097814c8c1712bc333860b0b3d2e3e3d987128e071fac3814b8b825e2e1634283409643055c73e8b1f82e2283e38587f30e01282e2b18ea88fbb19e43eac66b0f8b141434747bd89fa15b23dac55907be13223b7c08f05463ab22eec5dd0bb6))) (q (ReplayFast.packedGroup 6 0xbcc6d14e3d9b5a0bdc71e5061891e124c5724043883216dc02183ec9f1313dc7c44f8f8b663e3a049c0f9012600aa816c05b2059417e09b8197031941766198d9104ce38c2168c64b05a10fae02185b708320faa82dc5bf0c41416602380a8a0af18347f850558906190a829c0ed078141466da825b188941068289041184a0974609504184be4102828cc491b72096c705504f819a0394241504d84a200440108118a097009400b80a8a093395c701825f1881411e2df81c6912722044498fa910893eae27a8faaa08b064c0c450438546079a08fc4f5023d125e24b856ea083099c6c14dcd839a0e6c11b8dcca07f0a8c81a503d8df61c0c0b6503b9d2205ca6e4cd8b1b9209646cc5039983637241328d98a06f0a6481ac60d049901fe03f807900553cf612e8c909c7f0d2c0e68d049bf308940e14deb824a369627e8f3c999f333c6d28e1d04aa368a6d2c25904ba36326bfc0210239333e6fc8deb04c635fa64cce3f199e36941808c98999f0bfc17e8cce9c7f38fc66283031b3540ce8198c0f04aa30ba819c25b04ae3632610cc211bd609846bf46bd808a047228dc551014605d20bbc5d90d7905b60b6851b02ed147628e86e2a063012c02784c8a05f163c2ca8642a05b07b434185d90d8140ae2488efa8f6b3c443da8f148ca33c2c7b4464f85ce19443278bca8f6b013408b4435886a00aa281c5030f693a5e1d48134837b011402484c8826b18bc1f9842b037a11ea05ac131016a04c40c6818b026a3a5a796cf2d0d8d02f605b80bd005540a60239000a04f3c74798cbcb1e621b127f7cfef0bc940960b2818a884713842768422817f0ff405f8482826305840988188a0471ba43e04f3d8206151c79e8f3a9d0f041c74350218a6e1b1280fc0c103151d1e08284f902ae1d1a80ec0c103193e7e7cf85732037137c27086c29f3f14b42958f9f17953cbe2ae8f2e8a1314242528574a0331274321501782ae3d8280ac75d09ad3e0e1f98f828f27041c3c94f898a920f4c7c44e878a962f4a3a3c1271d0e3dda182c4bf0e8e0c1261ccc3904b637d2809c52b179540463a38e76a01f13842b95009a01240448078deea02309541308c24a01f096c61950099b2240246c1500d84aa098c705500b84ba38c2804c257182530b612a82611859401e02590058b86072a20dc1231d0e3d82209c41b082613c22e8c5d30ba213c2801c541097d24be27a84f909ee24ba800c5bf03953ffe09281429feb0f4c7ab47938a963fd23a3c7930e8d3ff60ae855302e524164828a269ff70d3479f4ff382063fca482ca1d034624127f6cf0d02811c2e383875a823f1c2c7f5411b823e004c08d49059fda24127fac1250cb63fd27f6cfed145124164848959120a3fea770c7091ed1241608289050cfa15344328867145228ac5168ee1179e287c50d8bcb0d8e05747b4852b0a6e2eec38287030caa1e3c3d682b91eae15b42e783d107a6122c7d18a210b6611827fdc959120a04142a68a29145628b450b8bcf024a286c0ae8f6917761c1438186550dfa1e3c3d681411eae15b47a884090a1e287a171c2e305ae19b27fcc50b1e493fde3cc87009f1713dc7c5400d8ee200327efc37f0cfa3f7c16b8691067a0c8418f804b0b7208740e34ff5869a2f4a7f9c34d02853fc6047824e9fdf1e8c0064fed8d9628aa770c67917961a7c287886510ce3b827f5c5410ad93b863428fe71dc23d427f4c63d0d8d3f9e33e8fe59ea21a4c5e586c70cd2173c78e4fe383b2076c19e82e100553f865e586c71ea21a4c350869f0b9e16d42cf4fdf89c2137c7554fdd82be0e840c04fdb808e072a7ecc5f50d253e8e78e8bca944b057c7d149059fb2241427e8a249fb313e427a89069faf18e431a859e9fab055c0484fd382ae05fa7e8c3ff09e13e2625d8f8908993f3e2a48e8f1f1212ea7e6c7990ef13f2e34d879887cf17041f34fc9825e05427e3c15702e13f1621587989f8713bc0a64fc18b820fb27dfc3f31e113ef605f802a8d7b016c35e4fbb8e1615b27dcc08102953ede04081509f6b17cc2cf4fb38b8a275a7d8c4ef02a13ebe09581509f573eac25f4fad9eae3eae2f587ad0ad93ea61ce815f1eed3e9e30086209f4b155c74c441187a615242088f569f470e947b04fa180920faa7cfc4ef03113e762a581070cb612fa5c2c13717093e6e29b84689f331a143604f978036045a329c6a317950b6e34082db0ca5112e290844a9f2b18f42424f9387f2120a23cc3f308f13e4602183e89f1f16ec3484f8d886214f23fcc12302ae05f23dec0850a1e17d43de41bd8ff206f27c5c3d31eae110c7c4c77d0f213e1e1e98d629f0b195430986b08deb142c2ba41bb83761bd415f4f838f2e1e2a5e8c551020a3cac1e98bd09f031b7c2bf4f7f8d0a2f2a7bec5090add3dee2db83ea9d6f07641a241db83b63ada7bcc5550a0215ba7a9c60d04a13c8e02785c503953c2621581bc9df7151c7ad4ee985ae0cf2771cf111e2a04541f54ecf89d61a4a750c04d07d53a56217848297a32f447ab4e7f8aae15ba3f9c5f508411fae2db83e68fcb19f4348414586a605123f1c03f008613223f0c3e51e211f7e02584cc8faf110c0de87810ef1182e331860a821f141c08747d38a9a3d4a3e8c5611e111f3e2a68ee28f930bd477d47c789523a523e1c4fd1d9d1ede2a98f228e3f) (q (ReplayFast.packedGroup 6 0x18b62828f16828b01a40a2457f8cae19642bf40ad815a18b47c05123818a126421784848de71bcc3b651218ed21eea741ce8303053ec626f8fb0a23f041425f511d802a009c08b511b811a02a221cc43900e5446637e8f4ca22f1244568511584ba3462849c04d2125133e1c984ce8ebf17141f647238ebe1c8a889c491023d2a0e1cc8a82a223055c081841aa21f3a943c64377836a06cc1bb510d82023da22dec5bd0b763c42885cf0b1e9944262318467220f16f430f51058f1612ea74ac4991d29440e0938796a2032b9c2488b00a1ff184c856825f04ca37b287ec4a107be118a87dcf6f06d543e62a880a302e5133e1cb8a3287cb0f94267479b8f361d6a87bc42f0932119a87ac619142d43ce127837c9f7f12347df50f183b243be3428344a1db3bf40d650eb824605f2874c39314fd42d6581863d14a1126e752812702be0e747de8183085242d21fcc6850d9101d61fc849b00e9311672d8441188916c628085b0a1cf07647744a0b893a282a872c42b00e50ad652882b51451438e1cb8393146943860ec82c305513a3624d8e8c8f3f1e1c3cf4f0988561e043cc84d51e11437e6d38e3905ee33425aec58116b937a62c783cd0b2a0f3c6f44681868a0cf434082eaa1bb10ac1f990db8dc61e7286cc0fb05d5145e0f281e700be1772226c09904a5111e223851708993dee20a8f7aa1af186451650d389be13841a04d4ba1a6352a86ac5c3210d434e648813f174504ce19e834502660baa868c69b0d322b12867c2f11999433634286c6a197136c29e4fcb8b7616f42674fbd8ac23f2a05cc0b91f7943263a28306a18f170c0e450c5818a1212854c39d2151430e1d0907ea183030c0c550bf82fa42d60558488a0ef078478e4e43846e0daa541c393071a2a0a4d4d077135226ca71bce571c160d9c7214e19879a12c42784df5853a1b026e4cdc91bea098c12a8e189beb38dc12e8df49f87137c7e14e2d836a06c41a14e2b825e42d40a849d79c5638b421d8e3093530e344d44075884a107c2db89d680e712a42a48776800301cc00080749f97057c7e550bb825e3eda75bc685025e3ada807c85310aa00aa805c18b031a14b48074f9389363e4a2b8c137031914e624e857109ba13842418539030d3fd62a48ff493530e241c789a89d0f196c7434ff3824a3fca208c4f708210b4617a82d09f5715047d54b6d86022db27e3c255201510b62a38fc687930f2421650b98ace42e2849c5c12125410e2ec9042892f155c24b50458256411282cc08f20b137e60208df8a12b065c80e4f9d8a163d421f7c4f91f3900e601c83ee86770a8c19d4fad89ea15047d65061825642ea803c50121293e7e0cd8f9e86370c6c80342dd85ba19fa21ac12f20c10ff6243848507fa10d285ec1a11d3d42ee0c98e7a9d7f1a1475547d788561f5a3a5c1910256054475f874aa17312c41e685130cf213c285bc4fd09f2230285ac4df068535ee46e88bb0c32219a66bc5010aaa3c425ebc3cf0b2a0f342c7849d19ae120a5d5cbd71756080c1078d7aa16719e48354cd7818a19042404ca79932335c1788ca69bd319042444dc5844a071a5ebcbd71bd207d46e2442388461442828d0511c0d42c68578dff04c637b2857c25504ba3892850c56709620f3434290a0a15b30c461f8259184540ee2a0903b1fd542ae1139088a153057c08f50a782ba1f3a852c5050991428e28984b1079a19f4850c12f09e13a4677d8e911e75047e08f817ea13f04dc1a2509d82121534590509b8a263d4284ccfa70c3a180c36050978e061fa429186b0a12b15542645093898a0fb27dac5ef1f691f3e27c87ce96df173c304859e965b142c33c8fe08af30254306857884ef09dc5b08b6f05122cb238cc719055d42462e1868ea11f175410c85b9038e003c0f44b7d85122df2757c6bb14a91d960478eae835306a43b2508d8b16093a845c1b304a216540155047808e411a844c5b9210f011c0e3406380c600aa842cb6904ca2dda841c5d503cd420632582d4a0ff057c7b0507b8b7208a402081c696bf17dc5aec58b0c412d5658b86cf16212d161a98746963b22bc36588a68bf316b42fc42418bfa090258dc5d903cd14c602d81e486f714c4297837a96332d5458c8b1d16d207cc1058b1a96332d540f78b4b169e07e41088b4520f62c6258ec1ef03e208141038b5f20f62c7258dc1ef16aa2d7483d8b1aa0fb01640f4456580b2079213bc2770ac941ee02c90798baa07a25b2c05100dd2cc6741847a96572cc4595829116c92cc61438285166141de1cc8395071e267a83ac5d903d12d6e02981d48acb2d941378b3084ef15942b4826904e209dc13e8b5b1656016c04580c6a0e301541479070a0e72b7c56e86cb15b141c62e681d2a0df02543234feb89ea3faa836c5e50f461c8a5bac5d91d692d565aa8b7516d208245a7506b8a261a4a5b6c2fd1b792d565aa8b6d041a2d2a5aac20504262d52834c0950542093a30dc06100b6120a139c60704e5105e20b8ed68af30a9412745778aee15e430d506780de41963b886eaa0c71a6c1ce855302ae3ddc38687030eb21fa40b9836b04be1ac245cc50d033e3c7a45bc8b9116e00aa830c50d0342053280fc197203d06160c283c29b434184570849115e1332e17e82f31b1932866508ccb05fa3682650c2f105e6328271ece3d05fa) (ReplayFast.packedGroup 6 0x222601b9139154d00de01b888901262a2a444c889235e2a82445c5b50ba217da444c037110f04ac0ca8f390a5a062201bc9611116221c4d28889154222345458bcf14fe22e40cf8a930aa22a9434d86f51d323a7c284848b093a14ac54d8a8f152e1b1425483f3006e0f4c31486190fad22364448aa112c226940d08aa5217a3ce48be8a9b0aae2a4c4468a5d021246945e78a7ea34b12a44b085530a1212745478a97234a3fd2446c8891542068479c8557152642f454d84a922fa122c4b08aa50aa626940ab8561111a29fc34d8509093a285c5478a9701463f361e9842b1f9a3a3a446c37f078122264d28679236628dc4b081570ace222444691b50d8214ac34b85370d461a7c3508aa514fe0e84859909b1f6a17b432a8a8f09f646dc8c985f71fa6048429985130ba146de4b085470e1a3a9438187e90f5605cc358856d013a184c21f848b08ce2a4a8dac889111a42cc8c98fa38b9e3e8a8d9c889111a46c62898f0ea35f1b4455251ad8da22a2a8d5c6630cce3bb28d4c081029d469e06090249edf3dbc3c651a588563ef43c551a38a1e1a4a8d0c5b70d15467e3658aa6a2731b2c55250e98a9a43a489f5013979e2a9a758c3a30c5e1a7423d44258a1e10923e9c67920263a623c3c1b503620cf22d3c5a70fa5147675881d287bf15641ef846086c30bd41b044778e221e1c387856107e602c428e8476933f19f42898f010d1e16d489c410d8252043476a4995a0122872208cfc31f6204040328410932704ac0c344cf899e26544cf838b132526561c48391132943a61c690e8a33b1dc4375806c899f0e342674a33946633a285dc25f1af91b6e2c086da9467344c12d8bf48fab0d9c13f83331465147e33e87d48a2b04947f981030df21bec3cb87030a3e14540b8500d8a1a067c85d4fc78e6e451c81a86c08daf17dc33e86d69b07360c8068fc71bdd360e6c88db904b2360a82fc0c320bd466e0ff8b9ca333082c0ff8d769ee337840f98db49ca333447b88e509b3b466417a82ff1b3946666d382f91c71465e11381c4a32b143c2fb51418d0a45045c55193a0d616d484d5191825e053c1a28077010645228c7c1571eca3d3c887c4d3221e1c027a7c54d1e9d3d8e0c88f6280bb144c33c812b0ad2065479c85270a5614b427886c500ba061a76fc5131fb10d861b08edf22d946363a987be8b4b00c42d2840b09720f6c8c5d1210bcd44f60cd818a9eef19f41a04f6b8c32289a78ccbaf1e3200fc08e42e38cfa04bc1a085131e4a3c042da82e28c4f0eac26a44358146186462444138742430c7b78eaa80af015c0c642238a2604bc33e85631ff2068421a8a1122fa41ac78c86270a4e104c2da85d10686088c2fb4f0f8d8e3d445e586930c7616d478e4eab82ba390a3c6c69b1c850de634d83788dbf3e342cf46958cfa3aaa079c06103d1027e2858f6a806f0e34215855102ae15843cc85250eee1c0438a875d0f0605cc787913d0f1a0dac7df8037013e03cc05786950dbe1cb2389c3490e263dda8c4c669230f16cc15c5185826e03040c751838cf21b1a8c0c5b707d945fe21d840907b145f628685748dbb12e436e823ea2eb11c48ba517b98aa33c41428ce6a2f31ab432e51779a9e0d9c68c517595a22c0c3678b06a2e71b445145171800e07ac02f84f09c8b2f743308bf69b7b391464e8dbd05f63672722ce45198e0be466e4e4586060bdc722516f81ea042a8b6c64b05a545ae05986ef0e5945a61948d44a2cf14ec0c7516587321f427ffc3511ffd458e0cc85089efb12947be5161833e3ce28afc78b1fe91e7e0ae869b0f3d28460d08f388a73127429c466181ea12e4325810b14221982379c10b0de60f728aec3131ce1456e0d781b104592be62a8855315f1025604a8252976306745d85065846608bc02c81ec9a8b3acc77e8b5b0af60b4a361c5a70816000483283d8829b351468b83671a6d024e0c9812b0cf21b0a02bc51302a2053402b803f0125456602091578b720722687c62f1a1d455604a824a8307057c093839d030544ce2d185cb081a179282ed05d2265132e28384ca8c1f183c12851539c8a36f41788e50a2a3152c89f4fe18d0a14147f0514fa14a19b28a6c05504ea074a6d5cd8f1b5607f46ba514b99360bec6d7505da29641741308c48a297099c1318c32a26736e4899905ca29317747e851478c1e093226ac1030fa103e607c8116896712bc259866c88e7135423987768a73030c29c81990a5214b424184ed030d451609581950319164e009801106de09442c982ea9e8700bc2d184410fa7102c1ec474b82ba1f4a0b0cf4302c21d2a308c611049d450e0ce90baa2832ea45e5413982720d0289fc1050fa144f60af838d030142fe09084ed217d21f643e913b825e19f47164a838d0a3fa22f6c5f10bda3c723f0c6670a0a1f824d4ca83135114e60cc8538a00713d48014ff589ee3fd2226c6110899425e2a99096826b123409a4e978ce63a5a7fdc1251ff52f4627c8bd0a20f441c23151398c9a19b2767c4dd1d9d44de2458faaa24f449c4a451358bb2190a899c265182544c67da8232a25f16ec33643e5a00a0f940e5512d85c20d02123c63d2245026e123809aa2572b7c3658adca25329d43658a72a24f1b2c4a25125928a1b2c4a35117960e1b2c5824f17a22e2b2232cc49901dd195e545835313e5)))) (q (q (ReplayFast.packedGroup 6 0x32041f28a9b17e63d0c1ed8e731a4a116e6408b951a2e052c09f830112250f6e18b8d2509720f6a1f2cebd1a3a16b402390d50386349425c823f1a320f6e1848d150f92345a005c039172a00cc673861314fe344c52e80471a32002c8448ebd0386348468e8315081608546408d17029604fc47b400b8066339c3098a7f14ba011c68c8a8f1a4a16ac01c8b9503de002c77f83150b7217146908d1d08162a4c1b0c03508160f6c2d384b7086e04740108724801700cc673861314fe29740238d19151e34942d58039172a320401883611a3a3b5c3af845b096e0f9417783091a2a345c07a864b027e042c37b800b0cbd0d860f7803319ce184c53f8a5d008e34645478d250b5612e41b087710dd6345c09f87c90002345420583091a4216e47ed4361806200cc673861314fe29740238d19151e34942d5823f1d72102c30c8d210b72072c68b82ef061204fc3308d14807300cc673861320f634842d1803914fe344c52e8d1906c207bc10d8cff0b96178c3dc8eb3229a032462c436180822a3c6928a7f14ba41ec6908ebd038634741778309062a3454640864b00761b7420380df1a3d00e60198ce720f634842d186131bf216842e185c51a4a347406e8a9b17e60c2418a80388067098c12e8d1304ce2fcc01980dd172906de1948360834f0a740f4403384ba099c5f982631a2616bc30981b70066069c5ad8aa10416039468f84090e2d1c6e1108f268e2f03340728c591a3e0144833917e834f184c12e8bfb0e3a069c742813f1a2d144607a9080834f184c6e2825d04ce2fcc5fd871d009200cc03285af036e35a40d387170e3611fc5508ba31a4a0c642884ba39dfa04f46b6830b1a2a2e8c25b811901e245b41938d1a9adb04f408d8117096e03ec68a8ba38c96197a38ec25d04ce2fcc019806504c6344c2d786131746320438e8d6985de14446b682ff1a2d144602484c52126047408d81290a212e8e12e826717e6098c68985af1ad20bbc5d14d6980661c7638e81a697f7082c68b471d8e3a1ba40358051019a31625d1c1b7154204fc17e810100ca052c48b4b5b9dc233ca550cced04ba345a016ce730636170c8028fdb03de00b4027804117f629fc5d1919704323d5c6918c911ac62a846b48d4b1a1a06ac04383c70b96014c03886e71d6609e45ad80f5064a11ac69f4f5784be320468e8d211a2e33fc2058f43027e014c79ec7710dd601c25fdc1ef17ba29746028bff1702465c10c85ad18062fc45fc840b0b96014c09f80710dd61e8c2f24a9b95362fea6b6cd2504ba35b2770cd6304ba3472742cf3d1901371688a8d568a3b172c28e4da5896e197a01ccc811a2a345c25c87c900712e8e5d1825f172916860208dc4805f3bfc18a85a10b7e465c017804b038607bc10c8aa504be35a45508d0d0b96014c2f38aa78f821ba40374aa59a46348468e8cff1e86102c2e5918a954335a42058d629537355c12f8d18952f2a5c5f9825517dd2a5e130825719cd2a4e89085e8951f0c5c8024a7f94fe099412f8d1294ff348c12b8d3294bb2fd4602825917e528de0408e8493d306642b849a59d7a13324b0c1991d512476287867d1fb11fbe1e1868d05711e063c08ff48f7b3b2429d87308ae303042b8474787260d443a347858a9a04141c687d08e9b19f42898f0103821a3a1efc5330d890cde3c187850bd61d3419b84be82ab04147ab4037954a0f7c55091ad154a055454d87bd0caa258401b891d020a0f7c55086cb22722a9c53f86791ea23da428787010e0a1c0c5478ea50f1e1eb47fa8efb1526124451b8a968f7b2a940aa8a9b12c200dc48e810509f20f7c5508553097e44e43ca8ee114fd0f7e1ef85571526258401b891d02aa2a6c0828aa50aa61ef428486f5151e122c24e8a97085643d47c547818f161e047df47bd92c200dc48e81551536041455285530346066454589a521d24594809450183463a621efcf7d151e055454d8aa5006e24744b0850b0ae615bc0d1819909462a2c4d28a93024645441d98bd082ab2a9401b891d12c205542aa8f7d1ef23a7c54784a30346066427f8a8b134a1b340918157154e19e41ef8a5d06ae3cfa1efc5550a0219ac66b91a11dc5055655281550a561fbc5504155806e24744b08aa1095e2a942a9815515261b2c1ef8aa714ba141489c867914fe3a44249848f151e2a5c3de8f7313d204841ac8da482ab2a8455281550a6e1fbe3658bcd154d0556552815507bf2a8436587dd154d05565528037123a258452e8103154212bc2a983df09163bec74887ad14fe1c0c3db842d02aa26942b4853d0d46467a1efca5d006e24744b08aa10aa61b443658a8b154e2f3c33c8a7f1d223cec34d87010e123a943f78a37152e124454784c71f0a0f7a51bc037123a091c51b90c3134a065c5e580c30a76062a88fc54d223d46be335862c82df1534082816e884b17d421251a58a16066c2ba44278cf2109a89ccbcf233d3fde7bd82b89e7318bc23d488d8abe1534254815d1ebe1a747fb4037911a00dc79c8aa682c3144c0b05061833e45f27e6c7150952149279cc6cd1549104615c8f550bbe1042446c889154222e45498961142e028c4448aa111722a4c01b8aa715162a9434c89610aa60684286888d0abe42f42ba85091536122c24e8a8f09523f3454b44cb8cd6132a446c96102ae05744d2906114fd) (q (ReplayFast.packedGroup 6 0x69c005825f04b200cc045802d19d22fd40238ef7151e0bbc18a8d350076320a016c02d01ba0ce40d3808b005a3bdc184831505de43540a68b9b005e2e920a6c339034e022c0168ef7062a0bbc86a800b07b209a40a682e507c905360458339005a43540d38ef705de0c54184842107b605346b08d41064e35320a6c08b067200b486a81a71dee0bbc18a8309084216b4017823f029a34dc3b38efd0a211086649802f190d0f6e0458339005a43540d38ef705de0c5406683db00a2002c04483d9053a00d418485ad078e06ac2108d411a9a35bc07a82170b923fba210c339034e022c0168ef706120c5417785ad005e08fc0a68d3721da1d9a016c00b034e022c19c83d904d216b412f85fd0c26169401681c31bf230240258b8117ba08fc3b38eb30f4206a45f8829d17fa1c7c60343d984be0f6421085a5038637e477a800f170216040f48bf105cb080c17245a585de0c5418b8bdd00763022210d0d50bbe0ae21ecc5df04be0f6486a82b8805f00ec5c68c850c9600ba1f2cc7f007634421edcc5f007631421eccbfd04fe0a1c1428bf1180e2dd45ec43398116002c12f803317de0f6c67280cd0b4a45ec1f285df07b207a42ec833887b30f4402c80e519ea108421d8a44867333c419c83d887cb0ce4134829d19e20f6667d83d9087616ba1ecc5ad07b217f41f287668b4b10dc005803304be2fbc0668c5501ba2e4401a80510b4e1dc4375806f042e33b222dd17b06ca09121f2c7a10e3d0f6e01985cb07b6116c5c8820307c9116e019800b04be19721edc0330016097c5f78339806a116a045c00b04be00cc045803507b60ce42bdcbef08b703745c8433987b61e9c2e581ef0b5a097c12c82250672116a1edc1ef0b5a097c12c8ce9172e086c38b8d010b960ce68368ea68117069c005825f04b200cc1ed857b0b96022c6748bf51a02011c10d8a8f1a522e5c69a802f05de0c0417a8fdb1906349c2c280fb1ce20ce408e81170a0e0542045c3db0b9615ec0d3800b04be00cc38e87a7011608646828bf1008e2a3c688802f05de0c0417a8fdb18fe340c2c280fb1ce2047408b85071f91022e019800b04b2097c0d383db0116172c3d38051011215ec0f785ad03562fbc55085a50bcb45fc2d7c0e519e916961e387670ee209e437580f100e204f409f8c7d008a045c1778319005e33f2045c08b0dba172c47a408b8b9615ec6748bf518b61c5c68081af008e022c02d845b151e34a469a802f05de0c0417a8fdb1906349c2c380fb00550f6e0f781a70b5a002c12f825900660f6c2f28ce917ea1c5c023845b151e34d42d285e719061eec18a85ae8bcb0f6c2f2800b04be1f2447ac21917e2033462b47c980660f6c005825f0dbb2fbc0668c5487b707bc36e800b00663a9c1ed87c10dd21f245b287a68f9307bc0058259006633a4680821b16ca2e5a1edc1ef07b51e9e38e8b9304322e4238ec21f044a339236ec5ad20d917960f785e505ca002c12f82590066116c36e871797ea032462d45e583de16b4005825f04b200cc14083e508b617943dd876907b210ec36e8bf50def037c69746dd844a197606e8bee88b72e5c5c080cd170d0f960298aa707b716b42f241a780160964019861319de2a6c69581a703de08941138219173a355468382e50502033462e42e58b96102c2d6906d0351069e309803319de2a6c023800b04b234ac0e1908921aa35540d38c891ab60bbc1ed803b807616b411f86dd05ca15ec3e085e0834f096469590d51ab6011c0e38581211235540e182ef061e350c69c81a707b7102c06e8b9c834f192c12c8d2b0b5a00bc5ce83db0bd2178410085c91a0e356402c81a687b7192c2d683618f761e9c8bc402f8b5a00d410b8a9307b2186432e8f030bd1002e68b802f1a3a16b400584010066339c309836107ca349468c83db03863bd402580410b7232045ca84231a420c0410b813f11e90f9601685c307b6071c0238a9a86c334640f7802f1a3a16b400584010066339c30983db06c200b48cb8df9043234946908b9519fe172c55285e70b4a2fcc3dd8c81008e16ba1b0c03319ce00bc68e85ad001610041ed81ef0c2629fc52e8047151e34947ed85b91a4217a43dd8769047e32041b08085172908fe01d823e87b70f6c18a803b190100be00584010066339c2e2804f1d7a072c0f782ef1a2e00bc5ca907b0436348467f85a30b96179468c87b9151e0c247598efd1a4a34543258ec2805f345c0198ce70b8a3af40f7800b080200bc67f821d1a4234642f48eff0f823204374813f000100be0198ce7009e17140e582ef1d7a07bc005840100a600bc6408031027e01c437380391a2a0c2468c403981ea45a2017c03319ce171437b400b8066339c01c8b9500160f940f7821919fe345c0178d1d0b8a116c37bceff1a31116e02785c50396116c1f6862d1dad116e177804f0b8a0fb425b90930622320468a8031027e03d48b791690de100be005803319ce0f941138d21043233fc2e580390b4607bc3098d19172a102c01a83d107b600b4692845b009600bc2f38bf30f7616be3b4836087b70c5418b8c811a4a0f6c11f43e5801600cc67386131d7a34742d683e51a4216e48cb9089038e2a6c5f9804b062e11046408d2507b63ae21f2c03319ce0f9402581c3062a34621f2c039172a00cc6738ebd1a3a102c01a85ad0c26) (ReplayFast.packedGroup 6 0x3c742da8f51032e406a0d4c6790d261414482901b131d012651481d5009206a448485450f0e2f3c5068a1b10ce0e847f082e5144d06a60bc8a290a8a19e40ea8049071206a43e28334871328341d38a1683532f3c0ea8909035241fc50d41a983aa28a4484865502f22f3c0d4870d0bd613f4513911f12b10d8e43388650b6a06b21b0c66b022d06a633581a88673007c014813b1c310cd64848a27131e0b9689f895885ab196c08383ef069a4042169c5050d250b4633c850f0bda1a4a167cddb0412373a13cc4f7097d08fe8cc8bac82f70c940e6834b059a05ec6ea41d590ce21940e8d0b30cf2464c0d641b78942119a0d6c6791f46460a024c0490cf2144c43288671e1d06ae33c91b0809306ac0248a1d0f0e433434288671fc23c3c48284e11df20f0a0d5ca290da2242450b886510ce19e45e781251e1e3fa450d850f0a0a288c50f8905144e124480d90a9131d06a65098a1714362f544c741a79ba231b41408dee82f7159c58d83df0a2d053602683e88217154c26a40f5971e3ea2078c18d031613bc29d8bca8117055c7b2407182ae3cfa037c1971d9101b62a6913e80d70e2476c405182ae048c79f4049a2e628aa01dc157083500ce2688334805f150c2b6400d8c021c82005ca4314a200163688a52800700cc005825904be00146778ce900062fbc2fe80cd01ca0e141c38c55035a33d4044872d19e240948bd86ef17de2cd459b80dd058a2e444cb8a5312b601440bd86ab0d5e05cc059870108da1e62001c0330016097c0028bef001a33cc0248aa104b233a467780e519ea03740668b9118aa00bc001803986ca0e0a018c5b71f41000e04480510bfa00e467e808b01e233ec001803b00621b9c766824504d20a040388ce4807707fc01d829d19c900c6001806b00de04fc0368c7d19ca0c2c1688cea80070bbc001803118fa0c2c8408cea81e30224144847122d60912038c03b00da01c40378cf70dd61e8c2f4408b811217f43a0873d0f461cac12282690502339401d806d00e217a467b407184420b22036c401081a33dc2db871a807707bc16440398112014417781ab061a0c646758c7d01ea04fc01880390e5209141348289050233ec672803b0e7e1ba4370806b00da042c10b8401096e460467b403b80a20b3c16a83250afa2c6c07881ef0dce01aa01cc73b0db215f416a402f858a0dfc678917b147a294c1b386ad19d60c3467e402d853a41d2002c00d0016097c12c802f000a34b45ff8047151e42ac15c4005805e002c12f8259006617140278ebd1dfe072c54781ef05de0c240028bf51a5234d46418d270b56192c07a802d1a5e00ec6988229043a2e5c680813f006200e402986e70de201c40858401096e1d7a01dc0f50c9616ac0f7803b172e086c68085cb0652178c1698ec70f7500ee206813f0bd21ee43df8efd0ea614441b183651db500b602785c503960bbc75e81ef08ae3b5c7d98417080212dc5cb865f027e000437487da800b013c2e281cb06123af40f78a8f1dfe097c2d08219005a00140728b8117f230245ee8bf700762fc2002cd471a76359c0028c8d00763422016cebd0432089c2e285a1009e072c18481ef151e3bfc0168c8f1ad634f45d08d491a1600ee09f80f5036d00b675e82190b8a168402781cb06120bbc0f78a8f1dfe168c01687a71a22340c20685e90c960d82016c5a303de172c0168b9b171a2e6401d8a5a805b172c206805322661ee43e08eb31dfa1ba40d481d5046e00b41948c870a223532016cd37005a3212017c00d001609643098a9b1aa234ac6a185c51d7a16847ed81ef044e08645ce8d551a0e172c02980e51aa6103489987b90f823acc37481d5065234e41878c89005b04fc0188070801b022c016800b04be0964019802f19d22fbc5508cf7001a31f409f814d19ca1a3462a85af00a200d42d68409233a45fa0a6cc7d027e097c5f7825919d200d42d6805303fe039467a84091e7a45fa006c033005e002c12f8bef04b233a404581a7029a0c2c18c8cfd05de0964674825f17de033462a8051001a33ac3258045006a16b40728cf5081245fc3b6877108fe1bac036813d1b4a04620a6c0cd0bfa05343b38ecd035b3154044845b0709053601a85ad0bc903c60d5808900a209e2006c0350b5a0f1c0d580f1019a039462a8cf501120144006917e805f022c01a8065005a069c2d6800b04be09640a68d31180635240238a8f1ad600bc77f83150b0a3bdc0f782191a1606b469e82f50652074408d8f1b022e12dc21b80f107ba35143b341d19a16352469e83291ad60bd403283d1084638ac52c840901ca35920d6c0fb1ce2045c7d88ee4805f011c5478d6b1a9200d403283d1191e052c09f8301097206b469e8309005d06b625c85ad035905360458035034e16b4005825f04b2184c2dc8eff03a229745fc8bdd232e04fc1778317061230245fb84b91c8a03d40a641d18b723bfc01a85ad008e42247ed8a8f044e0bbc1848d29190634d4693813f097206b607a8661029b1864379408b805a002c12f8259011605345cb8b8121562e820a6d07b1a620374601408b8066002c12c825f0af633a201dcefd1d6607bc3d385cb0652074411b81ac805f3b4448a402d805a101c205800b04be00bc01d8b8101d6300201dc0dd01ca2e7a017c02d080e102c005825f04b22fd437b8b96805b))) (q (q (ReplayFast.packedGroup 6 0xc4c45f88d506ca16542c78143020a0bb40cb852581e2460c060864285db19e42b383391126143c75288b30f5640aa0a1c40702420c4c29288bf002e00a408c88d5216e0d942cc82ed02ba050c642819702e21c0475286e11125050e20381210626005c0148119216e0d9437481431ed2232a0a1c881024a1c043828ea50dfa224c0a18197064e322a374c4070a4a22fc46a90b702ba1b865dd81710caa1c0c7a887ad0a1e3bec24888b48c9319e42cc85870dc20d02266c34d059a3312264c67907961414264448f8dd2326417a82f922951086203848f163a1ca42108649080e21244358473832e1dca210c76d080e22fc3b880370e52149446c867302460e940af869d0aba28945ea870d0e2a21c438187fd08f611cc26690b708422302266c3cb0a0a19ac418910d09991dc632487710ee621ba3b8c76d0c9221bc1628a250e1a1d6433e83a502be1a7435983cb079a163c2c3836b06d208d41658341067a13840ec86930ee20abc06880d7083e17da3b8c5950b1e18fa3b6c121080e205c365881e8ae3065c2b846498d66163c2ca82690c92009445f862f0746007c3b680c718f616541b2802504d2094c0588e11046e20f23b6c62f0746065c6af476791aa1d7e39488e0863b0f2c2cc8587063a453a3a9d041009113265e5852b09911abe3578d931b0a095c60a44e789ce1a3a379cd9d22a50c4e24788aa8243123c1b288ab0de604840f583128e573eec7e94313833a144c2cc80290b1e161c01b812f0cfa2ebc1a08f3705d60c4c2fb869083d7144c8a1888882431bcc24788ab033a144c0f581a90bca3ee40908851020220d41ce817e83d70f0c192858f003e07ac1b28595004a0b1442d825310de373443347298d962372379c40711a9149629288310aa62362292c5450a8e20e2203c48f115614943958525142214b48228563214622fc2ae842b0de6101c394883502ba01cc38688511f5200da379d0bd11911496285848f117e1bcc45583610ea6149442291a51f3e066c36c848b0e52233474c88810a5a458c80f88b31d2e21a2292c48f1156068c3a98549095222fc379881b0856157400b8029004a007c37a85251042403c0ae81050d361e743c78ff5094a210a292c8bf091e22ac3a9881b106a3e7c3948549095210ac2ae815d0a4a1c24082815d0a3601223a9c48f1156142c0d18f1f11751bce24788bf0de622ac1b081790a0214ac3af87670e521d4c40f47678d36206c3a9c75311c11d7e28585630cf23dfc19c47538856057c2ae8a250e1a01cc464474986c2228a379c48f002e165401480250b0e007c3a08811117a1bcc74f81191056187445b810507d21ab464847418a16169a39fc5570a011bce0d188a0891f2374247881b0e3a158c85180370e3a1bcc42888bf0e561a6c0af855d08561cfc039870d1ce91cfe464873d8aaa458239dc54f09520f4c27b8fbd0ef21e2c22186ad09751bce247881b0de62384396c6cd11b91cae45c88ba8e531a7434d88e28bcb06442f246f3825642e2247c48f0de61c7646a86d111b91bce09e850b0db20d8438e88c9106a1bcc01b471d8a161b6438bc125006d123e428848f0da2235409e836111921e1441a448f827a2154247836110721e14465448f9e0e3a943d5838d024622fc46c84fd005e22f441c87850a8e05fc46584d5020246bc43b402f891e00ba37bc6f10f9d1bce1a882e48de319547ce43618796005c014900706c2335a375c1571e1a3d322bec66b0a0e15f2374cc99194e0bcc17b8dae8dcf08a48ac46e18cda3d2236ecdc519dd1b6633e8569026e3862297c5330a5e13c2357c6af04c2096c6f846af986a095461346878a8e3a42330c38d1589197e81891568cbb0a6c75a464d9de23c4a29ac53514a1106e2ae842b0f32106a325c6550821184e6188c1104aa308a2fec77d0889179e0828103145d14d652986cb14a90ac671e8cd482c7065c2b480c1234e407c84a82c5056214d40b184e109de45c42c585d904a20aba158c1970182469c80f82c505520ac40b18f528bcb04ac51b45df85820f0a2e5c1f31c4516be34282d1179515f608984cc8af7044c8d7441b8ef21122024c0490af504d633983a90269012620d857d0092142c20d91a50336122c2b9852d0aae3b245158699144200dc29c9163203e288c50f8e97141915ee2bd898e8b5719547e7457b8af601242858a210b4f155c251856e8af7106c2af80490af628744ac81570aa214040d185a70aaa1bd4284848b093a28ac34c8a27143e288c25483d309ee104421587990caa44122d3c9590aa2106c2af80490a02068c2aa86f50a1212745158699144e3d7450f8a230952169a2bdc57b0835169e215879922bd16961ab81071e9915f650e857b8d9a28aa2a1c54d020a45920a6c14d1f22052a288c4df0d8112fe2ab8a1088ff068c1e1445b893a418222bd0312009108e2a68f40884312a426b441b86c628b220bc7d922910d8e0248f9d0a1619e41b18692880f06843e943e982ae1f3a1f2c29722a905fe0ab842d141e05fa0a9c15306f909e62a5827887bb19348ae43db862e39ca024c049145228ac3658a2c87b33c2c0a043c78e9239e21c4c34d1bd50cd62c6868705d60d02024c04914550b967af8f0b1e55075601a85a6835306747db404983aa19e451486d1143a01240d4898f1796460c2e7886510ce) (ReplayFast.packedGroup 6 0x45c852414982921a7c351852b03120acc74c91831f3a199c15b8195099e210441f8eec856f06241598f9d006e0e4435183611132460c35191ab14790ace03586a3063906260a481890d4626ba0c4c0370a7614ac15b818902563a6403586a305660baa15bc06b0d460adc18ec6d1157d0bae3688aba856f0d2435183af0702065408d82b312ca247c0818cd0856701ac3518793124505261c986a3071a01ac3688a7d07261a8c1c6887910f62cb2035c06b05d61a8c1d7838102920ebc6a78e47034a0d5c40f881d1659052603582eb0d460ebc1c086bf071a227c44e8925165a0d5c0d28d4280d70adc35180e900d61afc1c6839317162a02074c5130cf21a7c35185370a66159c17390d9025e2ebc0a780e901a23e548c8406b8d460ebc1c08d4f0d46260c17583b10a2619e415b83af07021a4c28986790d3e14ac0a481af0b7201ac32f866d1ea901ae34f86a10d463adc7da889f00d622420a4c513027a19e434f86a10a56159c42f8eb710aa055c18e8149028e38647da81b1111e08b41598712863b1bcc86f831d0692223c7da485f8de616d428985330ace217c42e8f1d116e17444f581470692437a1d8c6a3075e0e041d848b59dde170c8a746bf85d6274215bca530d460bac46083af070222ec1db8349056e1a7c3508e29116a353c35f869f0d421a8c46582210be617bc0998643111e22447eb48cb8d2641ac28581a490ab214c42a88f31f6a41aa460c397071626c245ace291cb222d46ee82191b620bf41788cd921b2390245dc8bb072e391a45dc6a313620e2c72342b785d6260c35183af07020adc4d8899913120e2c1d842b782ae294c45d82b7140922ee45d838d0e2623041aa835710be21744f588b711f923061c68e4691771a8c51f89f1072e0ec61aa8e4685d71a8c1d783810d3e1a8429d88bb11821a1409b818f1196025406180cb01aa048446c83b10386004c17588f7868e23d60eb90cc87631a1434f86a10d460ec246cd00900910ec671683450682077486c859f11b20124824884907622112471cd83009123662df85bb1025233688386229197230429d918491831a8c34f82e7075e0e0445e88bf80d600da45ec6a3158522ee35183af070214ec76488bb15020d246a148bb8d461a7c29d8ec905ce0ebc1c08d39059a00da07ac0f50eb522de34f86a10a66159c09785131e020b447da85d10e9922d6147828318e2025470148b3841e35da450c5131e49224e0cf8fb891030b3471c48778d3605743cd836a90e30e441ca8a5490d71b344c2486996a208145b942cf845e0b3c4ec421b843641f2433c4371d711b0e22086c290cb25740828a6a90b7180432144d989b2432a319c5cd20e21c8c31948499c6230cc12f8dee908b43fc85682571bfd210e87f8e24907b20f4130826504ae361a41ec83d182e0954614483d84b2098c605483984c209945ab44bb89ee12ea259c5bb096520c62c085830c8120ae27b8f34902f0d2401b48139ca22db464e82ff19b900b610f802c9023312c6dd82671cd5184e30988111b1e095c6c0481184c2096c6f6480f952e28ca402ca71037228023fec54d09a91b0e01a86c28fc304bc877415589f205523edc6851f8d1f662d6917e8fab19e48c9408984b202223e4c6011e25164e18485928f83151c57c47bf9bd20482308cbd70241026604c86108c5715643f042a185423ad42c59068815b18ac05641e38f0e078a3ddc55d1e111ee62a48f8a8f4f156487e47a18cf6175483542d38b02163433d85ef05a619b2395c5470e551e761d08f6e854f049c0bf4241a0ba012202cc3db134900b602c802c83af0a9c5ba408984de022412040ff861a0dc407f81d68b9736b41328c10859f0b3c2e58dab03f208046ca42cf8f3a0b3c102820d1ba51e766ba8d73042635e22e5c1f103ee172a199c3331b351dee64b8bdf19460994024477197ca2fb417a8be28e5327744f086cb13c50a96152906e8d0304dc3404557806e073450245199aba34fc69187d51a19043e06190248077144c0c98fae80570474015812d021d00ce166839d02be049c1a684d500761464019418181620e5c0c04507825e141c0d4450189de194a222d0450a5a28420b5d0bd06c101ce7df87830ef61544215855d07a61e04039816b088904863b88729024214042ab85550346161c2ca861d0796232445d88b507a635ec6b147718e5204843b6c1a30a1114062808121824222aa280c5010e511cb61d5867316623f52090c12111361cb45e788e08e531ca446a475f8aae066474c473b8dfa3ffa394c12111362f3c3af46e982ca44f2370c1a31d3d1926245842b0e7516662a38f408a4b1c1c7b444b182564252210c19d0785101e0c8812b20390c4e0c8812b1e6d0c46060899284a3401c18d8cd682871cc409b916682431084470883502420bb41b285990052050c12882eb0c910946189812105da050c866840702ba159c1b28595004a14941628251062212c440d4311a1c243c40ec80d11e920cf4188822c896312c432a87cf119112c625883cd0b1e161c7a486d70571149609082ed028640bc86644c9820a08dc65a44078b2a163c1e182c50c850bb600b802909921f7408b414382ba22fc2038121062623540a188130a4a065c1764525900a19e42b383391002143c093839d2226203a176c5950b1e14920a1c4070242)) (q (ReplayFast.packedGroup 6 0x843518aad005a0204351853b0ace14bc44d88990b822afc32f89af208a248c33c9183063a2af43c9806f006d197e35188991136197c23e89228cbf1a8c33c81571132226c2b384fd1eca2af4305c31d23051706351889911362cb22dac505026514be3518a5e82670ffc333868a805b1a8c4b485c10a5e020434f86a30a76257401682e70c1641142da897f106604ca2dac82517aa2082099c51321661a7c35081ab1f6a256c4a8817b111100b609988e70a5e16d401690cc8b6b257430580810cbe2f5434f852b213642cc2da866d028e11f489d88228cbf14ec297860b208a2532305c13311cd1706099852f0a56284447342ed8d3e1a8c45b82e6856f1a8c1c080210d4214ec0d28137056e46140c78ba90196025406a801303862652099c021026625ca0b5c34d110104f63c3869f1ff22cb41c8816b0cd904ce35189690b82257433c80810d3e1a8c29d860b219a04cc2ec895b027a01bc4a6413d82be1e1c33c813d0d2e0e84861870d0eb217ac1b483ef05960bb47bb84cf1e39182e4ae85c10d461a7c1738037069a0b3471d839b12b50bb6176882c8ba32f5401b45c18a76407c3518969230619e47f4895d027a020434f86a3129a20cc5ea812301ee00dc4be81331d0e07641ac895081ef141431d81210cf21a7c29d852b0ace3bb430580f71e2914be010897287170e2c79244cf89c20e2c7a4447d8d3e460c85987d516dd0206040898287ff16dc2da8f10810302048c140f5873a03d4794431d8a7614ac28287c50d26173c305408187fe020423e8a730d3e1a8c29d852b0ace411484d90b30faa173c336831d028e182c44e88d710a606bc267913b111d133e19282e7059a0e740938e3b02fe0bf46cf4147879642e40a390a4863b1a8c0a7402d8fc245045c583c301f600b40a54081863a008429d892d010226f40c88f20810329cc01086a3063a24b41c0869f010111f618e8a7300421a7c351852b08fa0e044968f33137a02060408aaf05ce2a34166839d1c8111f62958a1107ff0c744a24361869a0b341cd8e3a863b0d8418e8b1087c705742a887bb0e023cea07bc5810a6614ac3da8f11003603dc1f18fd087631644596436180420ec40d18360876314ac74c4361915a22bc596431d94e6008418e83610d462b0c0908687160a236c24882d115d50d8631e85470a7614dc45e8f3b0d0e1c042458ea5090613b40c789d12186294a18ec0ab0a8e1a8c29d8ac315ba3cec0ae83890e0200dc752806f21d627420a7c385078105260ce812f1e6d01ae0ce83c480430084539802100d600844398875165901ae3688a7080431a8c1d7838100d600840a78149063a06d45d480291c8e2cb41ab86d112810c7635183af0702053c0a48679063a0ec47b6836087630ec418e86a3075e0e040a781490cf20ffc08d911d0a0a06521ffc6790d3e1a8429583ff1b7a437c336835506ae141434988190d3e1a847da88fa87ff06bc2cf83ff05a622d21ffc2b91e9217541a143b18d460ebc1c0806b029e052434f852b0b0e00a400b83cb022e453c7ce86d111a90e4633c850b1f3a0e2e2da869286c319e40d288cb0b6a3e7218ec6a3075e0e0401088171c8d06560d68692829319e434f86a30a66159c289814905ce06540a38f5520d642e42e885b51e3a22fc44c41958d461a7c0a482e70cf21a84295909b20d616d48a783cb063a06bc0ca431d902e437a175cf690e160de20a7c0210d460ebc1c08d4e8293159c89d80fda14622da074c8b31bc5008603586a3075e0e0429d852b029203a40108ec91d3203f436889cc81fb14ac74c86a3071a03f4368892081fb0d5c6a1402182921a14351869f0d4214ec01080fd026e063c7168341175200a47da80d501a244c474582b881fb052401083af01d20694342869f0d421a8c295850b1f3a04cc866856f05a6076480c402181d2052435183af070214ac0a784b70236008415b81a5063a041c08488e68043052434280e9075e14ac5d4801b01fa00840d2850b0a5e43342b78f7d08fa094e2eb83fe80432ea40a4853b1d024614035814f0a96196c16582eb1752004c01080e90d460ebc1c086a104a60354065838a85d70d5c08384f90609053e0748391175205240a781b50d461a7c86c802901fa0d84740868505d50d8634283af0d3e1a8435181a506c216c48038e9b0b82167c2eb90cc8723053c0a486a3056e25a41c6894c86c325941c6894a856f14ec09b8391031d053e07486a3075e0e0415b8179072e0e340d283610d421a8c1d88103100e202448f890b029e16c21d8c52b063b142c2b780ed07610ade18e84cf06c20ebc07486a307020adc1ab8cd086c30ebc07481a5023644741b08b2c899f14ec0a48137031e1a8c1d783810d3e03541c890d907630ed465f43918d0a23da18ec0e90202040c18e82b68717070c80489030716240218ec53b029204dc0c786850d461a7c175c8f502650ade1d786a10d461ffc47581a511da20041c585b111d2053e33391ab1e5903a6351869f02921a1415b812f1c5a0ebc1c086a10a66159c28990a302662e2c0a785dd0b3e03a4333899e81d31a44373881281031a8c34f8685056e04bc29985670a2604cc5c5814f0bba03a4040907c856f04bc86c834085671a7c3518baf21b22e2a0cacfb51ddd052635183af07021a7c17388bf0291062601480170796) (ReplayFast.packedGroup 6 0xace20b8342849b093c04c824d02d214f214fc4ef09be03b4075815084db09b414f8d8504be305214fc26704ba309a136cc4d1b7e096c70741dd83ba09b470f82f11b3109b617f82f51b1907767138d8f05f2386a0d5cfb50571062666b8ea10b6105ee7498ff4829f2ba41e98b0a827b000c6028d2304b633e207ec50509e103de2ac8f74812b143c20f4005800a290a040c1210c86409c31f40338b7e3bfa016c1972181008624e90c4803b1a8c29d8021006619e48c18fe9005a0074090813b099e063c14f8385077d00b6019801d0cf23fa4090813b01fa460c07b811b027a025401680810a5e05740a785af0716133c27990f1056e24fc0bd89c913f60d64028417ba2021a1a0a7c69f0d461a5c173814f02ba154c0b887050f1e05ec0c483ef06c62a620c4c91902d6246a0bdc55302ba05c43808ea51f520acc476816b11dd053e081810902f623b209ec01d004203f40c44095803a008407e8189003a00cc33c8fe9230603f407b8a6b14e2025427c84a9010200b42978021006619e47f4815d0aa614ec34b855b0b3229a438087031d4a1e643d6901f0ada266c23690ea82771a7c3508eed1e59025607e8916803b21cc07e802d0a5e1e1c04a80810a5e008407e8787029e00b4081852f004203f488e80330f0e04f40da852b0cf214148528fe90d2600742668882803b009c2c8801d0a6614ac2b38f9f0ade04ec20a8fd0827b06bc2c481b50d3e06aa019c0330f0e00cc43980fd006644740d78589036a008401680810a5e1a7c04a813d096e06ae336848e827b04f40a7c803102a3e7c5ea87fe827b06d408184cd10fe1b84441409586c62062019c0fd0a5e00b40408697029e00cc04a813d06c624fc1b1865b0212400c3c58911006e1d5c176413d812a00cc0a780fd004200b4040852f027a057429d816b00de272a09ec15d02d604f408583a1149d04f60ae816b127d025607e8033029e0084297802d010202542e885530356042c1d08f3b0e0a1e3c1f7813d149906ae09e8940812b03f4010809512823e7c47840958042025409e802d029e00cc040852f02ba06ac585409581fa00cc08d814f012a008401680810a5e0bac1368021005a0204297815d1f3e1a440ee426d82061a8c34f82e702ba1a5c13682cd03562a62136ccc919760b5454c8a3507de09b43c5875706d90b561cd82d514990bae351869f05ce0624487891b127a0b341cd8109199106267cf831c806700cc19c814f01fa00b42978697031223c407a8036831303f429581888067053c07e852f005a14ac0198363031306247f0403380660ce40a7852f005a0204175810b074221bc7f042eb804204f44e64033805a053c08183390a5e020401b82cd00660bac4cb4339829e0084016852f0d3e1a8c7cf8339068e0b9c1b18a5106c200da1b1c389006d0d1e5c28ba900523f8219cc0fd0ace206c19c414f80420d1c3518197029d0d1e07e802d010214bc2a98567122e28c44cd887507421f4443283398cf2182a04ac6a3070a025218ec50b0ace19e4596813d0671025618e86a10d4614dc295824d012a03b407088cd06c6410473981c50571025604a80fd0a5e0d8c1a388f10d461a841268911046e0e8470143478d461a84126802d0a5e1a7c29583671a9e0d1c0018d570742436430f8c891f96179a1b3c02d0a5e1a7c351899b0206322486c8346863b0b1c0104095804214ec18e806f0042065c04a418b869a00da04ac6a30d3e0b9c29786a10a76062c04a8347a2ee34e218ec6a307090bae1cd82ea85db0e6c79442b7925e3d92159c15d020613340eec9a30357196c3e7417b81ea24620a3c39d00d904ce0078f9681fb051c29d8021208a14bc040869f0d4204cc42688512166144c07e8fb503560bb401b898702f6265a099cbd502660acc01b414790e621d423e41338a5614ec822869f21361f54336814708fa44ec439803717aa2132010c1330042077443e80fd151507762e081330d460e0429781dd02561a8c34f832505ce0b3429d91831c82063c0bb8dd7065a38e20eec0810a5e17040108bd5137503f62b380fc81d303a45d6417d841e33ba099c5c1004204cc495416b89ea3d92099c679005a0204297815d004214ac3db81330e0a1e3c1f785b515a904ce010802d0a5e02043518381026605ac08183670d3e1a84295815d0762167c33c831d151205f40d282b7026e07741a2417d82ba1edc3808ea50d3e1a842cf81030aa61a8c29d85370d2e2cf45a08c891d921e6486c89b9024605f48618a411dda07846ac834708ea42fc567431d810200b4297815d0f6e1c143c783ef00421a8c1c0816b02060d9c34f86a10a560ec42cf86790a6e159c343848b15aa141434982d1063a174c2408f168763229c0c484fd1eca228a1b3c1b5036644746598cc706ce33620b5c6a3070200b4040852f02ba008434f86a102d6040c3db87050f1e0fbc35f83910e920ec42cf81af223a331c66882f119391afe0da8ba900522cb20b5c021125504ce3518381005a020429780210d3e0c9417385c1059a05ac34881330236249c0848cc6826714ac28586790d3e04cc405880d23063904776839b12191a460ae8103069a1edc38287450d223e7232fc42b0f363ca20b5c52f0b821a8c34f832505ce0e0401680210cbe05ac49446918caa39da32fc389125517060108a608a5f))))) (q (q (q (ReplayFast.packedGroup 6 0xda0b4c78502d20b8e3688ac283a318f4810802082d3055c2a684f9020a1e140b887cf0e0a195437e878f1e9a3fd41ad8f9d13da109c558416586b63caa088c357222102be0cc91a6815b02b44be4075810601d2056cb0d02ca02b45e781690222201c37a8b0f0d3220242348af50a1202ba0b4c16505c602b20a6c12d02a104460d0880681eb044407a4135a146015a056c165015a111405681651616024c3da40ad82ca06740b4880f08d2272c58686cb1616142405640af893a04d2056cae7157a2c343658b0b0d6643440ce86f504460534245849d006e2c0457a842b161a231c46185510c46289c7b580a308921de475287bb1f7a060c25584ad16fe02bc1eb83d5015905a65878165119223140e8416592fa20940b486b508d2059480f8f9f0a7219143b9819b1cf613843748af50aea033c3118049014620f46274773961e20b458046b5927e05a40d186b50a122b9a35ac169034620942348af50aa21dcc41f86f5093a2c04322855d08562c3c4168b431f7e1e0c3c487151396055c7b086b50eed20fe0d18af50ca60f0c26f85750092188c07280a3107a30123b9c16903461dca41ecf6b161920b63178a4e904b2c340b4882508d22bd455e869b03363e7c74c852d1d9214e4284901f026a2c3a415c6791fd120962348af5104a203c55e893f13962084512482582d22c3c411c1a30fa52086386870321f2012209ac03716022b9c09a8a4e903f19e47c79098901f055c0ae89aa82d305a4403c807161505a64be8abd127e2c2c40f882105da05a4407481f8f6a11a457a80490fc21c0c3d6881e9043205c3da481f9df6124c57388c51192143c3de4817803a3dfa3f0c15d21f111a63f08fa508d11f860d1846885cf057c34e83a505cd1ef633c8fe48f6319a40d64469886e11a45854707873a08dc1bc460ba28e1b12234c97d028b05143ff42eb8ad244ec851816085ab06443de4145828a1f8457a87b5213642cc04987d5016e272c175870d1d4a1c0c3d58547085a04045d8871301ea2b9c2fb8fc109f6162c5da856d0c3e14ac16a9100816f144c89d90a1016d118611b860a85d700dc7d489ca828b1ffc38387e115ea05143da8685219a2f2c7f486370c7614ac29b801d02421e1c09d8eeb23120ae42c685b7053a118423480e3078505163da8679179614ec80f82ed127e01248c1863d024219e45e585470ad600dc4628b0d13961e6c16882eb15ce44040a247078ffe1c1c3f087b5149e1a145e5853b0d2e01bc49f80490826272a383c7e115ea00dc52787b5127e19e40ae839b00922c343c6875b0f621c1c5e58efb1ffa14ac29b86a109160274884481387363aaa407ca9f0d962a720b4c38914de1b2c53640b78a263f9c176409b814a10cc0b480b7013520364cf8340901712240904809858a1082403cbcf0f6b1ed45874803814a3d623cdc67923062f2c31d86370d3e1e6a087c197021d20060dc83668fff2c343688ad48fc31ed45878bcf15791ed63658b0c8f373bac0d545018a0239ea3c9d12d1e311d8e7338db704ce311a098cea902611d2e5f38cdb04be32ca3a4cdfd050231ba0dec4af037a446a394c2f105ea40e2392cc0f1b1a09946d142cf856e0b3a389c19d1f711bce8198c2083bb184c0ee82f105ea14f21e2c0db078909f6706827d18d512061e683cf09020482343c687009100f6047803c8dcf152441546bf8caa1d2a348c55d21c91a1e42486870d22095c62446919c161a1e1328259184913ce2798c968d0309d46e545e7901e0122297ce930a350ce629783391b1d02a6001860b0bce34ca01ec03d0151182e0018d228bcf095467c42b7907a0ada2e9c04120f6401415c4301a1921c1217dc3011962380417d8df686030c0465c82f31bf50c0618082f5195d17462e8825704be33022e8cbe104b22fa22e5c8451085115e22b8f108b830e94036458d8cfa3d241a2458583b2161215bc2b70b1a099c85d458d981a097460f458581b608b2297d0b10a5d14f660d82571b1514be6c082591b5913ce19a82591945133626684f3164d0ac61318e3d219e0ac2288c26318760bc461f44f389e6098c5b882f116ed13ce5b482f116cd133684284cd16b209945a544cd85e2099c5b8436782060d9a17bc4cd09e632f417b8e1a89e70bf41788cba899b363c6658c9688fb00446bf441f811e1c9220ac2fd164d0fbe2e58d8e86070c0c65e825519610ec672a8cd3060636a21bcc15f21f63ea21b6c5b91dfd0d9e1ac8c9a86c7170c7ed41c5843a07121b0c04103850d1e1e984931f590d0e12e8cc0867342bc6f64335996e32b41318c94864319e48d1431d8a22145a09cc13906790be677483f905ae04e62ec81388577163415d413983ce07a434281388393012c86c8585039104c60988137031a1a0419a8eb4859728041658a0485db19e400e8bca81eb067403d814a80af064c09580571e4101664c3803713de254402c80f514020b2e3658a0681eb426c32a906313b1016602c82eb13b101661ce869b024e28047d480f502fe1b2c3868729020223fc3ac806d06f227fc16585050cd60c8402c832285d70e7417588f9021601b44ee87dd13f50bae1ce8157024e3ea40bf90630e1a040432a870321f223ec4fb806d0c5a27f2173c481090618a40558e8308f50b56217876280ff01fc0a542b7907a365c6f9825b186d) (q (ReplayFast.packedGroup 6 0x3efc2ae842b0f3d0b961a4802105ca0c4a1aacaf70da22bea189c3af0ffe2c2a182c48302410bae79187de828b00843af8349028a0b963ee82ec828b1d7c21b814516150b5626385f6859f3bc430f42b39d561c2c3f041cd8a9a0e520c3c121017905ee2ae8fc482c30edc723412d88ea11ea000c5e920460002079c17b02d902ee7308db503ee378203bc12d00ee054205bc4f10bba03ca010c021096e02ec1678355033e02dc0b08baf030e04044e882e5158505860b089a9033e0ebc1c18d4e82c322e42a684a90a72058458b855f158629cc57d8b05006e05741c7869d0cbd061e0cf8563030d05860cf88b90c2205840d881cd2289061e29c82b2816f1b3401080bb059e0d5405b819f1172116c8308509158a274c57e8aed0c922c1a05bc6cd096e158c0cf8539056604ac8b080b70a5a03040c342b38256144c33e82eb175e3c6418984b501f60aca167c2cf0d9a25141aa82cf0d9a142c16a8785111a169c4e88afb0a7210ac58242d581760b3c3668ac2859f0d5428580bb004215342d38ac5128e2bf43c284f913a612f48b183d315d9070634781c10d2507362f2851302c20c4c7d785890b2206bc0d9859701a6032430e85f7059d02ee25b8355017607340cf8378839b0d6c1aa80bb12c200840e682d50a86251216ac355017625841ad89d0839b15344a489d5020a13e41828a77039a0b5452b41cd82ae439c50481cd02e10c160ab84f906090d6e1aa80bb12c200841ad812f1172067c5d78f3702021b342a689d315fa2bb40ab839597723fd21bcc12f0cfa1a543c9435b8d9a0d5405d8961004215344a389d3020a13e4036815702e20ecc88541cd8e0a0d6c88c40bb86aa142c2b18021095207342d380370176067c22d91610a12149c58b8b0515d613dc1f9833713a202bc2f286450a2e294c2ab8d0e866f19cc2af8fd5024e3a8a05dc0bb22c6251457d83b915d502ee19b83950176251219bc9490e8e27520e6c35500421534366803706f2295405b89d31cfa2c843a38ea50202251c3b088931e96281a05bc03710e2295428585a715fa237c308854d0a7206648b18b070dea2bb4215848b0772251c8a285e502c202ac5038a75016e11e40e681090cb60cda1dcc12506a22f421bcc50b0b4e2bf405789d302ae208473e435580420d221a7c67d025e20321a4cb550da21b345894331803a1cc2129c50d0ace067c79b916108b60544293852b00ee13c412986c086471aac22143058b4a3c2c7a742d5872e01b2166c1371d7d0ad6342909e823331b47198dee816306d400a8027035e04641914021804206fc05842938c7a048477641bf833e1f4a0b9cf1d0d8902de1a481728163008405880b705260b3427a81bf056a00dc36882e311421afc53942cd8e6e00dc1eb82b58da2427453942938a2617947b18191080e159c1d7838105aa2cfc28b8d07000a1b442ab4173869e277a05bc0210a2619e4368868f0d26237446d87b08163008405b8a71021202c455f854d1622463c32d89cd0bca0b54500803706aa0b3205bc02111a2235428987bc81633d8c4e680b114e242741ea40b1816e29447b189cd072e234446a85130cf215347a380371cfa2c8409387111d4a040439787611e9628048d482b507721b243478edf099e18a43328ae91fae13dc58180b108ee0cc414940b7880e27345e78abf016e29c48c78b10816f101c4e68bcf157e0e340ab826911a2235428986790a9a2c4434d80b70d1e1a4c01b86550cd2199473e83791dda1c3436087030bd61fa42f681730d622ba42fc84ba859b0b343d983050e86134c26883c685cb228432a81570a9a05c48878bba85bb01644c441698a1619e409b86d91c5a2cb205dc06d13a1008601080bb179e142c0cc853922c6169c2ba8e99091614ac362862902d2248c49b8931128a24d434d807282d33a6429586c50c5204142558ab915661e0455a40bb804202ec2248941017719e432980bb0da20b741728169006d0b96092835105ca0b8a16ec10509f219e43298bcb158614ec7af91850e0a1cec01b40bb820a13e433c865311a22afc46a8f5f02ba1c143e786fd0caa3ffc01b8137219a1cc429d869f230a063c1a282b9017617640f485f316dd05a609b90cd0e6214ec350818f068a030c89a416581863a52010c02102ca142c2d381691382142c2d389350f0a1d1c5e78a7882d3142c2d384690e6e270428585a7126a1e140368397147105960b281bf006e1d1c0b4416582ca06fe1eb89cc82cb1cdc0b28169889225020b2c78505c61e140918157020a0ebc2a681a502d206fc5888abf22a205c41cb8ee90e0a29440ec86fd02ca28020dfc7850e8e048c0ab810509f219e42a68a7d1546220c442915107d205c487186550e0a1b2431b82dd0dfa3bb4795814106b601944f382c3037e44c20b4c4b7023604141d78387191100860b488f102d211244a0850b02ae2f3c01089231032251440d918f0d36245c0c08937093a15bc29584ad0d8906060c086398d221c32010c169179e055c2b0844912821534254891108d2248c4a280370d3639f438686910eee24dc214863d004112b631c86351dd63e72224c6d1128905a60b483d7139a11244d784ab82ba1bda234c6790d8e18f40908787165911260b483d7139a04142a68737006e04941a886f117a50f5e36889d082d31d1c0b483d58e6e) (ReplayFast.packedGroup 6 0x844bf4671a306094a337c23f0975198e02f86d68cc303b407585f88c8f1764821864703d1197e14e91828c8f006439b86468c9309fc29a463395ee2bec3658afc895b110c2564631a24a250230bd12914e118562f981ac863b433418e46098bb2075c58d81e90d0a01845e585370c124152307c57d0595182e7b88e488bcb17945e145f99a0e2e740fa8cee8baf175c241423f8bf208fc6ec45f98bf207d48cc8da68bf32e9c0f98bbc8bdb236c46886d11151109676784248a2f102c54981d48403145c1008e4b03e636da2f2cdb503ea37822eece671c12097c62345cd8e9237620fbc5cd1e8a16f40fb843f1b711736733843f188d16f660981f7188d16d62d185a91b7116c66778d0703ee3552261c0e109850a065c48281176516965d38bc704ba2eca100c2010a2d15f62be8db7174e085c6d3457d8afa082c1068bc48afb392c1078bbc8af739a4704828918e9080610081f71b4d10f60f381e50b02003c0e3443b8876398c21e8c4884073974621825f1c0903a610180e88aeb31dc5ed826718c915a66d88e5704ce31022aec1e503ce006484645578d821b248a345439d12182a28ac50d1bc9080e28a81f704062e9a28ccbb317920a245c445159b6e2f140fa8de281fb12bc07e427f8a3214546f3827f1c1914667018e590506377228bcde31aee08346ec4515851a0a1c6e5443d887a3972286cc1d04ce35da21dcc45087e10ec62144f3907a2bd2278c4b71fad0d561aa8aca85c72afc1718aac89df38bc1008e2089a706bc0d988e289a3260c4b986d112fd133e4b9886b1305107633187c48387070c0e386690571103e02081af081e0ae477590c6881f01040d79157081e10747758f5085a70b4c15c44c387c6012225ac019049d0cee3ed833a84df09bc635826b18d109be137868088ef08bc2ec906482c305843a0897f096a11da25ec92b0d9a251225dc9f314021b4450244b78e3a22aa0b0c161080e38c20e9c5cd03a512d63688982895b3a2430786c4868f2b2c56a8ac9068e2b62255c1070159128e4c2897f0d96260a23cc1f9177908461088dd8842b08545e282111c95085610a8213177909f609f8c5284e309f4138826f18f108260fc8da6840f081c5d382151b6d081e104820717890ed606d8d2a82c30efc4b983b502c111de1df89728893032c68342639aee37441318de488870a6482b44178456175414a907c881f173c1148f668733143c792438f871e0e643308ade871f26ec4e9838f135d0e661cc83a51559101e4ac89790c32260a1eacb1107aa28a21ffc61915f90ff60018518868700842a8855315990cd6279833504aa0d0a1f1c0031aad0f5e61e8da704b637f21eac61915ed0f1e0518c488773327466d826717cd0d861b081c30096052a05bcb19016d0ede3d0874c8767065c754439783722ce21cac9450c3224d21c9c2f1185d0e3656e861915950e2e56483d315950e0e6dd8c4b04b638321bcd05d201216f4765435b8cfa39c21abc6191f110d4658f87f886932b443178a4282a70404082862d015904d6261815282231e1c2b48134817f10bc24c80bf0221074e0e987230c610c462a6855115e90c3e08281cc85cb12041fe42938cfa0e2a129c34920e506460c8831083930c3c0e441d989de133a0aac54d02a906fe01a87d8831302b44b74073891a01ca0b1c57102c505de0bb822e82b311c41478632827707647f187e3206208b2088c80301dd01c61e683cf1015019e09d8f3080bb393c6fe828918dd0086172802100ce017433e850b025e0d142aa84af0ac63a740ac841680bb0174172802100ce094c2aa81bf0cd6044403882ed14ea0a4c081894682230e64366894514e60624088407188d206fc33582530aaa251c58b8a7502460d5c03884ff1efa2bb2149c947162e29542a983970fa1094e4e8835104a60a4a1a8c9d106a219ac149899b11e219f400e8f790e6e1b04245849d135e128c31489c50d360f8c4e043519f3a0a4e36689d284a7158c851913b165906fe33e850b0b62335c0268f790d16128c7bd41538d4a054c2cf406785ca008439e806682db073c1894159833e282a033c2e50042019c0ac8555006e39f438786fd05da05b44a28a731fe6062627f8f7d15d505b61c986cd128e042c53a406785ca00842aa850b00ba05644e8803711e2266c425884f1ef23df44df85a7093a27044e2855d07e6019a0acc02105ca045633585b1022a335c2858f790b4e3fda010c2e500ba00840b6867d031204bc12981588313272c0ab893f02b211a439b8abd03123c1c3868759161a1a6c5278e43009106261c68397147505b6172802102da06fc0ac416d804205b40c4815982b22c320c4c037179e06241d7893f06a20e0c7234189871a0e4c5e78a7a82db017401089ca822719ac089415b9f321e1c14941139e92044a050c0a11dc505663668b0e81430ffc15c406789fe3de424581030aaa3fec7ff851502b6056437d86ff0cde19d433887030eea16d40b681890142195484b86170c2a11047c08067081d044e335857b022615f436a83eb05710c4e257862b0ab21a9436f41698cf63b4c3528f8c80bb0b940a28021161a1b3402e414583323a7a02ec2e503323a7c010814505ca2c3c0cc8539179e05a48b18e9f00ba2bd401b893f06a219e474c852b0d8218a429f8e9f16762c345738b01157a))) (q (ReplayFast.packedGroup 6 0xc402382950aba433476080dd0c1d013e14a804b0aba0b2402482a11d82105c83c871b0032017c0a4824b07821a5407081330aea20440d381950ad20ee409f82911221012e2c08583096a07a2023c03109861d4c10c804b0092130c01887530432011c7058e6b009e10f48668535050e4122027c0471c1639ac2ff804f0092130c018875304323af41018e671892021c13490490e3e1f343e582431d7609141b28e37047a3a2c0e486c71cda1d2c4338354809f130c3a98031211e0a7402940478062130c3a98219008e012e14e85d903d2003c0e382c91062414c30440478062130c3a98053009e086402485dd008e10f4164804b03d2003c0e14047898600c43a98053009217740278219058a011c25d40538362175434685b900e205cc84782c504a5013e01884c30ea608640248ebd03f61684075858108ca086c16280e880970c941d780490ea63af4101840b0b4616042e381c71dea012c177874b03f204fc1af918d0bc1011e10b81f8806b2e740be8d548063018c0188de5009e37440b08021017607bc01a8241183a09940238de3057e168c0424047809e05842698055017500d601881f300a600c402780bb006a08a41318048806b00c422480bb009e05840188de5045a011c01088ab0be617bc26981ef0112023c7ed803504a5021639a8733057a1e942f485e3080202142bb40899ba2372c12c8c6901ee3bcc0444085886e110476b8dde80c7013c1df4031809e0efc0278161004202ec018824100c608a415c86750caa021412986790d2641ac22685051256119456a8105226d021601083c71595018e027816109a602ec1188055804222ac2f981ad04a500c6018804f02c2008405d8675010a032406f80db076a2b2462e8d5304ea3c5c24981591596091c1294031809e058401084d3017622ac1168231008e17bc2f98031014a01247ed825302e600d4065857907c500d60b980350b3e3bac33f8f511e920b7c26e8062806b183431b81be806302ec02782310bea08b482c8031094e033c07b8159055a18f4129403182c2008456586751156134c0f785ef0be617d40188ac913ae124c5e18e631cb616b41c5803515aa094c1c68add02e60afc0dd86ad0e6a36d4732824320b246ac02a826b02b106fe07b815880ab38140df8e0680a7013c11880ba809f014c0278de31bca02ec0f78055183a01242868225175a0ae46ec831b195604fc36180011bbe1004791866b0ed501560fa804f809e02ec16182c700aa15e40ff40558176014c16382c3009e07c402a8159040200dc0fe8c6f0516391a100c7db04a507fe2a1825283e30334070844303e23172027c0bb00920b0c163805303de05642618753044a1a0402485dd0ea60a042e682b90b860c6c3a5813f0002100420582031e46013c33583ec83fb0cb41948e4108d60ae202ac04903de1d8c024857500aa16d428e82010ad107e60fc8c3c83f72e0c12f8bb283f3097c6fe40538176089c02980490a2a07d60708d0680a7012405d822703ea014c16382c30ea605641008e5683eb014c0708d5680a7014c024415992b6008452140538176056411381950ea6014c14c85cf0e9e1f6c01b832d0ad106566d382671879014e113822b034e014c0f78811032a15a20acc0e5019a02ec11381590886038436e4159817607bc113822b02b2014c0f781f118f2065463841f183e20a3c0708d5883e30b1c161800a82b32f0c2d28443179217ec0ac8b89052e0f947448535051a2f020d3cba704ce2e0a07bc26f034d02ee07b80bb077e12ea0e9d183059506562fd86bb051a074a07bc0bb01ee37440ca8de3042637620cac0f7032a02ec6e88dd9040a41ec6bb40f7817603dc27781fd03f2392a07bc19520f603da0cac0bb032a07c20f9c0db1a0d07c66e882111759065605d819503f611e20cacbb703fe388207bc0bb01ee08246c840f783e607c471040bb81ee12b405d85b103ea1d4a05dc55701ee02ec256819512a20b144ed80491d7a2f3c21d89ef046e309405189f708ca03b454d419587d612b40ca80f7009216c412f867a8b632f3c81b91828aaf12b43a980f7017610ee33c8bcf058a40dc2ab41f58b4241ec2e182b881ef03dc07582cb01ee03b40fa43eb9bca2f1c0ff8e4c86ab128c051863283eb341c8cd8d42832b307461e81ff170503de16584ad01ee3af4232843b0c6503de3a980f705320d5207bc049094607d42328811047e182c0ca80d301ee15d42389117160507d628a86330876028c1f581f4892b33bc68381f31a850d5604c86450e9e15e42eb4201851a0a2c40885790ae906561008043047d02ee05d83550b8a094c0d783cb0cf20654226c5050a1e1daa21fc52b1dcd0d561aa8253095a2f3420cc52b1f350d56256835509a20f1e0248021071a0f1a0fbc02111cd03a621d85b0817702ec075866e817702ec12986790b7a12ec256875308ca07dc07485b70b9e1ce435384190bca12520fbc6c90d8211342958466817712ec2568661087e02ec0fb8354887f10fc1aa45bd84a612b43a98299230516c64bc802115950fae1f585bc81d303a407385b08bcb03542fc443f88760fac0fac5e51e8a1a2c0fa8db9087e304a345cbc7087e2e0a340c0d5153519ee6e58dfd03fe2eca256c4c3011e19ec25680e101ba0b147f88583210e17e4165467b8986110c338467595b2) (q (ReplayFast.packedGroup 6 0x414010817d01e607c44da417d804226840be8a8483e7008454389b703e30eac03641ed817e133c3a0853922c6066474f84bd00422b5427c84a90abe008401b838b15922b4433981251f060552050c50b0e821554050405f8042017c15c85f50cad079e4fa83531519017e38b805e817f037c25e84cf017e19f4285868f0caa147c0108ad503a700841f489ba817f142c26784bd0a3e008405f8ad4839b4584293819f0a12142c2b18f01114204bc806888a83930f9c3f582b883873c1c0af8638837f01240ddc0a306ad069e05186190896146a0cac12721b505f60ab81cc82cb1db45764161814604fe246817b0ef23a3a099c3d302330414297815481fb0fcc3eb40e988520b9a073c74115f9037e450867d025e0c341a040d3876e0d1204bc09715b9033e792851f0caa0fa405640bf804219f4756868f155a02ee32a90a6816f055c091808e813b066c80540978042260a027c54b009d025634e836a811f13e4211810507b1021e2aa84ca806341dc19e400b801600c2042d0911fb5018e09181570a9a04147868f2a80c304143288f2a80bf041481e8f2a80b70c2c1a0405587c20252029c62f126d013e2a78af48097057455740359c260974737400b8016097412d8c4e8063385c61582671b11002e6e3825f1831000600080e701a6002c33880310016018c07380a50002094c33c829b036218042ec864301fa13c2005c00b00c60004073829b0d1a00d40eb8531219a183a01ac3af0016018c00080e7006207bc3698623009209cc14d868d00b60ae40528721001a162c0f683250cfa1a4c282866d05de033421b80df013a0e0c1eb85c906ba145c3aa87a30bd2178c20685a920a211546d9400b80c600040738031043219742c58096800300c403180bb0002002c07280dd006a012c82382c901d2023c307404b8baa16cc83c85f700c2025422e8622806b000400580e101ba00c405d9047058a12ec01a80310002002c1628063053a460c07280e1017601546a98d5922ea3172005c03101760004823806300a61d94005804f010e276c866804b0109013e02980310176018c0d886010bb2190c83e81e90036007c05f80ce8017000401880530eca02ec82380630f7e04fc043800b13b6013c025c5d50b6641e484185f700be19f4287804a80a700c40008053016e3a2438c40b780c600c430080a50231014e01880bb0002411c03182530596188c22c845300a6013c7898607055d014e30085d90c7e187c09984828003014c8c18000811f0f7c2b382c5219a0c740f3852b0a761604167405d95be00844c2400184a6023c16280530176018c01880a5016e000429a82cb0c3e01742c5872703d21464007806100be082c10b81c716a22d4c36b8db68003023c02482c500a602ec031803103ce420c2b2843d0bb62d742be869313b6143c000408f811e014e03180310176014c074c5d90c020a74320885b0c121264311405380c602ec02980310c0223642df83bf01d2058408c825282c31764321907d0cb103a602980e911b1014e2ec82a300a502ee031803103de039c110821f058e0b0c0be876502c2002c28c857b017610dc22e851702ca397a0bec0e700920b0c1638063043e088410c81ef0062058400580bb016e00042508424800310dc28c83d70706027428b816508aa113c8288485081a2b9415c800108e2424c13e416598e60a24702416181ce0b0c0318221006218042ec8643017612642178ecf0905037e06f8b8281cf039c047d183011d039e0738030823317640d88118827f06c430085d910620aec2cf413389ba13ac7c741198c7a020207ec69f179503de6d08ae915ee123458140e98c02416a031c03100c6039e3e4800d0571037e5d9825b174d033e0528fa681930f341e7830480c7018c01880b78c0e029430f4063a30602dc1df8062816f018c162864880c7018c01882530b7e159c1ef86c50a5614ec1674063816e018c01880c90d8a180c34f82ab045e029413f85ef10de21b42cf40c98c920aac05bc031016e1b1405287a88177188c01840b78c92460c03182c104a502962dd918680c7018c0e9409d9b6e311c12d8e0880c719c41df823f01ce125202ac5b322463a345af40478b72018c8414031808e0efc018404f878a0152018c04702c200840188ad904a602dc33c804f043a0c8415c8ecf20d61a4c32a892b0a0a2b5408283e91f560d1c4dd81651e2d013e12980470062013c34380a52305013e023816100422b7404e82530cf2159c56c85470ab600c48c185d903ae013c5218b1b03d21cdc0a1806100be2ab44dd80fd02ba1a6c7fe8ad50e0212a481d8ea50f32122c7ee842908da186c56840b784a6011c018824111c61dbc8c140a58546191a047c3bf04a502262ec82a30e9d021e1388118809f013c02380310546238c2ec8161004206c44f988ab04a618dc033840f0b7208547178e21042e2eda042c56500a9013e027867080ab081c6c88bb7041e38ba027c047077d012e05b886916d5011e0188047052a012c2ec833b0e9d012e0188047052a150c02582c704a5012e0188047052a015401880471d82013c6dc8b7916f60a542ae804b00c6399c726820d03a5018e2ea907900c2198a027c031008e0a5402780558bb2014e323874e809f00c40238ec1052a0a84024855d219a013c0298575102215a41488eae80a7) (ReplayFast.packedGroup 6 0x67c0c2881c833f067c42983e9106d067e34d884d1066104c43640d1836606c416085df055203448ad4181810201240ac8181031325140c2c69b006e244438388f0830305642f9867900922f2c0d6869702f721bc42884131069020633c918301020ae434983172036022c1dd8476810319e45e5853b0a6614ac3ee80ad0ace17bc2f9864d010219540bd817d903620640d6417ba14e20d441981ac811719e45e5853b203d02068c1867917961a8434f853b0fba02b4024837f1ea202c47a481ab20360564040818f10de206c0659147006e20d4045839b099105d60ba86790ca62ab20bac92b0fba017c0ba865509a205743e787fe82eb13f43ee805f084e2a2c3ff84d1024a1504082813f02ba3fb438287030f1e1eb40aa8feb08122b2205fc0bf12fd059602f898d028e255a0b0c15d0d36041425484ff024a01847b487010eae3cbc195832f06d1056633c8fe902421e6a09fc15d0b3104e67958f0b0b3104b6254854b0eed046630c854f0d61045619c8327199d03f61d0878c81e7057c3ce90c2817f27342098a5081170ebc48283bb062a022c15b86350a85022e1d7890507760dfc18a904d056d017e045882300bd027e49981471521022e02f82ed00be022c0cf9161010e14ac04f86c51f3a0e4439c83191f71022e045802100be02fc067c7dd15a902fe04580bf0042017c49586f107d102fe045802113760664067408b81160bb402f40a187a6152407e408b819e02fc050805f0346067c2858679013e1f7404580f3022a2f2c363852b0d42173c80c856e822b15844c1854f03a204544b688e512c6257c0c4842b0d36057c1ce8fcd20fd04560e888e712d225f44bd869b038503ce02f87dd013e02fc05083911f3a19944c180f31052209c0d640f39f3a195407988e712d225f44bb8f07177e1b9a079c39108d23df429586c512d220cc41a897d02b21a6c0af8fd7030225ea073c139219902fe05f80cf8fa6017a05fc1991299022e5e7805f8e82017c05f80cf037e061437a8e9f091602b418880f301ce022c08a815703a6127458b8b0707a612a4215894708221954373878b0f2205ec3be8322822b1d0402f80bf019e06fc0c280f301ce022c74f80ad0dea122c4ea899d0cb606ec4c8408b9d3e02b427b89c315fe022c53340e781e6017c0c28e9f015a12a43a081bf06221bd424580cf017e0dfc24e80e707a604540ab81d3023201240dd80a30caa1aa4208813f127504661e984f7161201244a480a3025904564ea89b31322271c34d815d02c103ce02f80cf02c9039e07380cf80be06fc0678115030a1bd474f848b015a03cc0ab811902ea1a6424e804907a612a42a880a3037604fc32d8a6882eb06fc067805f030a3a7c05680f30232074c37a848b093a012405183d309ee07b44a2412d8b56104208cc1bf01e6055c02f81851d3e02b425486f5022a033c2a88119093a05d434c8a6315ca042432d812c82eb0464575412d82f61c043c587e702fa05d2079c05f030a3a7c05686f5091606fc08a80cf023202fc4df89d101e6266a08ac0cf037e046402f837f022a02b425481850dea122c0968157034e074c24e81c900921a641e984a90aa2028c0dd813f0caa104449b41c987a613dc25485510092028c0e481ed882219547e78b04839324e40e4892483a7055c18741c98d3a04fa0d3c1570dea122c2a880490146127457586990c32106c572412d830a1bd4245805f022a02b408c80cf037e02fc4df812d13a201240dd864b11e104b61e98551020a05543c887950efa1c244e881a7131d033e0df855f00be142c3a081c903a6033c0d186e10dea02b424e84a909ee04b457d8a65126a2bc4084865b069e0fcc13c803703da1e2a096c1f107d202dc32a806907863c9416389e4819f06fc0e981570392157c02f850b0e820dfc08a80ad062212a427b81a30dea033c49a822315f61a6424e8ab5006e2bc41d2812c819f033c2e081f114f107b63399102825b19cc09383f309ae1b8c86d87150fee04b40c141d3817e1d044e041c982321d0457041bf8e8204640c28979037e017c74f80ad07a61d040e48623080e358a0dfc11912ed06160d1805e82fb1ac422084c08267055c1a841198eda017a05fc119017e221c4a3411980be066c74f80ad017e04cc58b876d130a04148d2848b21ae2bb41e987b90a420464024413381ce02fe05f838500be066c8d286e91cf603640c240bf8a72017c0cd8e990a5a407c3b68ec91d3e02b4254853f234a122c3a0837f039202fc2228935128a1a64473893107a601240518923126e057409f40bf895213e40df81d3020a04cc0be855f009200dc5728a4715660e7c05f4133820a01240518aeb07a63fd409987910a4217f20e9c623080e3e1c4bb41bf8abe25e40df869915c22ad401b8673024a0e7c0248af114920fcc80a8eaa837f157c5798a4b152a2b8c0248ab707e60ea411b8673024a057426b875d012905f61e98ff50f221e543be8709034e0122079c65b037d02fe215823710ed02863a08978810f1294830405f899e008456f83870e82133c1a18021017e017c0438887033e116c2848acb13762b540ab855f00422b7434c80370ce6049c2548ac915a213dc86e405f897a133c010805f01e62b5433580a081e700847be855515a9017e26780bf03da1d0401081d303e6195450e80a300be)))) (q (q (ReplayFast.packedGroup 6 0x574159881315f61d6c0a98ec480973d242c68197006b1fbc0c640058d960012006c1f7125500160028003001a037c4a3400d800a000c4c2867d00422b7c1bf8ac502ba151401c8f250f8a143c5878aed0b321c14381878f0f5a05547ad8409092202dc88b905f13a50016001800d000a0dfc3658ac4801b0014365800300be01242518037001a274c1ce81271f5205fc386906302021c0c32a87e11e922bf40a98947033a3b52006c00311c2237c006800300be128c02480350073195433590a7015900d60ae869b1e92425429a839b05661e3457e802d8eb6054c292400d80ae251a002c00300be094a001c00300420ebc02f84d08007000c002909b06321f54859871317621ce48c1400580be17b44558679000641ac33c80030f623d52001c00d0fba02b41bf800500be000c016804b0f0e00d44f68ac1112e24844b389ad0a9616bc27c81050246055c55880691fd900d6002800d06fe1f740568003005a012c3c380391efe1a8429b90cd00de173c3e480350fb6039c321830d06123d442c684dd03ae120c0308081078500e6481886312aa262c4ec85af016e01a450c402d800600341bf8005005a248c3ee80ad06fe00e44f8896b1502018c4d840398fba02b41bf805f00b225a401b8063135d00c61fd81c080070034002805f007200c403790cd1efe1f242e785370d42016c3ed80e70c860c2c18683091ea2163426e81d720fa120c0248061000611846a5890e80c30eec07182b680b70034018806f219a1f243c380390fba02b433c837f00be3fa40338121052619a40ec85b70b72434c2c6805b05b2077c32f903f0786241415b8dc9066a200c25c83d51c2a370c12a8e34806300e40068005005a01843ee80ad0062017c04589431236243c477869b0e0d022e3ee80ad00be022c5518a031302018c4e7408b80c21f74056803100be1a6c05f4081a09e04f2030c05f128219e47f48121230618ec31b87dd015a017c0308081154626040a389ce81033d44287918304d2017c574803712fe058485a406180be0182018c05f120e059450a402d801a00c401640618caa3bac853882e807300343ee80ad000a00e403790cd1efe012c3e485cf0a6e1a8401a80e70c860c347a8858d09ba075c241848b0a8213d42b687ab0eae0124030894511e203f448840618a8213d42b687ad0e0604fc4ad87c3129900d63c390cd00de1f74056867906fe3fa40338121052619a40ec85f10b6e16e4869858d00b60b640ef865f207e0f0c4828335056e372407188030972368401a8dc0807302a401c800d000a01844a28185009101863ee80ad06fe0184040808b013e143c7a8865507d2260a030c05f00b2012401b812506a6018406840a9801a00e4016c197230619e45e586a10a76406c34985cf005900e600687dd007200c433c8fe9015a19e45e5812111e22064168815f006e24dc498839d024e444a01cc00d0cf22f2c7f481210fba02b41bf8005006200e4040812302be022c04f82d1111e20dc1a98138813f260c0af8123013e01a4047408b92a6051c4f5408180be269c16e894f024a0d4c0ae81388073017c02c8121006e0d4c01c812500c220cc1684039806e00e4091815f073a018408f897b092225da01cc037137e25340b089c4806300340028162801b017c045800d00722aaa006c00d00be022c4538685000a0b3416b86a307f23ba417c81a521a628740408df5054600c43f290910b6602a2018c7870cd20c34018808081170034045873700be0b8a045c92b001a001402f808b0a3e02c428784d10ffe02ec7a840b180be134425d87ff13762b2403480b6810302040ad408b801a0014025c2b5219a075c0a1400d80be2b644958679000a00340f38a8d12ea04943ee8ad70272194c025406386a6018a006c05f09a2001402f84bb15160d4c09286790ca62ab403080ce800b0034002806f8d0a0ae4349830d21a500160068685000a2f2c350869f0d2e1e1c0ac837f0bde17cc7da806f009202c40bd817c80df1a145e5853b00dd0016006868500be022c079800515a62b6c2a5817502e103f60af80fc82e3017c4dc892901e62b4c19281ef05de25c40d2810507d2018c05b815702e219541ae87050fca11443a8878f09c22b1c3b481551fea016c0ea8c8e800b003404580f300be05d42f687ff0e6e0ae41718669000905d6045800d0dca2e12079c66b0a0a1f92045c05f0be6022a002c067000a24ac02f84d1027e1c0475290c31375019e0338a830241022e2f684b70359020633282da801b017c04080f30fba02b404582b90caa0c5c0bb800d108e20bc1f48814801b056404582b9062e0c34334837f0cf20ae4024805f230640d423b83bb001a2f2c0ba85d907f9022e3ee80ad06fe017c0458181108e20bc44a8883028e20520c0c5f30bde19e402f81751795022e2f78679179614ec3509183011600b6016864282eb235478e40f380be02040798679057219543ee8ad30ca6017c5558929214e25c2079c08100be229c4528614810305d43ee80ad06fe020407982b90caa0c5c0bb8923135e0fa44b441778cf21a4c2708bcb203614ec8c1818f077605da079c08106fe17cc2f7867917962264058c89b1e3902063ee80ad00920204058815903020ae432a818901e6429c4c140f3a14e03464a680f312b502c604087dd015a0124058865501a2) (q (ReplayFast.packedGroup 6 0x122c5358a650c321a6425480a30836116c534401f94c200844ae4019802e00640074017802e029c3b3401780fa007c82585950b0e18840908017004a20ac5e7824f010a0b1c038401f82420f2c00b8595005216742c7858709320324240808b0c822f3c30f84650196007a053c1210a16125c09085950b0e017c24e86110192120430e86790dea194c06580d5054a1a1a038c1c70b2a161c02d862500e1007e024801f0052009400b908b024216542c3882b10de187c230889a810b012400b85870d0e0adc00181ca80fb22ac010883480e301242ca80250ea64174038824e80cb116473f4063915200844194047808e35c41448c60808f0a3c1418c628077018c03e856b0e6e001401d8095003a01640ab85050cfa151c02380a7224e13f409184d502063fb4375842d026601941ac870301560b2c3d682c71df60f0c24580ef010a161429a83ad162d029e283805080c7011c4c14051829204bc33e80d2808f15ac016856b005e018c2b584a3000a018c1d986cb0a8a15ac89488e111be274c33e850502ae01bc14986930152251c27e810302461edc02881331fda1c0c1ac80ab00ca1eb41658f5b123a0b1c0ed80811f6a122c57683c301de1a942498491010a2bf488b85850862011c05340a98cfa0c94097814903d6034a031c56b00c5029e0538803039e0b841be40a19e46115a038c299052e01c2048c62b05a9023e2f5870302de10e40aa408b818a061a029c053122101e603c814c81132f3c1654063805a205a030c00305d9011e241848507f61d3a01dc2d7067a018c0018377095e19ac0798089008e0182002c07d179e02b40508109003a15ac02c815702d6001401d88090a6a022c5548127074e05fa045c0ad02120eb415380368077007402c815702d62c5c00e8059012200da002c01d00b2055c05680a102d6022c01d91270ffa001400e80590246055c0b5856b021213d42a38f4f011e1bac1f487050e060d6432a878f0f5a0b2c0aa8efb08a210245774005803a016409181570ab61ae41f480050caa0e6457540a18116027e03e8095979e44a2049c19d0781024627a812707561cac2458fd50e1e1bf438685eb09520cdc2b59127020a2d140aa814105960f4420180650fe62baa044cbcf1dd2439c03381e101123f7c150824900e23baa03ec56b005d01664e986cb13a100ee0ce812f1e322ebc07d8f76803b00745e78054803b00ec00e80211559015600e8090807715ac00e836500a9007600e8093007500ae1a580368037016c1e0400f801e006c015403b803a00ec02c8193025615ac2588a370a6a0b2c2b2802d225238fc01b405982220072017c05b000100760178bcf00b2022c017801d032e01f45e580f10a021b1432786830182030c81682a50c8618041fe804880fb022c198802e80b315ac02ac059000100be010912b032e022c2a3856b00fa0ecc08791a71cf60484276912509fa00dc8948535222e040c7f986f90df61bf43f887030f5e148c7ad802f0916124404a88df15da2bf402a80b4812b19cc1d48f3880fb01f4892808b006e44a41c48ac50d962b0a03ec08b032e15c4754805b077a0b1c098405580fa0152048c0212255022e2b5802c808f087402340818bde0b4a03ac48d014101be33b841c80cf000c76e406380060dea030c003063d016e001838480b3000c1c0404b800612ca015c02b022d00e62718168806b0bfc1814031985a14f2016c0030001001e2fa8424800b13fc21187010e0a1bf43c784a9020a05543cb84050281000e02f80051622001c001805f000a2c4a003c00300be094c02f8005005a00d44a0837f157e27340af83a512fe28a446788d30d32157c289811301be2c2c01b84a90ce6049c0ce80f5021a012c02d8ae909ee001c3fa87f70ff61d6409686e3171e03f404a83f307ea0fdc0c18239047602cc37686ef079215fc08c400780be2ba45148abf139a00dc3398b0b0952144c2a983a511a2235434c855f08f618a401880bd000e1de402c8b03224600e202dc19d17623cdc18c8f4880b3049c254815f09ee0fcc37190db0e1e11d40c14007858a18a401b815f074a1a642af805f1d4a1d5c3cc8183012a11d411a8b03055a126c27681a9000d00c634c805f157e27341d280370ce611ec314819d0a26154c46888d50abe294411b8eb1078621dc58182c7085202e47c982e509120a7c018404b945219cc58584a90aa6057c1d288d10d32157c3f387ed1d4a1d5c3f887990efe060c07e847b0156294431484751606448c03a803985ca0f5457b848b0146053c223403580be25fc2a9837f157e27340af83a51452170480b87d1015a1c340808703235e43e457b402d800a017c01686cd15b100b602f8005005a234446a8056805b000c02f825300be00144a08005032e017c4bf8a2906fe2afc34c803908e600d4528803707460acc409802d15ed00d609b867d068a3ddc1868034800b000c02f8253000a000c58b804b022602b42a084f50952037c02c837f000a156c4c18ac313a200dc0ae869d074a19cc04881270e5a0cdc386872b08de0fc43bb848b01d22c1202cc04b000a237446d805680970014024837f0006260c58b8ac3128a151c02589d1074a28943e8870d0072054c38187e115f5012e0018005162e0dfc561869d1306151c4a2804900723d240258037073e016484a8a5280b3) (ReplayFast.packedGroup 6 0x187c01586010c06181c009804b225e14142ac80a100b6007400c80270776033400780290a6a0b041cb82ca801f005c0228559002a05b4046800e80532cac5b18b7d165d009e00c801d00b61b4c0018013225e029430f86070c02004436d83c3002e01140038003002a017c06582af0a6a09dc189819d01f1006600986d3000644bc00e84c5014a004402d8505000e1564050861f0c0e181430086db0092118c00c8613004e035c00b86af0056000c00a805f055e14d4595831301fe1bcc1788029050e09ec6be40299b120a1463340278a0a000c00385590142179a00cc0070da6000c009912f0ab2029430f8605003a1314231805f0022141405086070c0200ac36d8049002a0eec16382cb03720b143d380eb0032036429a8f0503d2011c5d5401d80be0294008805b09461b4c0018013225e141400385590142187c303802b0db601248a7850308ba00741dd82c7059607040dc83671f8618c200ec01700060054309801d01fe0c4c014802704b6095c5a54027882a2c8a00ec6f305ee184c17882f30039004e02d80a50c3e181c301801100561b6c3698003002600c41ad803e8027000c052861f0c02181c15c801100be004c29a8033094600d47a486050c0600ac0038049002a18b405680050212123c1b8803908be009c1dd82c11daa0b2c40086308073005c01e8038804f010401386af0cb61aec58a4033a32e07141554013806a3d2415c80a50c3e1804008802b000e0124001805f002600cc24785d32052465c0e286d50c62128c0a9877104ae01f2019c0a50c3e181c301801100561b6c02d8031802e00cc7a482b9000e01240018015007e137c1be81670061004e00b803d0db61b4c0038003002a016c1b88013062639c41a7811a8027005c003862d006a00f4052861f0c0a180c300801100561b4c0248003002a017c1b884a3015a0424009804d08be00e601c84d90d1d004e15c9001038a004c2c682e8809b01041438c9f07620bfc670404197d6096c6524035802e00f415c80a50c3e181c301801100561b6c36980070092000c00a805f00b6128c0208313015a04241be804d133e02142c6811b038a088465c80351929013673882e9196232e400982ff20023252020c0171e920ae40038049000600541b8816705f600cc01f84df006300c422e804d00e2073c08b811d077601e4048403f8f8a3d5408d403d89b6139a018c04900060df4247852d02ce3c4408e86bd023600fc03883bb02a100a65948b4704c22d8200ecc9504ae2f7a008c0170db6187c2cb860102e5001e00380290785001e00380030062005c014800706362a3c00883db00060054009807f009201041ca803d00be0f5401d8037069a0bb400e4041802e00a400386230006005402f806107b60c6c54780110026010403f82ed1a9618c2030c0290006001c1e18031a32e0ae2014c05f00620f54014805f00c20224318803107aa00f41a6801d894613f43e08103003a1bac02c408987761082018c05f00c20eec01884210c6100c6018805f00c200f408184a28063001c0448a8f00060c6c1b1805f00c20eec31180490ba2337c66a8be9196e164c66684a3064e028c0184089800e000c02f80610ba60eec01e862300920ae47a485b9038a0db40e58fdb0b1a1b5431880890b26062c2e540898006001c02f8061057216e40e5808b1e92174c1b686d50c6207142c68fdb077600f431180890956338c66682f519a90226024803701560d34044408b8a0a0baa044c77104ca32f2003c007007b016c001805f012a29c2015c00300be185a003c05b179e00ac21080490c4600ac003805f094602c43188359037236b41f78395083e0d9a003c02b00b6188c02f804900c2128c3e080a7078606740038dad07aa0e5400e808900b1001e02f805b005601841658623014e02cc1e1819d06e60dd41b780030102128c045803d083e032c071822d0466123c054800719421dbc34480f7090a121c294833f037a00dc002834d1281022e00b80150092022c266872505e61ca43bd811b00de199c09a40b380c200ac21080b18056188c02482b700be128c0018f1b066a040c31840a78006012405382b706720bf419a84211e35029e1b780a68113040c27e86ea8057016c02f82c701120eec02f8049037202c41ea803b005633b2058c04903720eec3118cf8815701241ca810709e502a65a78b4d05e62cca053c0a7083e02a40558267072630c2055ce1d05e23892054c2610a21029e15882f681172d2441c8b24810b0ae405291951e4901f66548283198501c60ee86f280632bdc014c03b006d009e0188c391b3100561768015115200a401080268053005445880211075009e3668836804706cc0d788d8802b21cc00a8027004600541e180db22b5009e0d780490b2e06cc2c4861f056d008e011804900e200a402f885d10ae1b2c176886080471e1c01b4015802e166c2cb8027002a008c2c481e3006e012403882c710b101c60d781b1036a06e41a58da9066635d2014c00103460f0200fc01f004a266c04f8a7103363a7c04f8a71004a266c0cd8029122e027c538805f023621946444029804a266c04f888714e1009600f895d02ae009448b895d0092027c53886e103461db453588651f4a298c27c8a6507a6028c3e3402582ae01241768a75013e29c40d08a1122fa42f425f8a730a7e))) (q (q (ReplayFast.packedGroup 5 0x13dc29c8ad107e606647d28acb085625cc2a6855f0952142c2b980970a5a1a6403986b7069202bc4f48191155a00dc006815d024a436a00ec6cd012d004e02e856102f2018c00e801b0a16169c04b86990d9a013c4b98acb02ae008400684f9011e3d94386801f202e3f541c783ad006e019c34a8ee9148609247a481e10025008628585a7159612a42b0845b010e07345688ac9006e10ac1f984f70ce6065200ec5551ef23a7c07680e31efa017c28585a7003a3b5c128401d86f2012200dc97d00422b52005c00b002f00b401280370cfa19d40178b0b0f8a1954468801b0a0a0124588801f0002001c2ac802b128225fc02d8103004e00740ab8a510f6e0b1404d8705002e1d14500880506b20c1a017c6751622007c0158941004a00dc32d897f102e0fa4013402b801219d2012c97f005e00040018675179e2c4c00f8b110aa6002401386271281007600e8027001600240148b11075a154c4a087d100da042c0128101235e02b2014c00b0945009e00589cd003a065c00580090c62000402d802b0766043c8d380370c8a2c0c29a83a9069a18bc729401d80162c4a00bc0170275006e00b8fe08033005c5964013802e3baa008c0170b3d002e004847f058a0b1c00580110eda004c00c801b15ca27e403481a300be012437a8fa501ca03ac57880a31705006e004847f058a004400980190eda0b1c0d1805f0092006c5768a0700d21bd47d280eb162e188c1ff8bc68037002c37080ad001211fc1628011002600643b682c70c5e291c4ed8069016e265c0d186f501b2027200cc053128d004e23f82c50022191402f81a31ab100460d180108017068c0058011893a1bd2005c47f058a1cfc3b689850dc202b4203895b12ee25e44bd862f00e9002600482c708410026004801112a222e4311805f00d64184072800a8023004400482ca80232f3c0ce801a801722e416380090092281421a89f68013024c00b8003002a1084003819d0a2601dc00480dd100604a40a84009801e10840038003058a07bc0ce800b0a5614b402d855900a200442328009010601ec0218fc1057100262898fb1029605447aa81290011004628980eb09420a7c0a581c11eaa0f7423e858b21e5002e0078421000e06740058537087e10640db80eb053e052c8498f548017005c0f78421000e003c00890f7033a144c03b8003002a015c1b0805f058a01245e68535005619140dc801308ce0264219826d0016031c148828718c5004e210819d00ee07bc0018361058a012407580d902a23f2427284e903ca0934023800a8023144c2c58431036e119c14f81c0801f1b6c36980070092000c02f80a50022) (ReplayFast.packedGroup 3 0x15ac000805500b2055c001809f007600dc0088b1715da13ec7fd8009128d0046006800b0ad6000402a80590006027c2a3803b006e0eac26a80090c61003e006800b0ad6015400080590006027c2a3803b006e003c1d584d5054e18c40808712801f0034005856b0002000c00a800500de001c31580810022003c2ac80490a0a028402a805900b6027c01d8037162e004c0808e71054e0e9c52a82c104920452009c00d0016055c002803b006e140c57684fb1ff61c4c4a3400d802e00344dd912b002619d2006c01712e60154006401780ba1b3c006c00b002e004c02e801d001a26ec0a2801a801b00744dd91631592)) (q (ReplayFast.packedGroup 2 0x64285805f035e06cc003849f103e1d4c47180e10a11001e0d981af0a16017c003802311c6019440f40078a16018c2c88679058e0702001c00305da0016002802900190016006800b00aa001401d80370ad601240008003000e027c02c800f05960d2c0dc8009098e140c32a8101060210b2004c00d0016) (ReplayFast.packedGroup 0 0x8007000900060018000800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24282 : (runProg 6 (evenMask 217) (s24282,get4 s24282 0) p24282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h16 h30 h56 h64 h72 h78 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R (R Z5408 u56 56) u120 120),Z998,Z998⟩,⟨Z1837,(R Z6926 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z7595 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4492,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1160,(R Z5661 u126 126),Z1160,Z1160⟩,⟨Z2043,(R Z7175 u16 16),Z2043,Z2043⟩,(R u107 Z3041 107)⟩,⟨⟨Z459,(R Z4952 u86 86),Z459,Z459⟩,⟨Z1323,(R (R Z5839 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u107 Z2269 107),(R Z7308 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3451⟩,⟨⟨(R Z748 u16 16),(R (R Z5185 u78 78) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z6715 u16 16),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u113 Z2506 113),(R Z7413 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1022,Z1022⟩,⟨Z1886,Z6960,Z1886,Z1886⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7643 u30 30) u92 92),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z265,Z4560,Z265,Z265⟩,⟨Z1186,(R (R Z5698 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u72 Z2088 72),Z7196,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u109 Z3145 109)⟩,⟨⟨Z512,Z5007,Z512,Z512⟩,⟨(R Z1356 u92 92),Z6008,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2310 45),(R Z7327 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3500⟩,⟨⟨Z822,Z5248,Z822,Z822⟩,⟨Z1586,(R Z6774 u16 16),Z1586,Z1586⟩,⟨Z2522,Z7438,Z2522,Z2522⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1065,Z5546,Z1065,Z1065⟩,⟨Z1962,(R (R Z7001 u30 30) u95 95),Z1962,Z1962⟩,⟨(R Z2835 u120 120),(R (R Z7697 u30 30) u95 95),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4676,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1232,(R Z5745 u126 126),Z1232,Z1232⟩,⟨Z2180,Z7234,Z2180,Z2180⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z5047 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z6259 u16 16) u30 30),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u45 Z2330 45),(R Z7351 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3561⟩,⟨⟨Z929,(R (R Z5288 u56 56) u120 120),Z929,Z929⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R Z6848 u30 30) u95 95),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2556 113),Z7468,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4310,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z5613 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1990,Z7068,Z1990,Z1990⟩,⟨Z2971,(R Z7782 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u72 Z393 72),(R (R Z4720 u56 56) u120 120),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1292,(R (R Z5792 u56 56) u120 120),Z1292,Z1292⟩,⟨(R u107 Z2230 107),(R Z7270 u95 95),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3326⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1437 u60 60),Z6404,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7375 u16 16) u95 95),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩,⟨⟨Z980,(R Z5350 u126 126),Z980,Z980⟩,⟨Z1770,Z6905,Z1770,Z1770⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7533 u30 30),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4080,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,(R Z5417 u126 126),Z1002,Z1002⟩,⟨Z1850,(R Z6930 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2718 113),(R Z7600 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4498 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,Z5667,Z1164,Z1164⟩,⟨Z2048,(R (R Z7179 u16 16) u30 30),Z2048,Z2048⟩,(R u124 Z3092 124)⟩,⟨⟨Z478,(R (R (R Z4962 u56 56) u86 86) u120 120),Z478,Z478⟩,⟨Z1338,(R Z5852 u126 126),Z1338,Z1338⟩,⟨(R u107 Z2273 107),(R Z7314 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3458⟩,⟨⟨(R Z773 u95 95),(R Z5206 u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1573,(R Z6739 u30 30),Z1573,Z1573⟩,⟨(R u113 Z2510 113),Z7420,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1031,Z1031⟩,⟨Z1890,Z6967,Z1890,Z1890⟩,⟨Z2787,(R (R Z7652 u30 30) u95 95),Z2787,Z2787⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4574 u56 56) u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1195 u95 95),(R Z5707 u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7203,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3159 64)⟩,⟨⟨(R u107 Z542 107),Z5016,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1362,Z6052,Z1362,Z1362⟩,⟨(R u109 Z2315 109),(R (R Z7333 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5257,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1590,Z6787,Z1590,Z1590⟩,⟨(R u49 Z2526 49),(R (R Z7445 u92 92) u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1083,(R (R Z5562 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1967,(R Z7005 u30 30),Z1967,Z1967⟩,⟨Z2839,(R (R Z7735 u30 30) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4680 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z5757 u56 56) u120 120),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2203,(R Z7240 u95 95),Z2203,Z2203⟩,(R Z3263 u95 95)⟩,⟨⟨Z602,(R Z5056 u126 126),Z602,Z602⟩,⟨Z1414,Z6302,Z1414,Z1414⟩,⟨(R u45 Z2334 45),(R (R Z7357 u16 16) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3572⟩,⟨⟨Z933,Z5298,Z933,Z933⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6853 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2576 49),Z7484,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3818⟩⟩,⟨⟨⟨Z161,Z4400,Z161,Z161⟩,⟨Z1148,(R (R Z5634 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1994,(R Z7086 u30 30),Z1994,Z1994⟩,⟨(R u124 Z2987 124),(R Z7788 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z397 72),Z4923,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1304,(R (R Z5807 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u107 Z2237 107),(R Z7295 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3357⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1489 u30 30),(R Z6456 u92 92),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3633⟩,⟨⟨Z985,(R (R Z5359 u56 56) u120 120),Z985,Z985⟩,⟨Z1779,Z6913,Z1779,Z1779⟩,⟨(R (R Z2653 u56 56) u60 60),Z7558,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z5435 u86 86),Z1006,Z1006⟩,⟨Z1863,(R Z6936 u92 92),Z1863,Z1863⟩,⟨(R u113 Z2726 113),(R Z7609 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4508 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z5678 u126 126),Z1168,Z1168⟩,⟨Z2054,(R Z7184 u16 16),Z2054,Z2054⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z499,(R (R Z4975 u56 56) u120 120),Z499,Z499⟩,⟨Z1342,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1342,Z1342⟩,⟨(R u107 Z2277 107),(R Z7318 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3464⟩,⟨⟨(R u72 Z808 72),(R Z5221 u86 86),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1577,(R Z6764 u16 16),Z1577,Z1577⟩,⟨(R u113 Z2514 113),(R Z7425 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u92 92),(R (R Z5517 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1924 109),(R Z6972 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2809 u56 56),(R Z7656 u30 30),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z320,Z4586,Z320,Z320⟩,⟨(R Z1199 u95 95),Z5720,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7217 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u107 Z551 107),(R (R Z5025 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1369,Z6160,Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R Z7338 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5266 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,Z6803,Z1630,Z1630⟩,⟨(R u49 Z2530 49),(R (R Z7453 u30 30) u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4240 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1093 u86 86),(R (R Z5577 u56 56) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1976,(R Z7037 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2937 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4694 u56 56) u120 120),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1276,(R (R Z5770 u56 56) u120 120),Z1276,Z1276⟩,⟨(R u43 Z2213 43),(R (R Z7248 u30 30) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5084 u56 56) u78 78) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1419,(R Z6314 u30 30),Z1419,Z1419⟩,⟨(R u45 Z2338 45),(R (R Z7363 u16 16) u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3582⟩,⟨⟨Z958,(R (R (R Z5308 u56 56) u120 120) u126 126),Z958,Z958⟩,⟨Z1731,Z6870,Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z7503 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3825⟩⟩,⟨⟨⟨Z165,Z4452,Z165,Z165⟩,⟨Z1152,(R (R Z5643 u56 56) u120 120),Z1152,Z1152⟩,⟨Z2006,(R (R Z7137 u30 30) u95 95),Z2006,Z2006⟩,(R u43 Z3015 43)⟩,⟨⟨Z406,(R (R Z4933 u56 56) u120 120),Z406,Z406⟩,⟨Z1309,(R (R Z5819 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u107 Z2241 107),(R (R Z7299 u16 16) u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3412⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5152 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1498,Z6520,Z1498,Z1498⟩,⟨Z2483,Z7398,Z2483,Z2483⟩,Z3641⟩,⟨⟨Z990,(R Z5371 u126 126),Z990,Z990⟩,⟨Z1784,(R Z6918 u16 16),Z1784,Z1784⟩,⟨(R u124 Z2668 124),(R Z7570 u95 95),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4106 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R Z5455 u86 86),Z1016,Z1016⟩,⟨Z1879,Z6943,Z1879,Z1879⟩,⟨Z2754,Z7628,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4538 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1178,Z5693,Z1178,Z1178⟩,⟨(R u72 Z2079 72),Z7191,(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z507 u78 78),Z4996,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1352,Z5972,Z1352,Z1352⟩,⟨(R u45 Z2300 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3489⟩,⟨⟨(R u72 Z812 72),(R Z5233 u126 126),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1582,(R Z6768 u16 16),Z1582,Z1582⟩,⟨(R u113 Z2518 113),Z7432,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4184 u78 78) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1050,Z5534,Z1050,Z1050⟩,⟨Z1950,Z6980,Z1950,Z1950⟩,⟨Z2830,(R (R Z7688 u30 30) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z330 72),Z4628,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1222 u8 8),(R (R Z5734 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2175,Z7225,Z2175,Z2175⟩,(R u64 Z3218 64)⟩,⟨⟨(R u107 Z558 107),(R Z5040 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,(R Z6236 u16 16),Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3555⟩,⟨⟨Z894,Z5272,Z894,Z894⟩,⟨(R (R Z1646 u16 16) u30 30),Z6823,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2552 113),(R Z7457 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4298 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,Z5589,Z1099,Z1099⟩,⟨Z1985,(R Z7055 u16 16),Z1985,Z1985⟩,⟨Z2963,(R (R Z7773 u30 30) u95 95),Z2963,Z2963⟩⟩,⟨⟨(R u72 Z389 72),(R Z4704 u126 126),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1283,(R (R Z5779 u56 56) u120 120),Z1283,Z1283⟩,⟨(R u107 Z2226 107),(R (R Z7257 u30 30) u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3321⟩,⟨⟨(R u45 Z625 45),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1427,Z6336,Z1427,Z1427⟩,⟨(R u109 Z2360 109),(R (R Z7367 u16 16) u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩,⟨⟨Z967,(R (R (R Z5323 u56 56) u86 86) u120 120),Z967,Z967⟩,⟨Z1754,(R Z6885 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z7522 u30 30) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3847⟩⟩,⟨⟨⟨Z175,Z4470,Z175,Z175⟩,⟨Z1156,Z5655,Z1156,Z1156⟩,⟨Z2018,(R Z7142 u30 30),Z2018,Z2018⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u65 Z437 65),Z4947,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,(R Z5830 u126 126),Z1316,Z1316⟩,⟨(R u43 Z2246 43),(R Z7303 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3432⟩,⟨⟨Z724,(R (R (R Z5168 u56 56) u78 78) u120 120),Z724,Z724⟩,⟨(R Z1514 u95 95),(R Z6586 u30 30),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u49 Z2495 49),Z7406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3671⟩,⟨⟨Z994,(R (R Z5399 u56 56) u120 120),Z994,Z994⟩,⟨(R u107 Z1815 107),(R (R Z6922 u16 16) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,Z7584,Z2681,Z2681⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4074,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,(R Z5410 u126 126),Z999,Z999⟩,⟨Z1838,(R Z6927 u16 16),Z1838,Z1838⟩,⟨(R u113 Z2712 113),(R (R Z7597 u30 30) u95 95),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4494,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1161,Z5662,Z1161,Z1161⟩,⟨Z2044,(R Z7176 u16 16),Z2044,Z2044⟩,(R u107 Z3042 107)⟩,⟨⟨Z471,(R Z4955 u86 86),Z471,Z471⟩,⟨Z1327,(R (R Z5843 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u107 Z2270 107),(R Z7309 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3452⟩,⟨⟨Z750,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z750,Z750⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R Z6722 u30 30),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2507 113),(R Z7414 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1025,Z1025⟩,⟨Z1887,(R Z6961 u92 92),Z1887,Z1887⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7647 u92 92),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z267,Z4568,Z267,Z267⟩,⟨Z1187,(R Z5700 u126 126),Z1187,Z1187⟩,⟨(R u72 Z2090 72),Z7198,(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z519 43),(R (R Z5008 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1357 u92 92),Z6036,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2311 45),(R Z7328 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3506⟩,⟨⟨(R u72 Z823 72),Z5252,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1587,(R Z6775 u16 16),Z1587,Z1587⟩,⟨(R u49 Z2523 49),Z7440,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4220,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,(R (R Z5547 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1964,(R Z7002 u30 30),Z1964,Z1964⟩,⟨(R Z2836 u120 120),(R Z7701 u30 30),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4677 u56 56) u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1233 72),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2200,Z7235,Z2200,Z2200⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R Z588 u16 16),(R Z5049 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1410 u92 92),(R Z6281 u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3563⟩,⟨⟨(R Z930 u86 86),Z5291,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R Z6850 u30 30),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2557 113),Z7470,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R Z4328 u86 86),Z139,Z139⟩,⟨Z1108,(R (R Z5621 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1991,Z7069,Z1991,Z1991⟩,⟨(R u124 Z2975 124),(R Z7783 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4732 u126 126),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1293,(R Z5794 u126 126),Z1293,Z1293⟩,⟨(R u107 Z2233 107),Z7288,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3327⟩,⟨⟨(R u109 Z659 109),(R Z5138 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1439 u60 60),(R Z6420 u95 95),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7379 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3618⟩,⟨⟨Z982,Z5351,Z982,Z982⟩,⟨Z1771,Z6906,Z1771,Z1771⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7534 u30 30),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4082,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1003,(R Z5418 u86 86),Z1003,Z1003⟩,⟨Z1853,Z6933,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7601 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4499 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1165,(R (R Z5668 u56 56) u120 120),Z1165,Z1165⟩,⟨Z2049,(R (R Z7180 u16 16) u95 95),Z2049,Z2049⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z483,Z4968,Z483,Z483⟩,⟨Z1339,(R (R Z5853 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7315 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3460⟩,⟨⟨(R Z774 u95 95),(R Z5211 u86 86),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1574,Z6742,Z1574,Z1574⟩,⟨(R u113 Z2511 113),Z7421,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4160 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),Z1034,Z1034⟩,⟨(R u45 Z1892 45),Z6968,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2801,(R Z7653 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z300,(R (R Z4576 u56 56) u120 120),Z300,Z300⟩,⟨(R Z1196 u95 95),Z5712,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7206 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u64 Z3160 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z5017 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1364,Z6120,Z1364,Z1364⟩,⟨(R u109 Z2316 109),(R (R Z7334 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5262,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1591,Z6790,Z1591,Z1591⟩,⟨(R u49 Z2527 49),(R Z7448 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4237 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u86 86),(R Z5564 u126 126),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1968,(R Z7006 u30 30),Z1968,Z1968⟩,⟨(R u49 Z2902 49),(R (R Z7736 u30 30) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4688 u126 126),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1254,(R (R Z5764 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2204,Z7242,Z2204,Z2204⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z612 u92 92),(R Z5067 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1415,Z6304,Z1415,Z1415⟩,⟨(R u45 Z2335 45),(R (R Z7358 u16 16) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3574⟩,⟨⟨(R Z934 u86 86),(R (R Z5299 u56 56) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6857 u95 95),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7492 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3820⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4404,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1149,(R (R Z5639 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1995,(R Z7098 u30 30),Z1995,Z1995⟩,⟨(R u124 Z2988 124),(R Z7791 u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z398 72),Z4926,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1305,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1305,Z1305⟩,⟨(R u107 Z2238 107),(R Z7296 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3359⟩,⟨⟨Z676,(R (R Z5146 u78 78) u126 126),Z676,Z676⟩,⟨(R Z1490 u30 30),(R Z6458 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2435,(R Z7390 u16 16),Z2435,Z2435⟩,Z3635⟩,⟨⟨Z986,(R Z5361 u126 126),Z986,Z986⟩,⟨Z1780,Z6914,Z1780,Z1780⟩,⟨(R (R Z2654 u56 56) u60 60),Z7567,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1007,Z1007⟩,⟨Z1869,(R Z6937 u30 30),Z1869,Z1869⟩,⟨Z2734,Z7612,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z231 65),Z4532,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1173,(R (R Z5683 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2060,(R Z7186 u16 16),Z2060,Z2060⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨Z501,Z4982,Z501,Z501⟩,⟨Z1343,(R (R Z5865 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7320 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3465⟩,⟨⟨Z809,Z5223,Z809,Z809⟩,⟨Z1578,(R Z6765 u16 16),Z1578,Z1578⟩,⟨(R u113 Z2515 113),(R Z7426 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u92 92),Z5521,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1925 109),(R Z6973 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2810 u56 56),(R Z7657 u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4600,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1201,(R (R Z5721 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7218 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3211⟩,⟨⟨(R u107 Z554 107),(R Z5027 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1371,Z6176,Z1371,Z1371⟩,⟨(R u109 Z2323 109),(R Z7339 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5267,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1632 64),(R Z6809 u30 30),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2549 113),(R Z7454 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4246 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1094,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1094,Z1094⟩,⟨Z1979,(R Z7044 u30 30),Z1979,Z1979⟩,⟨Z2942,(R (R Z7745 u92 92) u95 95),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4695 u56 56) u120 120),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1278,Z5774,Z1278,Z1278⟩,⟨(R u43 Z2214 43),(R (R Z7249 u92 92) u95 95),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3317⟩,⟨⟨(R Z617 u92 92),(R (R Z5086 u78 78) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1421,(R Z6316 u30 30),Z1421,Z1421⟩,⟨(R u45 Z2339 45),(R (R Z7364 u16 16) u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3585⟩,⟨⟨Z959,(R (R Z5309 u56 56) u120 120),Z959,Z959⟩,⟨Z1742,Z6871,Z1742,Z1742⟩,⟨(R u113 Z2604 113),Z7507,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4454 u56 56) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1153,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1153,Z1153⟩,⟨Z2008,(R Z7138 u30 30),Z2008,Z2008⟩,(R u43 Z3018 43)⟩,⟨⟨(R u1 Z408 1),(R Z4935 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,(R Z5821 u126 126),Z1310,Z1310⟩,⟨Z2242,(R Z7300 u16 16),Z2242,Z2242⟩,Z3417⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5153 u56 56) u78 78) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1500,(R (R Z6534 u30 30) u92 92),Z1500,Z1500⟩,⟨(R Z2484 u128 128),Z7399,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3653⟩,⟨⟨Z991,(R (R Z5378 u56 56) u120 120),Z991,Z991⟩,⟨(R u43 Z1789 43),(R Z6919 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2669 124),Z7574,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4108 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1018,Z1018⟩,⟨Z1880,Z6944,Z1880,Z1880⟩,⟨(R Z2757 u56 56),(R Z7633 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z244,(R (R Z4540 u56 56) u120 120),Z244,Z244⟩,⟨Z1180,(R (R Z5694 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u72 Z2082 72),(R Z7192 u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z508 u78 78),Z4997,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,Z5984,Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R (R Z7324 u16 16) u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3493⟩,⟨⟨Z813,(R (R Z5243 u56 56) u120 120),Z813,Z813⟩,⟨Z1583,(R (R Z6769 u16 16) u92 92),Z1583,Z1583⟩,⟨(R u113 Z2519 113),(R Z7434 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4186 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,Z5536,Z1051,Z1051⟩,⟨Z1955,Z6988,Z1955,Z1955⟩,⟨Z2831,(R (R Z7689 u92 92) u95 95),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4636 u56 56) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1223 u56 56),Z5738,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2176,Z7227,Z2176,Z2176⟩,(R u64 Z3220 64)⟩,⟨⟨Z559,Z5041,Z559,Z559⟩,⟨Z1401,(R (R Z6253 u16 16) u92 92),Z1401,Z1401⟩,⟨(R u109 Z2327 109),(R Z7347 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3557⟩,⟨⟨Z906,(R (R Z5273 u56 56) u120 120),Z906,Z906⟩,⟨Z1665,Z6833,Z1665,Z1665⟩,⟨(R u113 Z2553 113),(R Z7458 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4300 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,Z5590,Z1101,Z1101⟩,⟨Z1987,(R Z7056 u16 16),Z1987,Z1987⟩,⟨Z2965,(R Z7776 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z390 72),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1284,(R Z5781 u126 126),Z1284,Z1284⟩,⟨(R u107 Z2227 107),(R Z7261 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3322⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1430,Z6352,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7368 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3595⟩,⟨⟨Z970,(R (R Z5336 u56 56) u120 120),Z970,Z970⟩,⟨Z1755,(R Z6892 u30 30),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z7526 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4472,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1157,Z5657,Z1157,Z1157⟩,⟨Z2022,(R Z7149 u95 95),Z2022,Z2022⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4948 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1317,Z1317⟩,⟨(R u43 Z2247 43),(R Z7304 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3433⟩,⟨⟨Z738,(R (R (R Z5174 u56 56) u78 78) u120 120),Z738,Z738⟩,⟨(R Z1515 u95 95),(R Z6588 u30 30),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u49 Z2496 49),Z7408,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3672⟩,⟨⟨Z995,Z5403,Z995,Z995⟩,⟨(R u107 Z1827 107),(R (R Z6923 u16 16) u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),Z7586,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4076,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1000,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1000,Z1000⟩,⟨Z1841,(R Z6928 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2713 113),(R Z7598 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z186 72),Z4496,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1162,Z5663,Z1162,Z1162⟩,⟨Z2046,(R Z7177 u16 16),Z2046,Z2046⟩,(R u107 Z3044 107)⟩,⟨⟨Z472,(R Z4960 u86 86),Z472,Z472⟩,⟨(R Z1330 u30 30),(R (R (R Z5848 u56 56) u120 120) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7310 u16 16) u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3454⟩,⟨⟨Z755,(R (R (R Z5189 u56 56) u78 78) u120 120),Z755,Z755⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),Z6725,(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2508 113),(R Z7415 u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z5494 u86 86),Z1027,Z1027⟩,⟨Z1888,(R Z6962 u30 30),Z1888,Z1888⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7648 u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u72 Z277 72),Z4570,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1190,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1190,Z1190⟩,⟨(R u72 Z2093 72),Z7199,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z522 43),(R Z5010 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,Z6042,Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z7330 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3517⟩,⟨⟨(R Z826 u78 78),(R (R Z5254 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1588,(R Z6777 u16 16),Z1588,Z1588⟩,⟨(R u49 Z2524 49),Z7442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1068,Z5551,Z1068,Z1068⟩,⟨Z1965,(R Z7003 u30 30),Z1965,Z1965⟩,⟨(R Z2837 u120 120),(R Z7703 u30 30),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u72 Z336 72),(R (R Z4678 u56 56) u120 120),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u72 Z1235 72),(R (R Z5749 u56 56) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2201,(R Z7238 u92 92),Z2201,Z2201⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5052 u56 56) u120 120) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1411 u92 92) u95 95),Z6296,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u45 Z2332 45),(R (R (R Z7354 u16 16) u92 92) u95 95),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩,⟨⟨(R Z931 u86 86),(R (R Z5294 u56 56) u120 120),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6851 u30 30),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2558 113),Z7480,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3810⟩⟩,⟨⟨⟨Z141,(R (R (R Z4354 u56 56) u86 86) u120 120),Z141,Z141⟩,⟨Z1111,(R (R Z5628 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1992,(R Z7073 u30 30),Z1992,Z1992⟩,⟨(R u124 Z2976 124),(R Z7785 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z395 72),(R Z4911 u78 78),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1301,(R (R Z5798 u56 56) u120 120),Z1301,Z1301⟩,⟨(R u107 Z2234 107),(R Z7293 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3328⟩,⟨⟨(R u109 Z660 109),(R Z5142 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,Z6440,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7383 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3620⟩,⟨⟨Z983,Z5355,Z983,Z983⟩,⟨Z1774,(R Z6907 u92 92),Z1774,Z1774⟩,⟨(R Z2651 u56 56),(R Z7535 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1004,Z1004⟩,⟨Z1856,Z6934,Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7602 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4500 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1166,(R Z5670 u126 126),Z1166,Z1166⟩,⟨Z2050,(R Z7182 u16 16),Z2050,Z2050⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨Z488,Z4969,Z488,Z488⟩,⟨Z1340,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1340,Z1340⟩,⟨(R u107 Z2275 107),(R Z7316 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3462⟩,⟨⟨(R Z775 u95 95),(R Z5217 u86 86),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1575,(R Z6748 u16 16),Z1575,Z1575⟩,⟨(R u113 Z2512 113),Z7423,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R Z4168 u78 78),Z35,Z35⟩,⟨(R Z1036 u92 92),(R (R (R Z5505 u56 56) u86 86) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1913,Z6969,Z1913,Z1913⟩,⟨Z2804,(R Z7654 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z315,(R Z4582 u126 126),Z315,Z315⟩,⟨Z1197,(R (R Z5713 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7215,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u107 Z547 107),(R Z5019 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1365,Z6124,Z1365,Z1365⟩,⟨(R u109 Z2317 109),(R Z7336 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5263,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1592,(R Z6797 u30 30),Z1592,Z1592⟩,⟨(R u49 Z2528 49),(R Z7449 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4238 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1090 u86 86),Z5572,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1969,(R Z7012 u95 95),Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z382 72),Z4692,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1255,(R Z5766 u126 126),Z1255,Z1255⟩,⟨Z2205,Z7244,Z2205,Z2205⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1416,Z6308,Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R (R Z7360 u16 16) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3575⟩,⟨⟨Z941,(R (R Z5303 u56 56) u120 120),Z941,Z941⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6863,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7493 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3821⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4406 u56 56) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1150,(R Z5641 u126 126),Z1150,Z1150⟩,⟨Z2000,(R Z7109 u30 30),Z2000,Z2000⟩,⟨(R Z2997 u126 126),(R Z7792 u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u72 Z399 72),Z4931,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1306,(R (R Z5813 u56 56) u120 120),Z1306,Z1306⟩,⟨(R u107 Z2239 107),(R (R Z7297 u16 16) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3384⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5150 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1491 u30 30),Z6476,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R Z2457 u16 16),(R Z7393 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3637⟩,⟨⟨Z988,Z5368,Z988,Z988⟩,⟨Z1781,Z6915,Z1781,Z1781⟩,⟨(R u124 Z2662 124),(R Z7568 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R Z5449 u86 86),Z1008,Z1008⟩,⟨Z1875,(R Z6938 u95 95),Z1875,Z1875⟩,⟨Z2742,Z7614,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,(R Z5685 u126 126),Z1175,Z1175⟩,⟨Z2076,Z7189,Z2076,Z2076⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨Z505,Z4985,Z505,Z505⟩,⟨Z1350,(R Z5868 u126 126),Z1350,Z1350⟩,⟨(R u45 Z2298 45),(R Z7321 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3467⟩,⟨⟨Z810,Z5224,Z810,Z810⟩,⟨Z1579,(R Z6766 u16 16),Z1579,Z1579⟩,⟨(R u113 Z2516 113),Z7429,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z5527,Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R Z6974 u95 95),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2827,Z7669,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4608 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1203,(R (R Z5728 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7219 u95 95),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3215 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5032 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1383,(R Z6233 u16 16),Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R Z7341 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5268,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1634 64),Z6812,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2550 113),(R Z7455 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4248 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1096,(R (R Z5583 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1981,(R Z7053 u16 16),Z1981,Z1981⟩,⟨Z2946,(R (R Z7746 u92 92) u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z387 72),(R (R Z4696 u56 56) u120 120),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1279,(R (R Z5775 u56 56) u120 120),Z1279,Z1279⟩,⟨(R u43 Z2216 43),(R Z7253 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3318⟩,⟨⟨Z618,(R (R Z5091 u78 78) u86 86),Z618,Z618⟩,⟨Z1424,Z6332,Z1424,Z1424⟩,⟨(R u109 Z2356 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3587⟩,⟨⟨Z960,(R Z5312 u126 126),Z960,Z960⟩,⟨Z1743,Z6872,Z1743,Z1743⟩,⟨(R u113 Z2605 113),(R Z7512 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3842⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4456 u56 56) u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1154,(R (R Z5649 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2012,(R Z7140 u30 30),Z2012,Z2012⟩,(R u43 Z3019 43)⟩,⟨⟨(R u1 Z414 1),Z4939,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R (R Z5824 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u43 Z2243 43),(R Z7301 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3418⟩,⟨⟨(R Z696 u30 30),(R (R Z5155 u78 78) u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1501,(R Z6552 u92 92),Z1501,Z1501⟩,⟨(R Z2486 u128 128),(R Z7401 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3656⟩,⟨⟨Z992,(R Z5380 u126 126),Z992,Z992⟩,⟨(R u43 Z1792 43),(R Z6920 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u124 Z2674 124),Z7576,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4114 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1019,Z1019⟩,⟨Z1883,(R Z6950 u30 30),Z1883,Z1883⟩,⟨(R (R Z2781 u120 120) u126 126),Z7639,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z247,(R Z4546 u126 126),Z247,Z247⟩,⟨Z1181,(R Z5696 u126 126),Z1181,Z1181⟩,⟨(R u72 Z2084 72),(R Z7193 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z510 u78 78),(R (R Z4998 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1354 u92 92),(R Z5992 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2306 45),(R Z7325 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3495⟩,⟨⟨(R u72 Z820 72),Z5246,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1584,(R (R Z6770 u16 16) u30 30),Z1584,Z1584⟩,⟨(R u113 Z2520 113),(R Z7435 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4196 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,(R (R Z5538 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1956,(R (R Z6992 u30 30) u92 92),Z1956,Z1956⟩,⟨Z2833,(R Z7693 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u72 Z332 72),(R Z4644 u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5739 u56 56) u120 120),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2177,(R Z7228 u92 92),Z2177,Z2177⟩,Z3237⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z6257 u16 16) u30 30),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2328 109),(R Z7348 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3559⟩,⟨⟨Z907,(R Z5275 u126 126),Z907,Z907⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R Z6839 u30 30) u92 92),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R u113 Z2554 113),(R Z7459 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4306 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,(R (R Z5594 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1988,(R (R Z7059 u16 16) u30 30),Z1988,Z1988⟩,⟨(R Z2968 u60 60),(R Z7778 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u72 Z391 72),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1287,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1287,Z1287⟩,⟨(R u107 Z2228 107),(R Z7263 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3324⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1435 u60 60),Z6356,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7373 u16 16) u95 95),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3596⟩,⟨⟨Z971,Z5347,Z971,Z971⟩,⟨Z1756,(R Z6901 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R (R Z7531 u30 30) u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4474,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1158,Z5658,Z1158,Z1158⟩,⟨Z2028,(R Z7173 u16 16),Z2028,Z2028⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u65 Z446 65),(R Z4950 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R (R Z5834 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u43 Z2249 43),(R Z7305 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3434⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1518 u95 95),(R Z6620 u95 95),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2502 49),Z7411,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3675⟩,⟨⟨Z996,(R (R Z5404 u56 56) u120 120),Z996,Z996⟩,⟨(R u107 Z1828 107),(R (R Z6924 u16 16) u95 95),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R (R Z7588 u30 30) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4078,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,(R (R Z5414 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1849,(R Z6929 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R Z7599 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4497 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1163,Z5664,Z1163,Z1163⟩,⟨Z2047,(R (R Z7178 u16 16) u92 92),Z2047,Z2047⟩,(R u107 Z3045 107)⟩,⟨⟨Z475,(R Z4961 u86 86),Z475,Z475⟩,⟨(R Z1333 u30 30),(R (R Z5849 u56 56) u120 120),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2272 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3456⟩,⟨⟨Z772,(R (R Z5204 u56 56) u120 120),Z772,Z772⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z6732 u16 16),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2509 113),Z7419,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1028,Z1028⟩,⟨Z1889,(R Z6963 u95 95),Z1889,Z1889⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z7650 u92 92),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z286 72),Z4572,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1193,(R (R Z5704 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2096 u120 120),Z7200,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z531 43),Z5015,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1361,Z6044,Z1361,Z1361⟩,⟨(R u109 Z2314 109),(R Z7332 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5256 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,(R Z6784 u30 30),Z1589,Z1589⟩,⟨(R u49 Z2525 49),(R (R Z7444 u30 30) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5555 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1966,(R Z7004 u30 30),Z1966,Z1966⟩,⟨(R Z2838 u120 120),(R (R (R Z7733 u30 30) u92 92) u95 95),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z352,(R (R Z4679 u56 56) u120 120),Z352,Z352⟩,⟨(R u72 Z1244 72),Z5756,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2202,(R Z7239 u30 30),Z2202,Z2202⟩,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z592,(R (R Z5053 u56 56) u120 120),Z592,Z592⟩,⟨(R Z1412 u95 95),Z6300,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2333 45),(R (R Z7356 u16 16) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3569⟩,⟨⟨(R Z932 u86 86),Z5297,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6852 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,Z7483,Z2575,Z2575⟩,Z3811⟩⟩,⟨⟨⟨Z150,(R (R (R Z4356 u56 56) u86 86) u120 120),Z150,Z150⟩,⟨Z1114,Z5631,Z1114,Z1114⟩,⟨Z1993,Z7079,Z1993,Z1993⟩,⟨(R u124 Z2986 124),(R Z7787 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z396 72),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1302,(R (R Z5803 u56 56) u120 120),Z1302,Z1302⟩,⟨(R u107 Z2236 107),(R Z7294 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3351⟩,⟨⟨(R u109 Z663 109),(R Z5143 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,Z6452,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7386 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3632⟩,⟨⟨Z984,Z5358,Z984,Z984⟩,⟨Z1778,(R Z6908 u30 30),Z1778,Z1778⟩,⟨(R Z2652 u60 60),(R Z7536 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5431 u86 86),Z1005,Z1005⟩,⟨Z1859,Z6935,Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R Z7608 u95 95),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4506 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R (R Z5676 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2051,(R Z7183 u16 16),Z2051,Z2051⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨Z489,Z4974,Z489,Z489⟩,⟨Z1341,(R (R Z5859 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7317 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3463⟩,⟨⟨(R Z776 u95 95),(R (R (R Z5218 u56 56) u86 86) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1576,Z6758,Z1576,Z1576⟩,⟨(R u113 Z2513 113),(R Z7424 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4170 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u92 92),Z5515,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1918 109),Z6971,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2807,(R Z7655 u30 30),Z2807,Z2807⟩⟩,⟨⟨Z318,(R Z4584 u126 126),Z318,Z318⟩,⟨(R Z1198 u95 95),(R Z5715 u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7216,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u107 Z548 107),Z5024,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1367,(R Z6140 u95 95),Z1367,Z1367⟩,⟨(R u109 Z2320 109),(R Z7337 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5264 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z6800,Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R Z7451 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4239 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u86 86),(R (R Z5573 u56 56) u120 120),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1975,Z7031,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4693 u56 56) u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1275,Z5769,Z1275,Z1275⟩,⟨Z2206,Z7246,Z2206,Z2206⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z615 u92 92),(R (R Z5071 u78 78) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1418,(R Z6312 u92 92),Z1418,Z1418⟩,⟨(R u45 Z2337 45),(R (R (R Z7362 u16 16) u30 30) u95 95),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3581⟩,⟨⟨Z957,(R Z5305 u126 126),Z957,Z957⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6869,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7502 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4408 u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1151,Z5642,Z1151,Z1151⟩,⟨Z2002,(R (R Z7128 u30 30) u92 92),Z2002,Z2002⟩,⟨Z2999,Z7819,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z402 72),Z4932,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1307,(R Z5816 u126 126),Z1307,Z1307⟩,⟨(R u107 Z2240 107),(R (R Z7298 u16 16) u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3388⟩,⟨⟨(R Z693 u16 16),(R Z5151 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1497,Z6484,Z1497,Z1497⟩,⟨(R Z2482 u128 128),(R Z7395 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3639⟩,⟨⟨Z989,(R (R Z5369 u56 56) u120 120),Z989,Z989⟩,⟨Z1782,(R Z6917 u16 16),Z1782,Z1782⟩,⟨(R u124 Z2663 124),(R Z7569 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1009,Z1009⟩,⟨Z1876,Z6942,Z1876,Z1876⟩,⟨Z2751,Z7627,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z237 65),Z4536,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1177,(R (R Z5689 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2077,Z7190,Z2077,Z2077⟩,Z3105⟩,⟨⟨(R Z506 u78 78),(R (R Z4987 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1351,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1351,Z1351⟩,⟨(R u45 Z2299 45),(R (R Z7322 u16 16) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3488⟩,⟨⟨(R u72 Z811 72),(R (R Z5231 u56 56) u120 120),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1580,(R Z6767 u16 16),Z1580,Z1580⟩,⟨(R u113 Z2517 113),Z7430,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4182 u78 78) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5528 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1943,Z6978,Z1943,Z1943⟩,⟨Z2828,Z7683,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z329 72),Z4626,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1206,(R Z5730 u126 126),Z1206,Z1206⟩,⟨Z2155,Z7223,Z2155,Z2155⟩,(R u64 Z3216 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5038 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1385,(R Z6235 u16 16),Z1385,Z1385⟩,⟨(R u109 Z2325 109),(R (R Z7343 u16 16) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3553⟩,⟨⟨Z883,Z5269,Z883,Z883⟩,⟨(R u64 Z1643 64),(R Z6820 u30 30),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2551 113),(R Z7456 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4294,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1098,(R Z5586 u126 126),Z1098,Z1098⟩,⟨Z1982,(R Z7054 u16 16),Z1982,Z1982⟩,⟨Z2952,(R (R Z7772 u30 30) u95 95),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z388 72),(R Z4702 u126 126),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1281,(R Z5777 u126 126),Z1281,Z1281⟩,⟨(R u43 Z2225 43),(R Z7255 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3320⟩,⟨⟨(R u45 Z622 45),(R (R Z5097 u78 78) u86 86),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1425,Z6334,Z1425,Z1425⟩,⟨(R u109 Z2357 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3589⟩,⟨⟨Z962,(R Z5321 u86 86),Z962,Z962⟩,⟨Z1744,Z6875,Z1744,Z1744⟩,⟨(R u113 Z2613 113),(R Z7513 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4464 u126 126),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1155,(R Z5652 u126 126),Z1155,Z1155⟩,⟨Z2017,(R Z7141 u30 30),Z2017,Z2017⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u65 Z434 65),Z4943,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R (R Z5828 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u43 Z2244 43),(R Z7302 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3420⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1513 u95 95),(R Z6556 u92 92),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u49 Z2490 49),(R Z7402 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3663⟩,⟨⟨Z993,(R (R Z5393 u56 56) u120 120),Z993,Z993⟩,⟨(R u43 Z1793 43),(R Z6921 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2677 u120 120),(R Z7578 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4116 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1021,Z1021⟩,⟨Z1885,Z6959,Z1885,Z1885⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7641,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z256,(R Z4548 u126 126),Z256,Z256⟩,⟨Z1184,Z5697,Z1184,Z1184⟩,⟨Z2086,(R Z7194 u95 95),Z2086,Z2086⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z511 u78 78),Z5006,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1355 u92 92),Z6006,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2308 45),(R Z7326 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3498⟩,⟨⟨(R u72 Z821 72),Z5247,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1585,(R Z6773 u16 16),Z1585,Z1585⟩,⟨(R u113 Z2521 113),(R Z7436 u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R Z5540 u126 126),Z1064,Z1064⟩,⟨Z1959,(R Z6997 u92 92),Z1959,Z1959⟩,⟨(R Z2834 u120 120),(R Z7695 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4660 u56 56) u120 120),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5743 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2178,(R Z7229 u30 30),Z2178,Z2178⟩,Z3248⟩,⟨⟨Z579,(R (R Z5043 u56 56) u120 120),Z579,Z579⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z6258 u16 16) u30 30),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2329,(R Z7349 u16 16),Z2329,Z2329⟩,Z3560⟩,⟨⟨Z924,(R (R Z5281 u56 56) u120 120),Z924,Z924⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R Z6842 u92 92),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2555 113),(R Z7464 u95 95),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4308 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,(R (R Z5604 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1989,(R Z7066 u16 16),Z1989,Z1989⟩,⟨(R Z2970 u60 60),(R Z7779 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4718 u56 56) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1290,(R (R Z5785 u56 56) u120 120),Z1290,Z1290⟩,⟨(R u107 Z2229 107),(R Z7268 u95 95),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3325⟩,⟨⟨(R u45 Z634 45),(R Z5128 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1436 u60 60),(R Z6364 u92 92),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7374 u16 16) u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3613⟩,⟨⟨Z979,(R (R Z5348 u56 56) u120 120),Z979,Z979⟩,⟨Z1768,Z6902,Z1768,Z1768⟩,⟨Z2628,(R Z7532 u30 30),Z2628,Z2628⟩,Z3854⟩⟩,⟨⟨⟨Z181,Z4490,Z181,Z181⟩,⟨Z1159,(R (R Z5659 u56 56) u120 120),Z1159,Z1159⟩,⟨Z2041,(R Z7174 u16 16),Z2041,Z2041⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z449 65),Z4951,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1322,(R Z5837 u126 126),Z1322,Z1322⟩,⟨(R u43 Z2251 43),(R Z7307 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3436⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1546,Z6637,Z1546,Z1546⟩,⟨(R u49 Z2505 49),Z7412,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3677⟩,⟨⟨Z997,Z5407,Z997,Z997⟩,⟨Z1833,(R Z6925 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R Z7593 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24282 ok24282)
