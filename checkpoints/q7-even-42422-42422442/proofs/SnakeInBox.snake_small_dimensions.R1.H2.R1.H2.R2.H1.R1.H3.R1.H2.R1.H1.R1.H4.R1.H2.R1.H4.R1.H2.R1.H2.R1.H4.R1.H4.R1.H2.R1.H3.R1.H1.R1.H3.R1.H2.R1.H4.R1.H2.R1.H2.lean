import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s31111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134993975838007326) (lf 57349) (lf 57349)) (node (lf 10847144904496058220550) (lf 139646432772124) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231113) (lf 8265060189303468556360) (lf 5302231113) (lf 5302231113)) (node (lf 2105577) (lf 882808890990297108) (lf 2105577) (lf 2105577))) (node (node (lf 109960357789828) (lf 900799095143333904) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 774706000816341022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101272265) (lf 1044957720908464176) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 1071984265401319528) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 1008885487811166224) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 1144016568389681192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 1098981672299167752) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 1044938479052324906) (lf 3408193) (lf 3408193))) (node (node (lf 10330573011789929414664) (lf 4295393304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 123151745286196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389501005) (lf 1062952875548573708) (lf 8389501005) (lf 8389501005)) (node (lf 89619861766160) (lf 1153052359644790852) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 1335443) (lf 13086752820) (lf 1335443) (lf 1335443)) (node (lf 10994520700901422022666) (lf 123151745187868) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 794697) (lf 9372081013107238862932) (lf 794697) (lf 794697)) (node (lf 16846250171) (lf 103365100175396) (lf 16846250171) (lf 16846250171))) (node (node (lf 1155085) (lf 954842291477118992) (lf 1155085) (lf 1155085)) (node (lf 16040419471) (lf 837756396404949022) (lf 16040419471) (lf 16040419471)) (node (lf 1826971) (lf 7231754255613330292744) (lf 1826971) (lf 1826971)) (node (lf 3293455) (lf 846773497975144484) (lf 3293455) (lf 3293455))) (node (node (lf 97317584773263) (lf 8265096187314162008080) (lf 97317584773263) (lf 97317584773263)) (node (lf 139100906021037) (lf 1144030862041055272) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 846758103201513484) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 8707664940288851722288) (lf 3391829) (lf 3391829))) (node (node (lf 12550627467) (lf 112155286831128) (lf 12550627467) (lf 12550627467)) (node (lf 128107668906181) (lf 1008922871206674484) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298226494919463764140) (lf 1062937482520002574) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 123158389325848))) (node (node (node (lf 11074084997) (lf 109964249595968) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 138546787123228) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206549) (lf 122606553661476) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664527037) (lf 882798996190953514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95117487743109) (lf 79168327188496) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 9298059819944828796958) (lf 3288702993) (lf 3288702993)) (node (lf 8389369933) (lf 1062937482117349384) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 1153029267752779812) (lf 3440927) (lf 3440927))) (node (node (lf 12013723795) (lf 123151744991256) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866527) (lf 954857684640202796) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547813) (lf 6493992581253686394892) (lf 16443547813) (lf 16443547813)) (node (lf 3211625) (lf 9003056039848619868208) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140627843104918) (lf 954876376337989656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15772278987) (lf 8265060181606887161914) (lf 15772278987) (lf 15772278987)) (node (lf 7449944113) (lf 792721505279934484) (lf 7449944113) (lf 7449944113)) (lf 109955994902556))) (node (node (node (lf 10134610055) (lf 1135020368882270286) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884139) (lf 1144027563506122780) (lf 130304812884139) (lf 130304812884139)) (node (lf 1777815) (lf 116011094556710) (lf 1777815) (lf 1777815)) (node (lf 141304358887615) (lf 1062947379332612146) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 9731956875) (lf 918813493921480720) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 927836086473162792) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2089183) (lf 846770197561163784) (lf 2089183) (lf 2089183)) (node (lf 3326251) (lf 1044938478783889446) (lf 3326251) (lf 3326251))) (node (node (lf 14228299922) (lf 102258474024984) (lf 14228299922) (lf 14228299922)) (node (lf 1613893) (lf 9371873825534146887724) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 8707628891700623392780) (lf 15638241481) (lf 15638241481)) (node (lf 3441021) (lf 1062953978281427006) (lf 3441021) (lf 3441021))) (node (node (lf 1400995) (lf 918821190502694940) (lf 1400995) (lf 1400995)) (node (lf 130306960629901) (lf 954875276826345536) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329169461) (lf 6494019607249497178132) (lf 68727329169461) (lf 68727329169461)) (lf 107212987334686)))) (node (node (node (node (lf 1106053) (lf 1144021518340046878) (lf 1106053) (lf 1106053)) (node (lf 1892519) (lf 900814488306286620) (lf 1892519) (lf 1892519)) (node (lf 6510207049) (lf 9372081006510169096264) (lf 6510207049) (lf 6510207049)) (node (lf 2056315) (lf 140750106034196) (lf 2056315) (lf 2056315))) (node (node (lf 2885787659) (lf 1008885487810838544) (lf 2885787659) (lf 2885787659)) (node (lf 11879669903) (lf 7527046288075924013086) (lf 11879669903) (lf 11879669903)) (node (lf 761883) (lf 129756533588076) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 140753327358060) (lf 3211529) (lf 3211529))) (node (node (lf 26939175854089) (lf 7822320286348798918672) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916399648939) (lf 116553870213160) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 8781695088973470040072) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 140750106214442) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 123151745187864) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 954873077803057204) (lf 13490512007) (lf 13490512007)) (node (lf 110016824868412175078228012) (lf 1153029266142167052) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 107212047908880) (lf 1153055660864077932) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 872488965) (lf 139648916504628) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 900822184887795740) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396644405983100600336) (lf 122608164077576) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1711436586065756268) (lf 1062939682751217700) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 42334217707533) (lf 711647908646338576) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583311) (lf 7822257243650597011486) (lf 16040583311) (lf 16040583311)) (node (lf 2056395) (lf 846754804398145544) (lf 2056395) (lf 2056395)) (node (lf 3408153) (lf 8781442902787499622436) (lf 3408153) (lf 3408153))) (node (node (lf 97317584773257) (lf 9371954874934276915216) (lf 97317584773257) (lf 97317584773257)) (node (lf 16912982188) (lf 94562295382060) (lf 16912982188) (lf 16912982188)) (node (lf 7315693605) (lf 738678309214519308) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 882808892869345328) (lf 3359067) (lf 3359067))) (node (node (lf 1279072873654468628) (lf 138546787123224) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1044953874296258756) (lf 1144037459110920244) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8523735143) (lf 1153011674090078222) (lf 8523735143) (lf 8523735143)) (lf 10939072540))) (node (node (node (lf 13221601413) (lf 116561319460928) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 954873077803057180) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 12617777235) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131196) (lf 1098971778305130538) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 774698310208405636) (lf 954842291477217296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477585) (lf 8265069173412979130398) (lf 4362477585) (lf 4362477585)) (node (lf 15101305037) (lf 846766899026231304) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 1153051257985663012) (lf 3227941) (lf 3227941))) (node (node (lf 15944596496403) (lf 774706000279355416) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114325151) (lf 7527172396562072010796) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 8707601870102859120652) (lf 7449927719) (lf 7449927719)) (node (lf 3342701) (lf 1153051258790969392) (lf 3342701) (lf 3342701))) (node (node (lf 123705863954577) (lf 1008922871206674456) (lf 123705863954577) (lf 123705863954577)) (node (lf 5167996941) (lf 9298113878533520130106) (lf 5167996941) (lf 5167996941)) (node (lf 892977) (lf 1044923084413141012) (lf 892977) (lf 892977)) (lf 112155286855708))) (node (node (node (lf 1122313) (lf 1144030866671910996) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1135030259721961500) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630359) (lf 116011094589482) (lf 1630359) (lf 1630359)) (node (lf 1148555359906676926) (lf 107764757299268) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 113809185431687) (lf 1134986279256490000) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 1144008871808172072) (lf 64324987297813) (lf 64324987297813)) (node (lf 141302345474209) (lf 8560081958509419560968) (lf 141302345474209) (lf 141302345474209)) (node (lf 3309873) (lf 8707908129171172032550) (lf 3309873) (lf 3309873))) (node (node (lf 1237015) (lf 138546786926616) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 9371954890327439704108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 846773496364531724) (lf 7315742763) (lf 7315742763)) (node (lf 3383707) (lf 140750643232836) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 1134993975837704220) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 954876376337989696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662549) (lf 6567833605142233874452) (lf 16443662549) (lf 16443662549)) (lf 900827138461597726)))) (node (node (node (node (lf 1597573) (lf 13086752808) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1135001672419213340) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510206993) (lf 9298113888429124780108) (lf 6510206993) (lf 6510206993)) (node (lf 17114833147) (lf 9003074038853966594068) (lf 17114833147) (lf 17114833147))) (node (node (lf 10403029131) (lf 79167521783824) (lf 10403029131) (lf 10403029131)) (node (lf 16040468647) (lf 9371720695450234617886) (lf 16040468647) (lf 16040468647)) (node (lf 104576584825608356753915930) (lf 17181597884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178765) (lf 846768000416923684) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 7600977371862391160848) (lf 1140957193) (lf 1140957193)) (node (lf 138001528610987) (lf 954873077803057192) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 720654015100207116) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 1153049059365027882) (lf 3260741) (lf 3260741))) (node (node (lf 3959660571) (lf 900822184887795736) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 954875276826345524) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 8781713105571002810380) (lf 139104127590605) (lf 139104127590605)) (lf 13086457880))) (node (node (node (lf 1409392645) (lf 918841538850160698) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431499) (lf 1008908577555300380) (lf 102815948431499) (lf 102815948431499)) (node (lf 1990867) (lf 1004392886252634124) (lf 1990867) (lf 1990867)) (node (lf 141304224768237) (lf 765703206855852070) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 81000833945388945089052676) (lf 711647910256951312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731369614) (lf 900806791725056030) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1810525) (lf 8559955857719852957704) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 8707664933691781955620) (lf 3375389) (lf 3375389))) (node (node (lf 792721505079378060) (lf 94560953008152) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 69823350956063) (lf 837764092986343468) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 801728703997820940) (lf 15906709733) (lf 15906709733)) (node (lf 3375457) (lf 1098981674983522352) (lf 3375457) (lf 3375457))) (node (node (lf 1302559) (lf 1008916274136809496) (lf 1302559) (lf 1302559)) (node (lf 1044953874296258696) (lf 927843783054721082) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17114718439) (lf 8707655914397899292686) (lf 17114718439) (lf 17114718439)) (lf 102258473984028))) (node (node (node (lf 7231862348606289805445) (lf 138551552344128) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 927853678659469340) (lf 97318390292645) (lf 97318390292645)) (node (lf 974937) (lf 134155385176180) (lf 974937) (lf 974937)) (node (lf 9445872510601273245884) (lf 855780696961564720) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 918828891648401540) (lf 774698305040252944) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 9298167906335885885470) (lf 1466419) (lf 1466419)) (node (lf 16980353229) (lf 1153011673687425032) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 8707628905994274553894) (lf 3211559) (lf 3211559))) (node (node (lf 46731190542357) (lf 900806791724777496) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223028272) (lf 9371846803936382615596) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 6494001588452941152268) (lf 16040911047) (lf 16040911047)) (node (lf 3309941) (lf 1062952878098710578) (lf 3309941) (lf 3309941))) (node (node (lf 123156108132496) (lf 1144037459110920216) (lf 123156108132496) (lf 123156108132496)) (node (lf 59928551661581) (lf 9372080998813587701818) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 140748226986004) (lf 16443662515) (lf 16443662515)) (lf 123156241842204))) (node (node (node (lf 40134926016521) (lf 1144052856904466556) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 86864908582942) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385289) (lf 1062965521945559082) (lf 5973385289) (lf 5973385289)) (node (lf 17249050849) (lf 134153036365940) (lf 17249050849) (lf 17249050849))) (node (node (lf 10671480971) (lf 7822257235954015617040) (lf 10671480971) (lf 10671480971)) (node (lf 1466519) (lf 113254932578344) (lf 1466519) (lf 1466519)) (node (lf 9445746397716005191840) (lf 1153018270757289992) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424565) (lf 846773498377797674) (lf 3424565) (lf 3424565))) (node (node (lf 2080563219) (lf 94562295316504) (lf 2080563219) (lf 2080563219)) (node (lf 112713432342661) (lf 954865381221548084) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 8781442889593360089100) (lf 15906726091) (lf 15906726091)) (node (lf 89619861536784) (lf 140753059151976) (lf 89619861536784) (lf 89619861536784))) (node (node (lf 88255274414891845003001860) (lf 102258474024988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7449731087) (lf 1008922871206674496) (lf 7449731087) (lf 7449731087)) (node (lf 16443547861) (lf 8707655917696434176020) (lf 16443547861) (lf 16443547861)) (lf 927848736225869854)))) (node (node (node (node (lf 1597575) (lf 107214866432052) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 109955995041820) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167980561) (lf 8265096221399022469198) (lf 5167980561) (lf 5167980561)) (node (lf 17114816755) (lf 747687708834709540) (lf 17114816755) (lf 17114816755))) (node (node (lf 13624270987) (lf 79169132396560) (lf 13624270987) (lf 13624270987)) (node (lf 12819194023) (lf 954849988058710046) (lf 12819194023) (lf 12819194023)) (node (lf 2056413) (lf 720652915320127496) (lf 2056413) (lf 2056413)) (node (lf 3326221) (lf 6494019616045590200356) (lf 3326221) (lf 3326221))) (node (node (lf 88520417992845) (lf 7822347307946563190800) (lf 88520417992845) (lf 88520417992845)) (node (lf 9224227824150620029082) (lf 1135019264605519912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 720657313635139596) (lf 1990819) (lf 1990819)) (node (lf 3342667) (lf 1153055656434892842) (lf 3342667) (lf 3342667))) (node (node (lf 10671579283) (lf 1008908577555300376) (lf 10671579283) (lf 10671579283)) (node (lf 7047028745) (lf 954876376337989684) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598604) (lf 1153055654421626892) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 13086752792))) (node (node (node (lf 4630683653) (lf 954870335869190202) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 112155286831132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102762089264516544363790356) (lf 950352989393338382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141304224719037) (lf 140748629737510) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 81000834017453136398098436) (lf 7822131135164449013776) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737416605737) (lf 1008893184392560670) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321693) (lf 765699906710355976) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 1062952877159186468) (lf 3490077) (lf 3490077))) (node (node (lf 3422724115) (lf 109955994845208) (lf 3422724115) (lf 3422724115)) (node (lf 12819325087) (lf 9297996777246626889772) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 1071944681640542220) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 9002893910262034235440) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613777367054) (lf 954875276826345496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99740291179273090748661770) (lf 1144016568389730362) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976937) (lf 8781713106670514438158) (lf 7449976937) (lf 7449976937)) (lf 4295254044))) (node (node (node (lf 9597689991) (lf 1008918479804039244) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059301) (lf 1144026463994478620) (lf 103915460059301) (lf 103915460059301)) (node (lf 974871) (lf 116011094540324) (lf 974871) (lf 974871)) (node (lf 14093884496544365527102) (lf 1071953479075741744) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9961376916589078724614) (lf 9297933711458680799248) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12550824083) (lf 837764092583575592) (lf 12550824083) (lf 12550824083)) (node (lf 1040479) (lf 8707610875103090622472) (lf 1040479) (lf 1040479)) (node (lf 3195179) (lf 8707655927592038826022) (lf 3195179) (lf 3195179))) (node (node (lf 83418980840614172431630340) (lf 1008893184392282136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 614467) (lf 9371864818334892130348) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 6567806579146423091212) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 9003074055346641010738) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 86864908501020) (lf 352291) (lf 352291)) (node (lf 130305886871693) (lf 1008916274136809536) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727329415221) (lf 1153011674492731412) (lf 68727329415221) (lf 68727329415221)) (lf 138546787147804))) (node (node (node (lf 110510650499207) (lf 774698303697911824) (lf 110510650499207) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 954849988058611742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286937) (lf 116011094638640) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 140750240350270) (lf 3227907) (lf 3227907))) (node (node (lf 113810124955783) (lf 900799095143661584) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819161239) (lf 102258876825640) (lf 12819161239) (lf 12819161239)) (node (lf 876645) (lf 882808890184990728) (lf 876645) (lf 876645)) (node (lf 3211583) (lf 9002803834970951778346) (lf 3211583) (lf 3211583))) (node (node (lf 10671546503) (lf 1008900880973791256) (lf 10671546503) (lf 10671546503)) (node (lf 117111747289221) (lf 109955995140148) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943787) (lf 8707664920497642422284) (lf 16040943787) (lf 16040943787)) (node (lf 107212047613968) (lf 140753461805166) (lf 107212047613968) (lf 107212047613968))) (node (node (lf 125355869642914) (lf 113254932480028) (lf 125355869642914) (lf 125355869642914)) (node (lf 999912930287337614) (lf 1144037459110920256) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248985321) (lf 846774596413046804) (lf 17248985321) (lf 17248985321)) (lf 1008895937332641822))))) (node (node (node (node (node (lf 90117) (lf 1135014319085289502) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 94561490010140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510207053) (lf 8265069196502723313736) (lf 6510207053) (lf 6510207053)) (node (lf 2105561) (lf 1044938477575929876) (lf 2105561) (lf 2105561))) (node (node (lf 109960827576454) (lf 918813493921251344) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488437388) (lf 6862963501421172195358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843417) (lf 140751649767472) (lf 1843417) (lf 1843417)) (node (lf 3350935) (lf 140753058922600) (lf 3350935) (lf 3350935))) (node (node (lf 9346855575561) (lf 1134986279256588304) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957843482) (lf 109955995140136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 140750105935880) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 1062952877561839658) (lf 3440961) (lf 3440961))) (node (node (lf 1261056275853262868) (lf 112155286732824) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8412670172895966150788) (lf 138546787123252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389500973) (lf 1071960074803331084) (lf 8389500973) (lf 8389500973)) (node (lf 837748699420712976) (lf 8781713156148537688168) (lf 837748699420712976) (lf 837748699420712976)))) (node (node (node (lf 1597587) (lf 113262784528436) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383522) (lf 138546787024924) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6510157841) (lf 9372081019704308629600) (lf 6510157841) (lf 6510157841)) (node (lf 9372081034555501134010) (lf 855774099891798052) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15944059559947) (lf 1008885487810871312) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819161231) (lf 7379535385880762466334) (lf 12819161231) (lf 12819161231)) (node (lf 1728715) (lf 8707493781512778776584) (lf 1728715) (lf 1728715)) (node (lf 3326223) (lf 7231916400593078714404) (lf 3326223) (lf 3326223))) (node (node (lf 88520417976457) (lf 9298113855443775946768) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685099180) (lf 1135030259721961512) (lf 12685099180) (lf 12685099180)) (node (lf 7047258149) (lf 8559955859918876213260) (lf 7047258149) (lf 7047258149)) (node (lf 3424597) (lf 8781451916583824146480) (lf 3424597) (lf 3424597))) (node (node (lf 837756402512576650) (lf 113254932676632) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 119310502109321) (lf 1135023662652096564) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413527748780) (lf 140748226936846) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 139648916504600))) (node (node (node (lf 13221568645) (lf 112163272884288) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 139646432968732) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470204565) (lf 116009886548010) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664395965) (lf 1044928582776586282) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 112709673787525) (lf 837748699420753936) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416572945) (lf 7822338308443889827870) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241755165) (lf 140748226887688) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079))) (node (node (lf 12013756563) (lf 138546786828312) (lf 12013756563) (lf 12013756563)) (node (lf 1564831) (lf 1008900880973955116) (lf 1564831) (lf 1564831)) (node (lf 15369543845) (lf 6567779557548658819084) (lf 15369543845) (lf 15369543845)) (node (lf 3309929) (lf 1153049059767681072) (lf 3309929) (lf 3309929))) (node (node (lf 8191210140627843104910) (lf 1008919572671741976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893197963) (lf 9371864826031473524794) (lf 13893197963) (lf 13893197963)) (node (lf 909361) (lf 801728704534691860) (lf 909361) (lf 909361)) (lf 109955995164700))) (node (node (node (lf 13355835527) (lf 1144027568137027662) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 1008922871206674460) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728711) (lf 122608164323366) (lf 1728711) (lf 1728711)) (node (lf 1153061709118554334) (lf 1098976176351641650) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 113809185431691) (lf 927820693310439440) (lf 113809185431691) (lf 113809185431691)) (node (lf 29140480991253) (lf 954857684640038952) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826975) (lf 8707628889501600137224) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 1062952877293404198) (lf 3178801) (lf 3178801))) (node (node (lf 116558232961156) (lf 4295295000) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108541542600) (lf 9002776796880513089548) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506557) (lf 140750240579646) (lf 3506557) (lf 3506557))) (node (node (lf 1466531) (lf 927828389891653660) (lf 1466531) (lf 1466531)) (node (lf 1062970472097464516) (lf 1008918473160097856) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13724904574675183108148) (lf 846770198366470164) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 878304192522305566)))) (node (node (node (node (lf 1138821) (lf 94568939094056) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 918828887084204060) (lf 26940786663461) (lf 26940786663461)) (node (lf 647241) (lf 7822347340931912024140) (lf 647241) (lf 647241)) (node (lf 8523849851) (lf 8707745989688981749780) (lf 8523849851) (lf 8523849851))) (node (node (lf 5033271307) (lf 1134986279256260624) (lf 5033271307) (lf 5033271307)) (node (lf 16040468651) (lf 7600833264370896437278) (lf 16040468651) (lf 16040468651)) (node (lf 1007691) (lf 129757338894444) (lf 1007691) (lf 1007691)) (node (lf 3227913) (lf 140753461575790) (lf 3227913) (lf 3227913))) (node (node (lf 1140973577) (lf 8265042144118633463824) (lf 1140973577) (lf 1140973577)) (node (lf 103916399648923) (lf 123151745286184) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 1153049057083326472) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8707746001783609655338) (lf 3178821) (lf 3178821))) (node (node (lf 2080612379) (lf 138546787024920) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 1008916274136809524) (lf 15503843527) (lf 15503843527)) (node (lf 139104127639757) (lf 8707908114877520871436) (lf 139104127639757) (lf 139104127639757)) (node (lf 1144003925214478352) (lf 1153055660998295662) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 1409359877) (lf 139646432993332) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 918836583665713180) (lf 12550774955) (lf 12550774955)) (node (lf 696403) (lf 950340894631034892) (lf 696403) (lf 696403)) (node (lf 1711436586065756252) (lf 1071946882005975076) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 24740957888517) (lf 6346391609265000529936) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780697633505422) (lf 8264979101420431556638) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1663131) (lf 720657313366704136) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 9002803831672416895012) (lf 3424537) (lf 3424537))) (node (node (lf 6493974569610265067656) (lf 9372080975723843518480) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1564735) (lf 1008900880973856812) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 747685508469276684) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 1044938479454978096) (lf 3391835) (lf 3391835))) (node (node (lf 1279072873654468620) (lf 139646432968728) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 972888033719779464) (lf 1144052852273938484) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523735119) (lf 846767998940528654) (lf 8523735119) (lf 8523735119)) (lf 13086556188))) (node (node (node (lf 11074183301) (lf 123156241842240) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1008916274136809500) (lf 59926672416805) (lf 59926672416805)) (node (lf 9002984002601856041108) (lf 14161510560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345000124) (lf 140748898172970) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 918813498284261508) (lf 1008885487810969616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132547092496) (lf 8265096195010743402526) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16980386013) (lf 7231862342004387381256) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 1153055656032239652) (lf 3309861) (lf 3309861))) (node (node (lf 46731190509587) (lf 86864908501016) (lf 46731190509587) (lf 46731190509587)) (node (lf 175926223028272) (lf 7822320301741961707564) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 9002749775282748817420) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 9003083061446384140336) (lf 3285391) (lf 3285391))) (node (node (lf 10805821584) (lf 1135023662652096536) (lf 10805821584) (lf 10805821584)) (node (lf 7315497029) (lf 9371900854828492554298) (lf 7315497029) (lf 7315497029)) (node (lf 860209) (lf 1062937482922655764) (lf 860209) (lf 860209)) (lf 113262784528412))) (node (node (node (lf 22541666164743) (lf 1135030262339436640) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915728511117) (lf 1144037459110920220) (lf 103915728511117) (lf 103915728511117)) (node (lf 999917878626533526) (lf 122608164356138) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17249067261) (lf 127555966599272) (lf 17249067261) (lf 17249067261))) (node (node (lf 10671497359) (lf 1143993478645448720) (lf 10671497359) (lf 10671497359)) (node (lf 1387172460461703188) (lf 102258474123304) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 141302345441441) (lf 8707655911099364409352) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162419) (lf 8781695105466144456742) (lf 3162419) (lf 3162419))) (node (node (lf 1677910035) (lf 139646432772120) (lf 1677910035) (lf 1677910035)) (node (lf 97926681115943859833552900) (lf 9372080991117006307372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 7231916387398939181068) (lf 7449960491) (lf 7449960491)) (node (lf 3408255) (lf 1062977068025610344) (lf 3408255) (lf 3408255))) (node (node (lf 88253503491431971867082756) (lf 1144001175226662940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854107422429315212) (lf 1008919572671742016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 846773496901402644) (lf 139104664576213) (lf 139104664576213)) (lf 918821190502735902)))) (node (node (node (node (lf 1138823) (lf 94568939257900) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1144008871808172060) (lf 57727649128487) (lf 57727649128487)) (node (lf 647185) (lf 9371900864724097204300) (lf 647185) (lf 647185)) (node (lf 16980599027) (lf 1153051256911921172) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476770955) (lf 774698303697944592) (lf 11476770955) (lf 11476770955)) (node (lf 12819243151) (lf 837756396002246686) (lf 12819243151) (lf 12819243151)) (node (lf 1827037) (lf 17181696188) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 8560036937906308562980) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 8265060158517142978576) (lf 3288473613) (lf 3288473613)) (node (lf 102816351084699) (lf 1144024264971190312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 6493893502061884063756) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 9003074050948594499626) (lf 3293509) (lf 3293509))) (node (node (lf 2080595987) (lf 918836583665713176) (lf 2080595987) (lf 2080595987)) (node (lf 7047028805) (lf 1008918473160097844) (lf 7047028805) (lf 7047028805)) (node (lf 139104127590573) (lf 9003074034455920082956) (lf 139104127590573) (lf 139104127590573)) (lf 107212987154456))) (node (node (node (lf 2483134469) (lf 927848738104918074) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 1135009369000722460) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728659) (lf 950352989259120652) (lf 1728659) (lf 1728659)) (node (lf 141304224768189) (lf 103365234393126) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 81000834017446539126980612) (lf 7379409277394614468624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731336846) (lf 918821190502973470) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510321749) (lf 8707529810309797806088) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 1153019372147982372) (lf 3391773) (lf 3391773))) (node (node (lf 792721505079378056) (lf 3489890328) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 69823216705567) (lf 7379535393577343860780) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443580645) (lf 103364831576076) (lf 16443580645) (lf 16443580645)) (node (lf 3408225) (lf 140750106263600) (lf 3408225) (lf 3408225))) (node (node (lf 10551960965571011592206) (lf 1135017065582231576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044953874296242312) (lf 954865381221597242) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911055) (lf 1153018271159943182) (lf 16040911055) (lf 16040911055)) (lf 102265520603164))) (node (node (node (lf 1006706695) (lf 139648916504640) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511147) (lf 954875276826345500) (lf 103915728511147) (lf 103915728511147)) (node (lf 729111) (lf 17181696160) (lf 729111) (lf 729111)) (node (lf 2089087) (lf 882802294725836848) (lf 2089087) (lf 2089087))) (node (node (lf 1171471) (lf 7379472327789397770256) (lf 1171471) (lf 1171471)) (node (lf 11289668610479358230546) (lf 9371954882630858309662) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1135030266232471756) (lf 6494001586253917896712) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227943) (lf 6567833615037838524454) (lf 3227943) (lf 3227943))) (node (node (lf 46732801155093) (lf 918821190502694936) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223028272) (lf 7822338316140471222316) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 846767998806310924) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 1098981675117740082) (lf 3252619) (lf 3252619))) (node (node (lf 15033704592) (lf 1144052852273938456) (lf 15033704592) (lf 15033704592)) (node (lf 100344827939107644646129676) (lf 918844280247222336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1126034063570387122) (lf 6493992585651732906004) (lf 1126034063570387122) (lf 1126034063570387122)) (lf 123158389325852))) (node (node (node (lf 40134926082057) (lf 79166716444688) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 837756396002148382) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973385241) (lf 1071972721200316458) (lf 5973385241) (lf 5973385241)) (node (lf 141304291885280) (lf 17181409440) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 113810124955787) (lf 8264979093723850162192) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564839) (lf 116553870114856) (lf 1564839) (lf 1564839)) (node (lf 1153045214564941984) (lf 846774595607740424) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359035) (lf 7231916403891613597738) (lf 3359035) (lf 3359035))) (node (node (lf 2080563207) (lf 900814488306286616) (lf 2080563207) (lf 2080563207)) (node (lf 125908377215173) (lf 1008908577555300404) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 9002803818478277361676) (lf 15906726059) (lf 15906726059)) (node (lf 79167186239504) (lf 1071986466303623276) (lf 79167186239504) (lf 79167186239504))) (node (node (lf 88255274414894044026257412) (lf 4295295004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405532717199) (lf 1135023662652096576) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461525) (lf 8781442893991406600212) (lf 139104664461525) (lf 139104664461525)) (lf 954849988058570782)))) (node (node (node (node (lf 1204363) (lf 4295393315) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 112155286732828) (lf 57727112224777) (lf 57727112224777)) (node (lf 794701) (lf 9298167932724164952142) (lf 794701) (lf 794701)) (node (lf 17114816747) (lf 765702107344224292) (lf 17114816747) (lf 17114816747))) (node (node (lf 11476885643) (lf 900799095143366672) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 1008893184392462366) (lf 11476983951) (lf 11476983951)) (node (lf 1810587) (lf 6272523563778688778248) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 846770199440212004) (lf 3162383) (lf 3162383))) (node (node (lf 97316511015053) (lf 8265069165716397735952) (lf 97316511015053) (lf 97316511015053)) (node (lf 9224227824150619963546) (lf 1144026463994478632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 6051198665889813790732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 846774598292095024) (lf 3457357) (lf 3457357))) (node (node (lf 10671579275) (lf 1135009369000722456) (lf 10671579275) (lf 10671579275)) (node (lf 128106595147973) (lf 1008919572671742004) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598572) (lf 738678309348737038) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 113262784528408))) (node (node (node (lf 4630814725) (lf 1008913531397734458) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 113254932676636) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 950352989795991572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304224653533) (lf 792727003643379754) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 95117487743115) (lf 8264852992934283558928) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288703017) (lf 1134993975837982750) (lf 3288703017) (lf 3288703017)) (node (lf 6241820749) (lf 792721504474628104) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 1071960076413943844) (lf 3522845) (lf 3522845))) (node (node (lf 10134659219) (lf 112155286536216) (lf 10134659219) (lf 10134659219)) (node (lf 17114325179) (lf 900814488306450476) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 1098966279404814348) (lf 15906676933) (lf 15906676933)) (node (lf 3539297) (lf 1153029268558086192) (lf 3539297) (lf 3539297))) (node (node (lf 88521357615247) (lf 1008918473160097816) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893214411) (lf 7600959380553625829434) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 1153051256509267982) (lf 909421) (lf 909421)) (lf 10939269148))) (node (node (node (lf 10134560903) (lf 1144026468625399884) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 954876376337989660) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777875) (lf 122608164306980) (lf 1777875) (lf 1777875)) (node (lf 14093884494345342271550) (lf 1098975076840013872) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 9961593089371192508422) (lf 9371720687753653223440) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16308986035) (lf 94562295316520) (lf 16308986035) (lf 16308986035)) (node (lf 778271) (lf 8781397851398063046664) (lf 778271) (lf 778271)) (node (lf 3244331) (lf 9002803832771928522790) (lf 3244331) (lf 3244331))) (node (node (lf 83418980840616371454885892) (lf 1134993975837704216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1614019) (lf 7822347323339725979692) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 846770197829599244) (lf 7047028777) (lf 7047028777)) (node (lf 3375485) (lf 1153051258925187122) (lf 3375485) (lf 3375485))) (node (node (lf 417827) (lf 837756396002066460) (lf 417827) (lf 417827)) (node (lf 130306960629957) (lf 1135017065582231616) (lf 130306960629957) (lf 130306960629957)) (node (lf 64329148440629) (lf 6494001592850987663380) (lf 64329148440629) (lf 64329148440629)) (lf 138551552344092))) (node (node (node (lf 110510650499205) (lf 79168327057424) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488486564) (lf 1008893184392364062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101272277) (lf 122608164405296) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 1062957274937262148) (lf 3252619) (lf 3252619))) (node (node (lf 13892706439) (lf 918813493921579024) (lf 13892706439) (lf 13892706439)) (node (lf 104465551376534) (lf 954865381221548072) (lf 104465551376534) (lf 104465551376534)) (node (lf 876647) (lf 1044938476770623496) (lf 876647) (lf 876647)) (node (lf 3244351) (lf 1153018273038991402) (lf 3244351) (lf 3244351))) (node (node (lf 1302679) (lf 1135001672419213336) (lf 1302679) (lf 1302679)) (node (lf 8412670172896167502018) (lf 112155286831156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846250155) (lf 1153019370537369612) (lf 16846250155) (lf 16846250155)) (node (lf 711647908310794256) (lf 140753864458356) (lf 711647908310794256) (lf 711647908310794256))) (node (node (lf 1026915284114751620) (lf 116553870016540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071978770998050958) (lf 1144052852273938496) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2105589) (lf 8707664924895688933396) (lf 2105589) (lf 2105589)) (lf 1008913529518686238))))) (node (node (node (node (node (lf 90119) (lf 1144001175226703902) (lf 90119) (lf 90119)) (node (lf 1324114368157466630) (lf 837764092583575580) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 647245) (lf 8265096218100487585864) (lf 647245) (lf 647245)) (node (lf 1908953) (lf 1062952876085444628) (lf 1908953) (lf 1908953))) (node (node (lf 109960827576452) (lf 927820693310210064) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879669927) (lf 774706001621647390) (lf 11879669927) (lf 11879669927)) (node (lf 1777865) (lf 140752455073840) (lf 1777865) (lf 1777865)) (node (lf 3547567) (lf 1071986464424575084) (lf 3547567) (lf 3547567))) (node (node (lf 26939175854093) (lf 1143993478645547024) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104749883086422042) (lf 112155286831144) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876163) (lf 1153029265873731592) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 1071960076816597034) (lf 3506497) (lf 3506497))) (node (node (lf 1261056275853262856) (lf 113254932578328) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13893181639) (lf 139646432968756) (lf 13893181639) (lf 13893181639)) (node (lf 7315497005) (lf 140750105968652) (lf 7315497005) (lf 7315497005)) (node (lf 837748700024881168) (lf 1153052362060709992) (lf 837748700024881168) (lf 837748700024881168)))) (node (node (node (lf 7158066364012550996100) (lf 123158389325876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 139646432870428) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 598033) (lf 950352988990685192) (lf 598033) (lf 598033)) (node (lf 2072701) (lf 882795697656070180) (lf 2072701) (lf 2072701))) (node (node (lf 24740957921293) (lf 1134986279256293392) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583335) (lf 7527109338470707314718) (lf 16040583335) (lf 16040583335)) (node (lf 2056403) (lf 720654014831771656) (lf 2056403) (lf 2056403)) (node (lf 3293461) (lf 8560081973902582349860) (lf 3293461) (lf 3293461))) (node (node (lf 97316510998665) (lf 9371900831738748370960) (lf 97316510998665) (lf 97316510998665)) (node (lf 16912982202) (lf 1144037459110920232) (lf 16912982202) (lf 16912982202)) (node (lf 7852630117) (lf 8707529812508821061644) (lf 7852630117) (lf 7852630117)) (node (lf 3490133) (lf 9002812845468741419056) (lf 3490133) (lf 3490133))) (node (node (lf 1279038238836817932) (lf 116553870213144) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128106595131529) (lf 1144030862041055284) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999)) (lf 89620801110044))) (node (node (node (lf 10000375941) (lf 113260637044800) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 918844280247222300) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406084) (lf 122606956314666) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104127525053) (lf 1062942981286101034) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 112711552868493) (lf 79169132494864) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477609) (lf 8265060166213724373022) (lf 4362477609) (lf 4362477609)) (node (lf 8389369885) (lf 6125057697579801018376) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 8781695104366632828964) (lf 3522847) (lf 3522847))) (node (node (lf 7748434236364146507923) (lf 139646432673816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2089151) (lf 1135001672419377196) (lf 2089151) (lf 2089151)) (node (lf 7449944167) (lf 846766899294666764) (lf 7449944167) (lf 7449944167)) (node (lf 3342697) (lf 8781713125362212110384) (lf 3342697) (lf 3342697))) (node (node (lf 8191210140627843072142) (lf 1135020364117164056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8634004080183119200394) (lf 8265069188806141919290) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 893033) (lf 103364831641620) (lf 893033) (lf 893033)) (lf 109964249595932))) (node (node (node (lf 11208417415) (lf 1008922875703066708) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511141) (lf 1135023662652096540) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728663) (lf 950356289807319082) (lf 1728663) (lf 1728663)) (node (lf 1153061709118423230) (lf 140749435043890) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 87420906365063) (lf 954842291477315600) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 1008900880973791272) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843297) (lf 6567833598545164107784) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 1071960076548161574) (lf 3211569) (lf 3211569))) (node (node (lf 116558232961156) (lf 116553870016536) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926090784102505085681668) (lf 9371900847131911159852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 1153014972490792972) (lf 1925227) (lf 1925227)) (node (lf 3539325) (lf 1044942878306795588) (lf 3539325) (lf 3539325))) (node (node (lf 1351717) (lf 954849988058529820) (lf 1351717) (lf 1351717)) (node (lf 990904631520952460) (lf 1135019264605519936) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676543674628493180980) (lf 8707628896098669903892) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 89620801388574)))) (node (node (node (node (lf 1204357) (lf 107213926793256) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 927836086473162780) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198289) (lf 8265069198701746569292) (lf 5302198289) (lf 5302198289)) (node (lf 8389615675) (lf 1153029266679037972) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885804043) (lf 1143993478645219344) (lf 2885804043) (lf 2885804043)) (node (lf 12819243175) (lf 8264916051025648255006) (lf 12819243175) (lf 12819243175)) (node (lf 614427) (lf 134155385405556) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 140753864228980) (lf 3293449) (lf 3293449))) (node (node (lf 3288473615) (lf 9298059812248247402512) (lf 3288473615) (lf 3288473615)) (node (lf 103916399583387) (lf 138546787123240) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 9003074032256896827400) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 1153029268155433002) (lf 3195205) (lf 3195205))) (node (node (lf 1946378259) (lf 139646432870424) (lf 1946378259) (lf 1946378259)) (node (lf 13893165191) (lf 1135017065582231604) (lf 13893165191) (lf 13893165191)) (node (lf 139104127639725) (lf 9003056020057410568204) (lf 139104127639725) (lf 139104127639725)) (lf 1144021517400522768))) (node (node (node (lf 2483101701) (lf 102258876825635) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 927843783054671900) (lf 11611234443) (lf 11611234443)) (node (lf 1745107) (lf 87970326142988) (lf 1745107) (lf 1745107)) (node (lf 1711436586065690716) (lf 1098968479770247204) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 42334217805837) (lf 711647909451644944) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176731369638) (lf 9297996769550045495326) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2056347) (lf 6493920521460625080328) (lf 2056347) (lf 2056347)) (node (lf 3490073) (lf 1153018272636338212) (lf 3490073) (lf 3490073))) (node (node (lf 720655664502898824) (lf 86863432089624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738356244511) (lf 1135001672419278892) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852564517) (lf 765699906978791436) (lf 7852564517) (lf 7852564517)) (node (lf 3490139) (lf 1062952877964492848) (lf 3490139) (lf 3490139))) (node (node (lf 10478164980977407000588) (lf 927851479636181016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1044945627757707400) (lf 900822184887844922) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718443) (lf 846770197963816974) (lf 17114718443) (lf 17114718443)) (lf 10939170844))) (node (node (node (lf 13221666949) (lf 123158389325888) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 1135017065582231580) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002017000365523092) (lf 14966816928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513899808129212) (lf 801737501433020464) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 918828891648401546) (lf 1134986279256391696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 9298113863140357341214) (lf 11879686289) (lf 11879686289)) (node (lf 14832804045) (lf 8560027915313891016712) (lf 14832804045) (lf 14832804045)) (node (lf 3326245) (lf 6494019617145101828134) (lf 3326245) (lf 3326245))) (node (node (lf 46732801122323) (lf 837756396002066456) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028272) (lf 8265042159511796252716) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257863) (lf 1153011673955860492) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 1153052358302613552) (lf 3482023) (lf 3482023))) (node (node (lf 15033704606) (lf 1144030862041055256) (lf 15033704606) (lf 15033704606)) (node (lf 5167947789) (lf 9298167921729048674362) (lf 5167947789) (lf 5167947789)) (node (lf 1990771) (lf 1071944682177413140) (lf 1990771) (lf 1990771)) (lf 116559171977244))) (node (node (node (lf 22541666230281) (lf 1135030264486920288) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812916909) (lf 1144052852273938460) (lf 130304812916909) (lf 130304812916909)) (node (lf 1777753) (lf 950367284923760682) (lf 1777753) (lf 1777753)) (node (lf 141304359002337) (lf 129754989854828) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 113810124972175) (lf 837748699823554576) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564851) (lf 4295393320) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 8781442887394336833544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277107) (lf 1153051258119880742) (lf 3277107) (lf 3277107))) (node (node (lf 2080579607) (lf 94561490010136) (lf 2080579607) (lf 2080579607)) (node (lf 117111747322053) (lf 102258876825652) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 8560081960708442816524) (lf 16040960235) (lf 16040960235)) (node (lf 3506559) (lf 1071984267280367720) (lf 3506559) (lf 3506559))) (node (node (lf 88255274414894044227608610) (lf 94560953106460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1062970472097415308) (lf 1135020364117164096) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980549861) (lf 7231916391796985692180) (lf 16980549861) (lf 16980549861)) (lf 918821190502998046)))) (node (node (node (node (lf 1204359) (lf 107213926957100) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 102258474123292) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510190665) (lf 9298167931624653324364) (lf 6510190665) (lf 6510190665)) (node (lf 16980599019) (lf 1153052356423565332) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624254603) (lf 79168327090192) (lf 13624254603) (lf 13624254603)) (node (lf 16040583345) (lf 86865713987614) (lf 16040583345) (lf 16040583345)) (node (lf 1810643) (lf 140753462091886) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 8781397866791225835556) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 9298077826646756917264) (lf 3288473609) (lf 3288473609)) (node (lf 7010609527555859234970) (lf 954875276826345512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 846754804666581004) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 1153051258388316202) (lf 3342661) (lf 3342661))) (node (node (lf 2080595979) (lf 927843783054671896) (lf 2080595979) (lf 2080595979)) (node (lf 4899512329) (lf 1135019264605519924) (lf 4899512329) (lf 4899512329)) (node (lf 130307497500845) (lf 1153051256375050252) (lf 130307497500845) (lf 130307497500845)) (lf 107214866432024))) (node (node (node (lf 4630618117) (lf 954865381221548067) (lf 4630618117) (lf 4630618117)) (node (lf 12550758539) (lf 1144016568389681180) (lf 12550758539) (lf 12550758539)) (node (lf 1744981) (lf 116011094343692) (lf 1744981) (lf 1744981)) (node (lf 139105067180221) (lf 1044926383753330726) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 81000834017453136398098442) (lf 7526983229984559317008) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1071961176328683662) (lf 927828389891932190) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510321741) (lf 1153002877594271752) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 882808892064038948) (lf 3440925) (lf 3440925))) (node (node (lf 792721505079361672) (lf 102258473926680) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1432213954964701214) (lf 7822257251347178405932) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15638241477) (lf 1044923083876270092) (lf 15638241477) (lf 15638241477)) (node (lf 3440993) (lf 1153025970023153712) (lf 3440993) (lf 3440993))) (node (node (lf 10551960982613777399830) (lf 1144024264971190296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663051) (lf 1008908577555349562) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 1062952875682791438) (lf 17114718415) (lf 17114718415)) (lf 102259078152220))) (node (node (node (lf 2617319431) (lf 139651063988288) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 1008918473160097820) (lf 97318390292621) (lf 97318390292621)) (node (lf 679959) (lf 950352990869733412) (lf 679959) (lf 679959)) (node (lf 14093884496544902529118) (lf 1044931881311469616) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 43432789811215) (lf 7600833256674315042832) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920812058490978322) (lf 9372080983420424912926) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 794719) (lf 846767998537875464) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 846773498109362214) (lf 3309863) (lf 3309863))) (node (node (lf 46731190509573) (lf 927828389891653656) (lf 46731190509573) (lf 46731190509573)) (node (lf 21475369008) (lf 8265060173910305767468) (lf 21475369008) (lf 21475369008)) (node (lf 15503777959) (lf 8707610877302113878028) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 140750106279986) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 86864103194652) (lf 303139) (lf 303139)) (node (lf 130305886871749) (lf 927851479636181056) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 846766899831537684) (lf 2007157) (lf 2007157)) (lf 138546786885660))) (node (node (node (lf 79791760533807327459983364) (lf 711647907975200784) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 86865713889310) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288969) (lf 1098994318964588586) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 1062953976402378814) (lf 3162371) (lf 3162371))) (node (node (lf 13892706443) (lf 9297996761853464100880) (lf 13892706443) (lf 13892706443)) (node (lf 1564823) (lf 138546787024936) (lf 1564823) (lf 1564823)) (node (lf 1153045214564909216) (lf 8707664918298619166728) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391803) (lf 8560081977201117233194) (lf 3391803) (lf 3391803))) (node (node (lf 10671546515) (lf 918828887084204056) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 1135009369000722484) (lf 117111478853765) (lf 117111478853765)) (node (lf 16846282987) (lf 1153018271025725452) (lf 16846282987) (lf 16846282987)) (node (lf 89619861569552) (lf 1099008064067895404) (lf 89619861569552) (lf 89619861569552))) (node (node (lf 125905692565637) (lf 109955994943516) (lf 125905692565637) (lf 125905692565637)) (node (lf 131405532684431) (lf 1144030862041055296) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513980628) (lf 9002803822876323872788) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 954849988058832926)))) (node (node (node (node (lf 1335435) (lf 10939269172) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 113254932578332) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510190609) (lf 9298167936022699835476) (lf 6510190609) (lf 6510190609)) (node (lf 17114816699) (lf 792723705108496420) (lf 17114816699) (lf 17114816699))) (node (node (lf 13624500363) (lf 918813493921284112) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 1134993975837884446) (lf 16040419495) (lf 16040419495)) (node (lf 1827019) (lf 6493884492663606050824) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 8707628904894762926116) (lf 3211535) (lf 3211535))) (node (node (lf 88520417992841) (lf 9298086833846011674640) (lf 88520417992841) (lf 88520417992841)) (node (lf 9224218816401005428890) (lf 1008919572671741992) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7315726437) (lf 6272559594774731063308) (lf 7315726437) (lf 7315726437)) (node (lf 3490125) (lf 7231925414389403238448) (lf 3490125) (lf 3490125))) (node (node (lf 12550660251) (lf 1144016568389681176) (lf 12550660251) (lf 12550660251)) (node (lf 110514274869385) (lf 1135020364117164084) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 765699907113009166) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 123151745048600))) (node (node (node (lf 9463472261) (lf 1144021520219095098) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 116553870213148) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 116011094409236) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304224653501) (lf 801734202898137130) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 112709673787531) (lf 9297870661063897497616) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605713) (lf 1144001175226941470) (lf 35737416605713) (lf 35737416605713)) (node (lf 8389369941) (lf 103364831543304) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 1098981674178215972) (lf 3359007) (lf 3359007))) (node (node (lf 10403094675) (lf 113254932381720) (lf 10403094675) (lf 10403094675)) (node (lf 12819325087) (lf 918828887084367916) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 140748226920460) (lf 15906676901) (lf 15906676901)) (node (lf 3228003) (lf 8707908134668730171440) (lf 3228003) (lf 3228003))) (node (node (lf 105014166282383) (lf 1135019264605519896) (lf 105014166282383) (lf 105014166282383)) (node (lf 15772262603) (lf 8265042167208377647162) (lf 15772262603) (lf 15772262603)) (node (lf 7449976881) (lf 738678309751390228) (lf 7449976881) (lf 7449976881)) (lf 4496818204))) (node (node (node (lf 11208302727) (lf 954876383787122766) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 1008919572671741980) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827033) (lf 1062965521542905892) (lf 1827033) (lf 1827033)) (node (lf 141304358985967) (lf 140749300826160) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 9961593097067841052682) (lf 837748699420852240) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16308920467) (lf 900814488306286632) (lf 16308920467) (lf 16308920467)) (node (lf 1843423) (lf 1153012773199069192) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 1153018272770555942) (lf 3260715) (lf 3260715))) (node (node (lf 10000416900) (lf 1144001175226662936) (lf 10000416900) (lf 10000416900)) (node (lf 1630403) (lf 8265069181109560524844) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 7231889365801174908940) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391869) (lf 1153055656971763762) (lf 3391869) (lf 3391869))) (node (node (lf 1351843) (lf 86865713807388) (lf 1351843) (lf 1351843)) (node (lf 121509793800333) (lf 1144024264971190336) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329300565) (lf 846767999343181844) (lf 68727329300565) (lf 68727329300565)) (lf 139648916504604))) (node (node (node (lf 79174032212100) (lf 837748699420622864) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 1134993975837786142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564368585) (lf 950367285326413872) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 140750643003460) (lf 3285391) (lf 3285391))) (node (node (lf 13892837519) (lf 927820693310537744) (lf 13892837519) (lf 13892837519)) (node (lf 1531963) (lf 1008908577555300392) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1062952875280138248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8707664936990316838954) (lf 3350935) (lf 3350935))) (node (node (lf 1237127) (lf 1144008871808172056) (lf 1237127) (lf 1237127)) (node (lf 7822338331541218279556) (lf 113254932676660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 882808890453426188) (lf 15772246187) (lf 15772246187)) (node (lf 711647910458277904) (lf 9003074065242245660740) (lf 711647910458277904) (lf 711647910458277904))) (node (node (lf 125355399856260) (lf 123151745089564) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998018190) (lf 7600977402648716738632) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007273) (lf 1153019371074240532) (lf 2007273) (lf 2007273)) (lf 1134993975837745182))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175226966046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368199) (lf 94562295316508) (lf 1368199) (lf 1368199)) (node (lf 5302231057) (lf 9371954905720602493000) (lf 5302231057) (lf 5302231057)) (node (lf 140753864818904) (lf 1098981673104474132) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1006739467) (lf 954842291477086224) (lf 1006739467) (lf 1006739467)) (node (lf 12819243179) (lf 7379472335485979164702) (lf 12819243179) (lf 12819243179)) (node (lf 1007709) (lf 122608164421682) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 1099008062188847212) (lf 3178761) (lf 3178761))) (node (node (lf 1140973581) (lf 7527172381168909221904) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 113254932676648) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 8707908112678497615880) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 1098981674580869162) (lf 3522881) (lf 3522881))) (node (node (lf 1261056275853246472) (lf 116553870114840) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15503794375) (lf 918844280247222324) (lf 15503794375) (lf 15503794375)) (node (lf 68726792233005) (lf 8707745985290935238668) (lf 68726792233005) (lf 68726792233005)) (node (lf 89619861864464) (lf 1153052362329145452) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 1089541) (lf 139646432870435) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 102258876825628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 794641) (lf 116011094310920) (lf 794641) (lf 794641)) (node (lf 14020088513050675347548) (lf 1044925284241702948) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 42333143965709) (lf 1143993478645252112) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040386703) (lf 7600896314765679738910) (lf 16040386703) (lf 16040386703)) (node (lf 1728667) (lf 6493893499862860808200) (lf 1728667) (lf 1728667)) (node (lf 3375385) (lf 8707655926492527198244) (lf 3375385) (lf 3375385))) (node (node (lf 97317584773261) (lf 9298167898639304491024) (lf 97317584773261) (lf 97317584773261)) (node (lf 138551150198956) (lf 1144052852273938472) (lf 138551150198956) (lf 138551150198956)) (node (lf 7315693637) (lf 1153002877862707212) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 855787295105073200) (lf 3539285) (lf 3539285))) (node (node (lf 10478164980977407000588) (lf 123151745286168) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107668906121) (lf 1135030259721961524) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735147) (lf 846766899428884494) (lf 8523735147) (lf 8523735147)) (lf 107212987154460))) (node (node (node (lf 11074117765) (lf 113262784528448) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 927851479636181020) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117540287063797563540) (lf 122607493185586) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445872513900345131228) (lf 1071950180540858410) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 112711552835717) (lf 927820693310341136) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670225) (lf 9371864810638310735902) (lf 3288670225) (lf 3288670225)) (node (lf 15101305045) (lf 6493992579054663139336) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 9003074047650059616292) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 86864103194648) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1144008871808335916) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 7231862344203410636812) (lf 7047274535) (lf 7047274535)) (node (lf 3178861) (lf 9003074054247129382960) (lf 3178861) (lf 3178861))) (node (node (lf 8191210140077751713934) (lf 1144027563506122776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1679437) (lf 8265096210403906191418) (lf 1679437) (lf 1679437)) (node (lf 7315726385) (lf 855771900063236116) (lf 7315726385) (lf 7315726385)) (lf 112155286593564))) (node (node (node (lf 7305658333200028598407) (lf 1008922877850550356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1144030862041055260) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827015) (lf 950357389318963242) (lf 1827015) (lf 1827015)) (node (lf 1153061708313116862) (lf 104466222415934) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 9731956871) (lf 1008885487811067920) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 1135001672419213352) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585320401457348696) (lf 846773496096096264) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 140750106181670) (lf 3244337) (lf 3244337))) (node (node (lf 14228299908) (lf 123151745089560) (lf 14228299908) (lf 14228299908)) (node (lf 97926681079912863791333380) (lf 9298167914032467279916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 6567833600744187363340) (lf 7449976939) (lf 7449976939)) (node (lf 3359103) (lf 1062957276816310340) (lf 3359103) (lf 3359103))) (node (node (lf 29140078370853) (lf 1008893184392282140) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062962225558880396) (lf 1144026463994478656) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549875) (lf 1153014973027663892) (lf 16980549875) (lf 16980549875)) (lf 107212987432990)))) (node (node (node (node (lf 1335429) (lf 10939269160) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 1008900880973791260) (lf 57727112241189) (lf 57727112241189)) (node (lf 794703) (lf 8265096220299510841420) (lf 794703) (lf 794703)) (node (lf 8523833403) (lf 1153049057888632852) (lf 8523833403) (lf 8523833403))) (node (node (lf 9597722763) (lf 711647907975233552) (lf 9597722763) (lf 9597722763)) (node (lf 11879637135) (lf 9297933719155262193694) (lf 11879637135) (lf 11879637135)) (node (lf 1007643) (lf 17181409363) (lf 1007643) (lf 1007643)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217))) (node (node (lf 26939175837705) (lf 9371846788543219826704) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015911211163) (lf 139646432968744) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892515) (lf 1153055654153191432) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 8707908131370195288106) (lf 3227973) (lf 3227973))) (node (node (lf 1946378251) (lf 102258876825624) (lf 1946378251) (lf 1946378251)) (node (lf 8486430125394151096454) (lf 1144024264971190324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900154029) (lf 1153049057351761932) (lf 130307900154029) (lf 130307900154029)) (lf 10938974232))) (node (node (node (lf 4630585349) (lf 102259078201402) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 954865381221548060) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 950349690724188172) (lf 1728707) (lf 1728707)) (node (lf 1711436585663037532) (lf 140748495519780) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 80999653353768227677749252) (lf 6862900443329807499280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071953479747289230) (lf 9371783745845017919518) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9224371956932425629850) (lf 846758102933078024) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522841) (lf 846774597486788644) (lf 3522841) (lf 3522841))) (node (node (lf 792713258540826760) (lf 2684583960) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 69823350956091) (lf 1144008871808237612) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778560549) (lf 792721504743063564) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1071960077219250224) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873654419468) (lf 954873077803057176) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8560262138234951729288) (lf 918836583665762362) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943823) (lf 846773496498749454) (lf 16040943823) (lf 16040943823)) (lf 13086654492))) (node (node (node (lf 13221798021) (lf 138549404860480) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1144024264971190300) (lf 59926403915789) (lf 59926403915789)) (node (lf 729171) (lf 129756533358700) (lf 729171) (lf 729171)) (node (lf 9335178535360133824700) (lf 103365905481776) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 918828891447050372) (lf 1143993478645350416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879678096) (lf 9371900839435329765406) (lf 11879678096) (lf 11879678096)) (node (lf 16980353237) (lf 8781388844198808289288) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 846770199574429734) (lf 3162407) (lf 3162407))) (node (node (lf 29139004497941) (lf 86865713807384) (lf 29139004497941) (lf 29139004497941)) (node (lf 21475369022) (lf 9298059827641410191404) (lf 21475369022) (lf 21475369022)) (node (lf 15638257831) (lf 6272640659568023879692) (lf 15638257831) (lf 15638257831)) (node (lf 3277173) (lf 1044938479589195826) (lf 3277173) (lf 3277173))) (node (node (lf 123156108132496) (lf 1135030259721961496) (lf 123156108132496) (lf 123156108132496)) (node (lf 7315496973) (lf 9371954898024021098554) (lf 7315496973) (lf 7315496973)) (node (lf 7852679219) (lf 1098966279941685268) (lf 7852679219) (lf 7852679219)) (lf 116561319460892))) (node (node (node (lf 40133852274697) (lf 1144037463741677664) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577741) (lf 774706000279437342) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510288981) (lf 1044951123436044330) (lf 6510288981) (lf 6510288981)) (node (lf 17249067233) (lf 130854501482606) (lf 17249067233) (lf 17249067233))) (node (node (lf 13892722831) (lf 7600896307069098344464) (lf 13892722831) (lf 13892722831)) (node (lf 1466535) (lf 112155286732840) (lf 1466535) (lf 1466535)) (node (lf 1013431976714764448) (lf 9002803816279254106120) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309875) (lf 6567833617236861780010) (lf 3309875) (lf 3309875))) (node (node (lf 1677910023) (lf 837764092583575576) (lf 1677910023) (lf 1677910023)) (node (lf 125907840344261) (lf 918836583665713204) (lf 125907840344261) (lf 125907840344261)) (node (lf 16846266603) (lf 8707655913298387664908) (lf 16846266603) (lf 16846266603)) (node (lf 3539327) (lf 1099005865044639848) (lf 3539327) (lf 3539327))) (node (node (lf 88255274378863047984037892) (lf 3489988636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 1144027563506122816) (lf 1695823) (lf 1695823)) (node (lf 16980549845) (lf 8560081965106489327636) (lf 16980549845) (lf 16980549845)) (lf 918841536971112478)))) (node (node (node (node (lf 1335431) (lf 102265520603188) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 4295393308) (lf 26940786647049) (lf 26940786647049)) (node (lf 630857) (lf 9371954907919625748556) (lf 630857) (lf 630857)) (node (lf 16980598971) (lf 1153055654958497812) (lf 16980598971) (lf 16980598971))) (node (node (lf 11476787339) (lf 837748699420655632) (lf 11476787339) (lf 11476787339)) (node (lf 16040468623) (lf 918821190502875166) (lf 16040468623) (lf 16040468623)) (node (lf 1810635) (lf 5239505895649074839560) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 1153012775078117412) (lf 3293453) (lf 3293453))) (node (node (lf 79724190736521) (lf 9371864802941729341456) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150620029098) (lf 1008918473160097832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 1152999579327774732) (lf 1990851) (lf 1990851)) (node (lf 3244363) (lf 1153052357899960362) (lf 3244363) (lf 3244363))) (node (node (lf 3959676955) (lf 954865381221548056) (lf 3959676955) (lf 3959676955)) (node (lf 57729259970569) (lf 1144026463994478644) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 1153052355886694412) (lf 139104127393965) (lf 139104127393965)) (lf 10939269144))) (node (node (node (lf 2483200005) (lf 954865381221621818) (lf 2483200005) (lf 2483200005)) (node (lf 15772115115) (lf 109955995140124) (lf 15772115115) (lf 15772115115)) (node (lf 64327135043605) (lf 122608164110348) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719085) (lf 1062940782262845478) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 81000834017453136196747268) (lf 7600770206279531741200) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 954849988058808350) (lf 1450033) (lf 1450033)) (node (lf 8389402717) (lf 738678308946083848) (lf 8389402717) (lf 8389402717)) (node (lf 3473693) (lf 1044938478649671716) (lf 3473693) (lf 3473693))) (node (node (lf 1204243) (lf 4295196696) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 8264979109117012951084) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 1062937482385784844) (lf 15638241445) (lf 15638241445)) (node (lf 3490145) (lf 8707746005082144538672) (lf 3490145) (lf 3490145))) (node (node (lf 10551960982613777399822) (lf 927853678659469336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 1135009369000771642) (lf 5302231115) (lf 5302231115)) (node (lf 1144045712696983758) (lf 140750105985038) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 107214866432028))) (node (node (node (lf 2617368583) (lf 954873085252239432) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 1135019264605519900) (lf 130304007577771) (lf 130304007577771)) (node (lf 778263) (lf 950356289404665892) (lf 778263) (lf 778263)) (node (lf 14093884496544902398014) (lf 1062946279820984368) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 43432789794823) (lf 8264916043329066860560) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031319405306755432466) (lf 94561490010152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778319) (lf 8560036922513145774088) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 8560081975002093977638) (lf 3162411) (lf 3162411))) (node (node (lf 46732801187861) (lf 954849988058529816) (lf 46732801187861) (lf 46732801187861)) (node (lf 565315) (lf 9298077842039919706156) (lf 565315) (lf 565315)) (node (lf 1071984270166769830) (lf 6494019602851450667020) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3187075) (lf 8707746006181656166450) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 774706000279355420) (lf 319523) (lf 319523)) (node (lf 112713566560397) (lf 954873077803057216) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329415253) (lf 8707601874500905631764) (lf 68727329415253) (lf 68727329415253)) (lf 138549404860444))) (node (node (node (lf 79791760605864921497911300) (lf 79167521751056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884109) (lf 918821190502776862) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510288921) (lf 140751649718314) (lf 6510288921) (lf 6510288921)) (node (lf 3195139) (lf 1071961175657136190) (lf 3195139) (lf 3195139))) (node (node (lf 10671480967) (lf 9371783738148436525072) (lf 10671480967) (lf 10671480967)) (node (lf 1368215) (lf 139646432870440) (lf 1368215) (lf 1368215)) (node (lf 843877) (lf 855787292420718600) (lf 843877) (lf 843877)) (node (lf 3162431) (lf 8707655929791062081578) (lf 3162431) (lf 3162431))) (node (node (lf 1237139) (lf 927836086473162776) (lf 1237139) (lf 1237139)) (node (lf 125908377247941) (lf 1144016568389681204) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943819) (lf 8560090967907697573900) (lf 16040943819) (lf 16040943819)) (node (lf 79169333723152) (lf 140753327587436) (lf 79169333723152) (lf 79169333723152))) (node (node (lf 94569074278532) (lf 112155286634524) (lf 94569074278532) (lf 94569074278532)) (node (lf 1071978770998051014) (lf 1135030259721961536) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800679) (lf 1153018271562596372) (lf 8523800679) (lf 8523800679)) (lf 954870333990141982)))) (node (node (node (node (lf 1597579) (lf 4496818228) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 116553870114844) (lf 1400875) (lf 1400875)) (node (lf 630801) (lf 9371954912317672259668) (lf 630801) (lf 630801)) (node (lf 16846315707) (lf 801730904363253796) (lf 16846315707) (lf 16846315707))) (node (node (lf 7453250302387237781643) (lf 927820693310242832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583339) (lf 1144001175226843166) (lf 16040583339) (lf 16040583339)) (node (lf 2056415) (lf 846753704886501384) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 6567833613938326896676) (lf 3244303) (lf 3244303))) (node (node (lf 97316511015049) (lf 9371873810140984098832) (lf 97316511015049) (lf 97316511015049)) (node (lf 9224227823600260169882) (lf 1008922871206674472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 6493920523659648335884) (lf 7852597349) (lf 7852597349)) (node (lf 3342673) (lf 8560090987698906873904) (lf 3342673) (lf 3342673))) (node (node (lf 12550627475) (lf 109955995140120) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147913) (lf 1144027563506122804) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930401964) (lf 792721504877281294) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 123151745310744))) (node (node (node (lf 10000343173) (lf 109962102112320) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 123151745286172) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 1062965520469164052) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224522429) (lf 103365502828586) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 112711552835723) (lf 774698303698042896) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477613) (lf 8265042151815214858270) (lf 4362477613) (lf 4362477613)) (node (lf 6241820701) (lf 1044923083607834632) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 140750106165284) (lf 3408159) (lf 3408159))) (node (node (lf 12013707411) (lf 116553869918232) (lf 12013707411) (lf 12013707411)) (node (lf 17114325179) (lf 927836086473326636) (lf 17114325179) (lf 17114325179)) (node (lf 16443547845) (lf 6272631652368769122316) (lf 16443547845) (lf 16443547845)) (node (lf 3309923) (lf 8781695110963702595632) (lf 3309923) (lf 3309923))) (node (node (lf 8191075032088930599054) (lf 1144026463994478616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13758980235) (lf 7822338323837052616762) (lf 13758980235) (lf 13758980235)) (node (lf 909417) (lf 765699907515662356) (lf 909417) (lf 909417)) (lf 13086752796))) (node (node (node (lf 13355786375) (lf 1008919579315667022) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059277) (lf 1135020364117164060) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777863) (lf 950352991003951142) (lf 1777863) (lf 1777863)) (node (lf 141304358985919) (lf 103366039699506) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 87420906365067) (lf 79169132593168) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 918828887084204072) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827023) (lf 6494019600652427411464) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 882808892198256678) (lf 3309867) (lf 3309867))) (node (node (lf 116558232961156) (lf 94560953106456) (lf 116558232961156) (lf 116558232961156)) (node (lf 1663171) (lf 9298086849239174463532) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 8560054939110678544396) (lf 15638257865) (lf 15638257865)) (node (lf 3416479) (lf 1044939579771912254) (lf 3416479) (lf 3416479))) (node (node (lf 1368227) (lf 900806791724777500) (lf 1368227) (lf 1368227)) (node (lf 130305886822541) (lf 927853678659469376) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329300533) (lf 1153012774004375572) (lf 68727329300533) (lf 68727329300533)) (lf 139651063988252))) (node (node (node (lf 900799099506311300) (lf 79169132363792) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1144001175226744862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777877) (lf 1044951123838697520) (lf 1777877) (lf 1777877)) (node (lf 3293443) (lf 1062977066146562152) (lf 3293443) (lf 3293443))) (node (node (lf 7600770206283894702214) (lf 954842291477413904) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638576115755) (lf 1135009369000722472) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892581) (lf 1071960074534895624) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 882808892466692138) (lf 3375425) (lf 3375425))) (node (node (lf 1261021641035644936) (lf 102258474123288) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412634141899923931268) (lf 116553870213172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1044938477039058956) (lf 1941613) (lf 1941613)) (node (lf 878288798419763216) (lf 1153051260133146692) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 1324080283297005574) (lf 138546786926620) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8781650092016033906830) (lf 7822338331533634011208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007257) (lf 855787293226024980) (lf 2007257) (lf 2007257)) (lf 1134996726899245086))))))
set_option maxRecDepth 524288 in
private def p31111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3de430d85b90b363dda392c473213e2b9c25e842b0baa1c94831843a8e4b427c57387250e721d8c84d509fa0ae2ba48488ae5213b19bc24184e1099613b2848d09d096612dc848509d88ee13542ea84e70e661d7c390875d21362b9c2f78ae315ae10ac0a9843aa137175482b8ae92136138484b8ad9067e17ec332509b8c1218aa84cc15120a310ac82850978c1a18aa849c4d92125416e26c905aa12b05ec0e0509389ce1cc43b4905b8d7a1d9c82d505793da424c82b8adaa12712fc262909195c617bc573505793da257c82b8ad9032217548488ae70bde2b8c56b842b02ae11cc8285091a0ae2b6419785d520761d743af90818e020d3a82ec4c520b9418e0a889eca0bf11cc2159062a0af415c5378adb21022b8c82f89eca11f3e44846c34f21171cdc39c8704a11312cc84450698ed21d9a82bc4e321022b8c21585d520ae2b944af89ed08e612fc0a8843b0e4a1ce43b1903b15ce132c3389068a0af420482b8ae2a113054c7e250838672138c84150878e623e42840c5ef15ce17548408189033a29bc4f684c520ba2b6a842c2370a3542062f78ae715ae17c432185d513da420456d508382f63e52840c4c520761d843aa86f10ec61ce435c875d0ebe1c04840895ea0bb0cc482e5081901620340a781a905d60d3c0c582d1065629bc18c817b1f9641fe10482fa8c87190c57185ef065141f623b84e6a0f7195c83cc7670ed21bfc1a7504b8b62412a83bc4dd20a541d61c283b0a0e71d7c3ae507189b60cb40cb81b4a0df1d8482c843aa0db1c9439c87630c5541ae7dd8f90a0b31d543914643a0b22ba44f68adb20be29bc271832913da175431c864320d341a456b505f8662417a834c157097e3f145729067890613b27e2c42b08de10ec7e28f90a0cb1364305903b0cae1d743af876aa0c710ec0c190618e421d7c354505f89b212fc21585d503162b5c0ab81a90d661ad43af87550d7e1c8c0da84530875417626c860b20761d743af86bf0ed6416e0da84590cad416627083230c3a415c572866f0676199282bc9ed08de12fc21585d51f221ccc3af8721087641560a8895ea0a7120c82150518876413e39187550d6a06a2826c62b09ce3eee7dd875ca09710b42f885750a3541262f385ed0a351b0e39c86c2a08f3ef40d450458ebe1aca821c4cb0ce213c2820c34f207f1af481ec7690dfd40ee305862aa07306a481bc6bd206b1da435845a389ba168a0f7c03b03dd40ce266836d088d1b3e1e18fae8d0f01dc36787570d0d40c62aa846aa05f1874332502d8a2214540a182e08d5b1ce4356502b81260322814c5310b39409e0f0809304be08e2812c11b0191408e2b9809304c608e2068c09b095d0336066800b01a11b66242846a840315ac80f41ed80ae075436c820109ee13ec0f69015203d1b660ea86cf0da21d5c3ac86c70db207b427c901ea0430184235501f811a089280ec4c70891406e1ab83d106d540663128328a02f12bc6a383d7019d40567f786c68e271cbc3895013819e40461ec83e1095d403e09f804502b940361eb84ae8b1315a42c4500b811202da804c357086e0da2803c47d08d540167e785628aef01342bb50038ada166a0d0c1a1033e0092349c7590d2516be2d7851a8ceb19d40035001820a0b2a7ffc19f06311d4636787570dc71b8c16546778cee001a3a7c53d0b3518d632286351a8d0e0e1ad83df07051bae1ab852b086e0daa357c3db07aa12ba342c7570dd51a060c286518d0a1aba2f2c4a907d1056e2f2815b0d021d42324c649093219423a5c06308d51d261ad83828e231c443a5874e83ef0774023827103ed1b5e36b87570e151a0e34187489ffb1d5c36746d383ba013c2a181fc8cf719ec36943f586ba018c1fa8551071d088e2b482229ff716647fcc56f0ae212ba7fbc6d10ddb1d6436c467d8cfa1bb27facfef0d213fce1ad804f0a860dfa7f8c35b009e150c1c046a588fe112a0acc1590d031a043524fef8eae1b5a1f6c5730b390f9e1f6849707cd1a5e39786969fdb1a54387c7530e1d17462e882e0840b075c1024feb83ba07da7f4c1dd009e150c0fd46c98ea61b227f3c529006e07ca7f2c57d013a08e27f1c13f0ba20c24170473d8cf61cf427e45a3898e11ec277459f8b3e14042d14fe18c6a09b42cd4fdf83b2015c1004fdd8ed21af27edc53b0c8d3f6675b82e91c050ece02a83b29faf137424084ee9fab1374216847b08d53336109820b19993ede26e8fb69fa7137c7d84fd1812609540644fcf87420e6c2354fcd8aea16da7e5c6210c3e146a7e4cf9b038e3f1e0cd80248767151c10143ad8766117c1d6457786b6110c29f83828aeb15dc2ba84ae9f8b1ccc7e1c75f0e413f060cd809e9f7f1c8c3aa86b49f7b1acc7ddc75f0e65115e22c84570cad3ee626f83851f6f0eec1fc4fb58c2e08ac190831a9f6713747d8c38507f93ebe1c284dd07f13eb626e84c909d93eae30b864e9f530eec1f14fa789c218743348fa585420c6a7d1c6bd0ed21a9a7d0c6571f3f1b0c39c876c9f3b064418043178afa12ba186c30d013608e218ac317095a0c527cdc1750332071a7ccc58b0b22146a7cbc58d0b26146a7cac19d03813e4e2df85bb1ed53e4626a846f0966139a7c7c1c1033205726a3c091012a12ba665c1d503dd32866658033005a3282665cd470052332a7c6c0450195) (ReplayFast.packedGroup 6 0x1844850512581da2cfa891c34903813ec62718fb0a243030c0124fb181fa3ec288fc42b087144760a7911ba2020d5287ac46b0a9b15342b150db89b6436a597c1a90e6f411438046bd8b4a3f4a224c18708911a9e25f90ea88931cdc0c590f5165e25e40b6911b0d7a1da435386b1219e11b423c8473169a2d8c21685ef099e42ec5aa84c30891446e0c584db036a0cc487c8b68a19f433c0c18b632233051c829c47f20a52cbe39b90f5223243e4597911906622b6c4b65119a22a446423b90f912f9446688a84b9031643e44be816d21c9445e2a6846aa22b12e40c584db06622b9c1a750f58e6e136c5a184b912e205b423b907d0e6a1d5435590f4a227055c0d45111883610842078b3d16763ee459f505182ae4142887c6ef0cff001c397867e95b712e40c584db15b544360b68182a2170cc41a74449899e06a40a38448a05f13848174737830e1cda884c0ef1f5d336e2419106999f3424667820f19b5441e26e84eca0cf15d42a585b6950300f4064418789ba19c4265906682ff061c229817e915707244684737810a43bc5428a8d1502135425c8949039a11dc0a7907d0e661cdc39a875f0e721d5435987050d5606bc1aa818701420adc1618069026a22aa882c48f090e06a2881c2e7035144060c190ff917e1c0a829c42d20a542ee21690baa06710b481950fd86de0f9a87dc4d10c8d43e630b833b21ef13843358664a1eb060c0a78b28a1e706240d450538bde414a878c473219d43be19e90e31906420a876c4d10c9943ae0a881a8a083136c820503f865a05b41a7903f20e143a68398700a1cf1314872c14f214a42c40c14fa7867606747d390e29f4313647d0507b89b241ea871c4e302f606740e350e18322429286fc3bb095d437635c87390ec53e867d081b4a05f0cec81750dba13606d281ed03d06a143660a381a8a12b126c2499094a1af183483646f58ebe1bd286ac4dd090213b2383c7090e0d434e0378184a1a30b241aa50cf82a2060a866c0a71a6d42167e59084a18303b47dc5085866e0c6418d82db210942e62a78562a14b053c0d4505b8a6e07e281ac18b0c160ccc0d4903520b5414e2678448a09703bc7dc501d897241f2641c0eb03a52ba62d282b095cf1bfc38287690e721af439b904b03692b962418ae3885a407256dd07d02da1cec0da86c58e121b12537c4c909dd27b625c847720fa060c4afc735117f1d543554643869e183c0cb86ff0ed2416a042cadb0c862ba426c89ed010a29bc19890b8810b27b48298adb0c862ba4271895f15ca072445f817b010a18043388ae706520b3c30584c505920d5479587010b8a2b663af875d0c59021624188bf15b60b3c164808519064294235495f89c627b48298adb0c862ba4272817b12be074c571832b065e2b640ce90c0a1971bfc38287690e721af439b81b50912139a829cadb0c862ba48298a6f066213644f690b98316257c0b69041a08206d2829c64315d2138c8658ae520a642e43008adb219a05ec7ca832915b20cbc733503da07a1d9a866cae715b627b4262860b09b20cac1a786ff0e021da43af87670eba0ce432c862d064e16e473550cb95b627b43218ae912be05ec8638ad921930cbc57150c789c6431a85cc4e3210642e2863c33d1f2942e64f68adb0c862ba456c832f12be2b8c5729053064e39ca571c4d9097242e256fc47709aa065c7d181b495bb186c30c851a95af01140ae801b019d1c8e21886190ba5190e391866f15ca190c20d8ade8d4b10b4352464393da190c391866f15ca19ac57384b715ba2b5c86381cd09aa257c83e87330ebe1acc8628ad9032206a40a38151217e2b8a862c4e12189431e391866b15ce27b456e866f15ca12dc26a84e108da11fc273895f039a2b8c39981510ebe1acc0d4819115b2431630e83410cd1430e07683f8a17f10b485f50c181d6071a85fc4cd089142f60d881cca15b10b42244add8e4619ac573866f15ca12dc26a864315ae42b47c884e715c6106c210846d085a2b7c56e84cd21770db422250ad89c242b456c861d067e19a2856c7330ebe1d7457382fd0c1a0c9c31685bb1cdd41561dd83e495c314c42cd4ad78e4619bc57285b5081e2b82406c42d0889202e39c87368e4720344058643215a181c4f6872314de4154571834515ad42a62b69028a0ab415425f818b03521acc3af895f0d5205b423981828e47257c4f6872321522b8a85cc477216f423427350a9901a202c32190ad0c0e0d2456bc42d09c2199433384990c3618642a584450a6a146a391c4e1085611cc25f815121521ad43aa872308760d1c3328ad70c22178457350a9897e42a285ac191035142b623f848312be2b8c8568ae4a16706a4858d0450d5142be0c5816d207206d27d1cfa3030542b62598f910e661d7c35990a913d942ae0b69070a15313840a881a9031606445378ad90c3a0d0433250a78e6e1ce43828354a14b0e142098ae0a14705e41c4846a810b257c45f8add00de33c4041c08300120212850c4e10692199284fc2c906a1426e35e876921231bfc1a850638a9614c42b15057868a3d8a825c45309cd190e321895e8e4b17a42f885ad8b5a16c428d4643a0ae2ba4270909115ca19bc32183450cc9190e321905715d24244572866f213e1c9457185f1101a202c2f484e1098e17f47b89063095a412a831c4e10cc6)) (q (ReplayFast.packedGroup 6 0x281c21c8445023a048c205841708422cfc59e8b431f6e13341dd805f1f8b451c1f24815807e010c223481382fa017c2354445810a2cec2ad843908fe2cc4205841708422cfc59e8b43099a3f147f39107099a11fc40988150bf21114406846902fa05dc1bc8fb701c600927f3c4cd19d2170c2e48d091a0e15b42cd85391f930ddc4064fc5899a0eec093812107d20f941fd837720051b3e3678a070872168c5a18b311f92106c8888b3d022e3f127e4c5a3168611fc20d840f167a2cfc1b68ccd870a0eaa367ca07087211fc3678ccd1f1f131c88346cf940e10e4216847f1662204c40a8f8f023a048c03c807b1f8a2cf47e48405167e1b3c3908fe182ee00927e4ca071662204c40a81cd0ce60d240bd87549f8b13341b690bb07ce0f9429c83bd0b353e3e6668a07087210b423f84dd098e3e3c2fc90ad101a0dd47e7817702b93e3e1d6907506da2cfc2028b3c999b2d0c89281cc95cf131481a49ed89aa27b23b4c4d521951d7e26d90ae8eb312fc84c475789aa2b9a3aac4e31f911d4e2718f8e8e9b12cc7e24745898a42920f7c52f03dd1cfe27190a28e73075c80f472f8a4e406a396c56f1fc11cae1088ccc876708541d9422383b2088a38dc1d51fcd06de26d81b683ff075c0ff42d583b60b5216bc1db05ad0b4e0ed82d2844b0764112422183b20882113c1d9044d08a60ec822886cf0d5c1b3436986ae0da21b2c35706c90dae1ab836a83e707540f9443b885610ea32bc4d90cad06ce26d81b28373136c0dc465989b2196232ac4d90ca907c60ea81f083d707540f544918e72124235cc7390d71001e3a980068d171d4c34546778eb219da386c7590e191c663a6871a8de31d5437847178ebe1c5a37ec7690e311bce3b486f28cf31bf433c47298dfa1d1238fc6fd0e3d1c5637e87148d431cbc350468d8e5e1a3233ac7570ce91bde3ab86f68d371d5c34d44fd8e7e13f2248c72d09211c6639484908e2f1cac24843b98e2e0ee233cc7190771001e33c80068407075c10141b589b606d28a7c01b05c142ee23e84cd2175196e26c865a8dd700e4375420183b208022e8c1e30ba107f60ee81fc86f70d6c1bd438186b60e022e9c4310ba50c360f0830c828b10cc0a241f983ba07e20fdc1dd03f513ce26e84f289e3137427844ef89ba13ba226c42d0899111e2168446889710b422543c586be0f121bec35b06f90dfe1ad837e87f3137c1fc44f589ba13d21c7c35d071d08e60f0823887f7137c1fd43f789be0fda1fec4df07f90ffe26f83fe8cd31384334466389c2198a170c1e305c1071627181c4837f138c0df4f9589c63e520e0c4e30381070e27181c28ccb1384332466789c2199a8a6c48114dd438e19c90e2a1ef184487b502383c2408a7f2c1e11fc9452e2408fac9f37138c7cd514986e20f928a3c04301014516021807ca28705ec1a181c789c6071a89bc38708d54496207912522212d1e1dd83e88d031a0439d4adf82da2b7a5a0c03d00f92ca61a390948e43137c1c2846a8a9b1bd435f4445898e11fc21685f9088a3f5429a854c88730d2c5a28b410e4225c423984390cde2d1c305906f16512a161cf846a88732d044b88473069610e43908485168a3eb489b913903922a140b6818b21ce2ca2837c5e120dd44e61a59139010929be26e8a6ea26f10e4390907d89ba121427a472196820d2c5a28b4312e2054423784d50856131483e87330ebe1c8421d85e1165110e65a0834b168a13140428b3b0872120c4b88b4302a201cc455c4d522851ace26290b488732d0459d847108560d2c5a284c5010a45144b8815100e644dc8a3875f0d661c84395843906c20d8c59e84c91f5a19bc5a384d90c1645240c588aaa29312440d383b501420f928a3c6a9030205b4455ca85084a22aa89bc0851676156c26e8b41168a205489b8a6f167941462f09050a26f0f1c2c083630b3e39fc89b8e7a8e3b1d8c39c871ca0df10ac262906ea28b2cec5a18971010a01cc0a884d506962d142629143a16e41f28a0c18b035144fe29b8562a27b182c262862aa09b1354826506f8c56055c837501d89aa407289cc8d1059e0b1c89c513b81be0394012513991a22d1459e859f019a16040538d6ea26f14d41bd5051898a4142273c4d509cd44d6859817ea0b71d7c35981ae966f0eec59ac4c907c51d763af875d0c552cce26d816d036913b625f8151216911260ee905a869744b45988449010a0d2c23f8483090a2ccc59a434b966202142248b37226a0d2c2768b688697183c19784ed0695433e0a3817e8d5722fc0c2434b92f20b141a5907b0e06116422887550d56433a59bd135166e13b626e84cb0ce213b289ad13709aa1c2489a897ca26f13544b79135858a429c80e5043828e42b27dfc4dd20852d9630a86130a352d8e24d84ad0c9d2d362158151216a3efc21c4b35969a2cdc5b1913312f12cce26a8b6512de2ccc59a807302a2407485bc95f02fd2d965b28709865e183c85b845120f51aee38486ba96cb25f45a88b65226701cc898c4bf02a205fc85890b4a25f0c8c325512b8996441a3b3c76909b21d9c32b50b78972135419790b696632cc40c38b42966311248958b30a25b18441a290f6a25725c426a901d09721ccc3af86b321c22ca2894c4b90c1e06441999093a126114c7d0c4511f41430e27183852185448e2719122a24f) (ReplayFast.packedGroup 6 0x146a0d3c18b0972069a372c08d0dca0b2a0f5c03303d5405680a8224a51300d41b38fed01614a1e11e9285805a332a941c03319951b963728224a50301dc93fc7150d1d49f60448224a4f703f48715241807a045c92052798a66152c2bc85e90a352ff620d8bfca4ef10142058c0097fb103c2108bfca4eb15b42cc516588fe133c8b25273874a14d40218380a4e34234273526f9ad23a841278f2ca4db010c29a83a506fd3a062b9853d04ba167272cce851cb2171c740526b84b6011c067526982460f92933c25d2485499626784d10e91334e007801d0191331e29d853f0c9133166638219042608746624cc7998e086c1078cd29d1f49947994cc79d1e331a932cebf04923612931cf011d6e08f479552619d6e35fc1248f2a9c6b32fc71a820d1c4d495e92b8ebea4a749849298d5b048a3512929c24724a549866c08eb904863c0a92fc11b07f1497610782131d41496e29e81faa4b30bfc78452579b0a090c78452558a8207e2929c24f1d3549460238feaa49f15e48134fdb9a8e45422f9c4cf0be63f6c4064e1785ca385a6a6cead1a9a0934764524d85fe392a925c2451b953a3e10a8e8ea49346fc870524783ce3872922cd4724520322921c53d03f106b626180ad035906be263847b09e106960d28489035d490604780caa47f175485d523d8126032a91dc04b089948e6025804f088d48de1958adaa467203491990aca46b42b4406813f246701340ae52318932126c18d522f9f3605e40e3875509560e341fc417988d205e41fc83c3004948b61fe83fb08d248ae25581c6a06711f48195229808a0124223513ba43244ec7e3d219038a070c0bc8fc6a44f03840738024a3d7011c8f5522588ee139a911c4a907c548860ce81c2a43f0d9c386869ca43b0e3407483f8a437397c6e282e31c4115362a68300a43306640ba81c08e9b17843a65035896640d28ced19d06cd43960c590e4a42f05b48eb521589a2484e2cb864ca4231ccc80e520f807a032a82fc15320bd48361158314a03f05e480f520b899213ca904c4810761481e0a88dd0a40716049015205814e130c0d552038c1a18b2900c5110b3947fe1e284ae892312443b1505f897a417a836d06d0875186e30d8668a3fb1b2434a50d788e612f42f090d722cd47ee2c3862ca3eb47d48fe91fb1de147f611e82491ab547ee1218d68a3eb3a848fa8e9aa3f308f41258f02a3ef091479651f5847e35128f9c04b23e315040fd4adf86662b7a7d1c16d1f462cca8f7c48709cd0aa615483f8936311bc239847113610aa615483f68b6716cc1fd51ed9ef63d541728ebe991b323473851eb8a7a09d40fd51e986c6447a8f3c08d0441323672f82e51c41321e6468c5b05ca321a8f2c22b0635478e1158278a3c308ac18e42338466146a372c6ed0dc9477e0c884c5035547766888ca5021e367a8edc4b9228147663b4834ea3af053c4f651d5832206aa8e9c8bf21e1059e036817e82c3059c0068160a3a303f47dc51cf80da44d28ddc4bf23763e428e6d0730d7d472e3b186b90e894726005807ea38f011c06451c5812e00921dcc73d07711b863708224a387182c837474f8ae61d3a8e0c151097e411a8dfcfbd203946f60a884bf203a46ee39990452281411e823901ca37301745a051b786be12ba8dac5e1212d46ce2a58adca363081c01251af95ba198a8d6c1970666183c84951ab808e07ea8d4c56d0a35469e1dd829707ed08de11b831aa34b03540d951a395ba19928d0c70f06cd45ae0cb916aa33f1604505519d8e2a1b328cdc53b06fd46660c581b4a32f0e3c23551958c1a1bf207dc38d01f63eda8c9d14123233ef4273518f9016139a8c6c08f0191462e30e8668a3130e141fb51878e662d168229073168946161db86fca30701241be518189560fa28bfc0490a7e0e0281ad035087545f61c0853b07d145ee0e3917981e203dc01251778cd6281a8bac0fd21e6071a8b9c2db0ba545c607e81c6a2df150c3a4516d8ada16728b5c333166545a6024837e8ca319443b24b3b82a62cec8b3c4bd02a6178421d51658bde20328b1c4a907d5458623e85f106e620328afc3470cd1457602c807ea2b701fc8acc01502b9455e1a491558c3a19928a9c60b0ca9454602280c8a28f0ef428d5139891e195a11ac23506353e3e23d8f8ea24b06740e35043803605722bac5d520850fce2ba83f3078944461c283f8a1970ef42574fe182fa3f82857c48314dd428e07783faa13303bc099506182da062c0d9505b8972139c0c587311fba06ca81acfc30e66139a80fc17500493f9e3058656968b44143154b43869243da59fc53f06fd13f633f84fc8cdb19b48174b3d898a425a59dd06103012cc604980ce940f18443314971a08a1d12222c4450165234607590e28d9f19bc81746a9865643da222c0070d2910e65038439088a234435485a3084e2d0a354c44511a2281c21c847f03a63e3c89c842508262cec59f836d21760e142fc83a8888b111404289710d9e2cec0398a0716622d14262843908fe168c5a18409082a2cfc59e84cd0776407c1f28fe7088e0284354814720b5407e2228a070872168c5a186cf1676102459f8415167a0eec042897100e60de481a8cc3203e257c80e50358102016402f83f8a03f11fc0bf85fb2037051c85f4fe788fe433c2234445810a25c43678b3b00e6))) (q (q (ReplayFast.packedGroup 6 0x464a9f5d2650c8d08d60d0823500494fa62d58a3aa0ff0cdc83f443b82a210ea9f3c15116fd4f96007802102b94f8e91a8722a7c342b4226847d1fe54f7e45f910ca7bb108420d8bd2a7b714ec3a453d9848a38fa9ebc96303ce26029ead07b27774eec1a753d3864248329e8c2bf06a14f3e1278e56a79b1d5c1a853cb88be0fe297dcfa3221a122497d5291865a4a429e4c5a5261b0cdc98653c7a31e1c129e2c32d066228d29e1c4d1018a165c5a353c180963faa9dfc2cd04560aaa845d08b1f21478e16691e2a1b3436485653bd83c6077c17d500d899e10b430b86390616403440653bb8e02411488253b9852e4d429dbc757069d4ed60c59040a767175457253b184224a724bcc2bf12f14ca616289fc82fb05f499453af9fba41c296dc38525b54b8e03c817d25c54eb6512815314cd4eae0f181e106294ea66638748a74f126433253a5a43a06829d1c33b23160bec14e831ea74314ec29c880ca73f0b3421c539d856e04d29cdc4c50b0e4e2486e862ca733034c09853978a12166a5ddc421081e2eea9cac5150b354e4e1bc83e4a69b12f49a6502180c6408297ec4b725f94e4602c8024a71f0d4439b81aaa2fb45f41f2538d8e6e0d3a9c5c7372713130c05681aa82b304e40ac5387858a27ea97bc2c925ed05660ac86eea70b02940d55383857e0d5256ccad90e014e061ba8815245248e4028537f8b5a4d429bec0c507cd4dee33d928ca6f312f484b5377818a04d29bac60d25ee18aa9b9c3251ccd26b6846888486ef0ddc6744885896e139a440c881082610944d648819102102c44253718b6a4d429b7c3251ce54db69b08ba8a6d705b40d95369a1ba06aa9b3c22b04f94d9639b8354a6c70cb41a28e66a6c30cc419b8e78a6bf0b141aa532186764c829aec33b23154d6e29d837a8e3b13048fd457d8afa0f121e9c71d07a54d3e9a783d2a6b30bc42354ccd890233329abc47b24522b8a9aac53b0a620ea29a9cfe10e411a263498688a6a30d14334534f86c21754674534d82a634229a5c3450ccd4d2611e8ebe89770edc25d468783ae0154343534785720d529a2c34f20824d0e380848f15b14d069a08bb506622f3a9a0c32d06662fe299fc047261d4c7627f931c8c47145c289835f0c454cf64b28071110d45be027916e9a1701cc685533b809607f2183c1d903b60c1a99cc04b24b54cde09f82e0a66b141c28a859c95c711ec5718b3f0eb14cce2c282c1015235ba900c50324014cc67f284aea65f15cc11c532d83ba078413c532ba64a14ec25786210b314ca610382faa64f04fc18c53258a7615c42cc53238a7a07f2990c5b523154c7e2b98598a63b14242cc531b80b201f298cc2750b3d4c5e2a0826723554c56137859e88bb117425753138a0614442cc519589b64652988c0ef1fa54c3e2a081fca61b08ac158530b89be0e141f9530984560ab2983c4ab07f1486e176921aa60b3eec84b51b1856646c415840e3870a038a981c0e31fc14c0618a82ef0559186e93a861b0b314bfe03c83aca5fb443497dc95f24494be616282c911994bde8748350a5eb120483a52f3858a0b2443b52f1858a0afc04252efa1d20d528f0c61723c14bb61989041091e41ea975c5810c514ba61ae842f08d54b9e148828d0cd14b8e073820725c53bce779824d047e3c2a779cf37048e3bca972d24303f2150432352e38712019a48dc3b107561f3e29a87488e2f107c20d8405123512ee21584bb0e2d1f363e687cf004946560cb9194a5c31ffc4018024a4430cf491052df81de444296ec17b0686071296dc0ef0b6a0ff296cc4ef08be11841fc84ab037d47a625d91e88a1f143c0ef81e10a2a16dc156505f8bc2417a901c4c124052cee2398b3a9b8715cc6e15287847e49f293bc40f24ed49ae10b9286a3ef08f48fb467986b219e282ec18b20b946ee049926aa2cf01047f5512382f6448a849c47322cd07be0ea81ee8e5f00d43974fe383c63f8a3acc47b0eb141be0ab91baa0db182c1989092a00f426c0db43f3885a401a04cc4af01320fca775c05f073a0e3a762d051091e41ba74ac19d09c6185c26884ae9d2711dc23988669a1317848364ce988f6131c4064ccf86be0d7407783f8966b0d6c1af8b34998b3314667821504363a52311c623095d335e256864c998b3424775820d1d891cae6628ce90e563a4c10b8cd6a5af0ccc96ac6571daf11640da430f861e12ba674ccc519d23a941068ed6a5a711fc22352d182a6053c3e74dc384ae16726decdc305ca36f2071c0e307860fe23acc4c7088d18be23987588c5318a4243862ea59f062c84952cd8d8a1dbc32c52c987020f8a631cc7b259231aa1c1c0490a760e0a1d9c2850aad075e0eb83b2985330a462d820d18c546e609291b8a597017403e52c9847a316a963c00f019d4b1629b91aaa587429c7c842d78b9e0b5a960cc3718b6092463d52a980660d2c95452bf8d161b6a95ec19716654aee29b92b9808207ea95bc077256b1a3436552b38ac64ac6284859ca55f138426e8672a55b0f445a452ab8556154c2db52a9a3fa07ca8d8c22d23614a9e33d8204a54b173c09c82d4a54715a411251fda3fa02ba950c697015d4a7e1998b0ea53b0154946529b811a089294cc56b04494a5e08080caa52b0734626529380ae4a32948c33116014a3e02b8202a51b1524101528b8b1e) (ReplayFast.packedGroup 6 0x1662a49c36d29220f942b682770b355246266836d07c513d624184f4a16f42dc27340d19fca15cc0688238a02b423480e4f9d8ad23e740449014a91f00cc2b48089016e52367fa8224a90f078c0f0831ea90b10c417054839a5e040c65d54219fda02da74cc2471d314e5e27f9396a83b077c0f082aea7e30cc40c5860b20f64f1e22c9040a3f3445c7e791f788fe0e0236cc6d90ac53e4e7c98f6d0b8a3dca74dce9b23f247dc7784e9b9d423ae41208e9aa75f066c0df533d831641448898453275e1ac2889c4bf22254aa686184a30e41463e9f8855ca08f09948b34f9d8a52093c94148ff898a4fda443c88711fd38b6262943e9243053c82349198c1a3e72464c19d123122861988e66910f232445088b91242139c23b8886914322e449084b9114124969e38350924711448c748f1865e0d3a464c73b0e0e4d7c46448e5865a423245cc8f111ca22e481f888691e338b449188f1124a239445c88a10ece0b1446448f18d9e23c2716d07711ca38b445c524da196146a48cc33d1f6923968e48925249a23c49548923110e2284472927b123223242d582c526be1bfc834915308b2114488e52a9a49a23c433888e502c22284443814f1c120c8416792f11bed4936926818712454a6e1979080a49b23948e48925065e0d3c4438701208a228426290e0a393120c33790a12273126488347578dfe50843ab9069221f114489c4f53867a0c62742c61706421932716c1b1039536861988ed721212b8e263881515c5320e05f80c7004924260bd872d8382320c0e347118e225074039806d12111c4699e89ae8dbb14d41c0467d8ad24a6a169c3cb072a0d9a0edc1db05a6523a322c23b0b39178e21b90090e22178a169c6012909076ea469483290e523c0ed85fd0c020a34142863502720b44322924d05a5191634286c7239118d617182e71c59076e31a81db0c0239ca17fce6705fe38fa31ac28f027214cc2988e871c523684174863483b704e40ed8e2905c60a3c6d085fd1d0e18d6179947b1cea19f414282910dba3914742856b011a0bfc11441db851e153c168872d1ea609b42fe86010c0a158c08085d3050a19142cf81db1c5e519c7468da31c9634f4296808704864aa20edc26d0b3e414c142813903b60b4409283830756118c2338635019e0c8c01382fd1c5e519c6618e7d1b46392c169805306ae023488746458a9e158c30281df292219147cc835d06be0d6c1d591b907c9524613683288a1314242b1548f8c0238e2a46c6011ba1522e13281f8a9130224113c569044d521e300853703f20994739548585de3992a41c6011cb947267258e2f048a1c6a7a9c26d059d3abe00991c89c0f3884727820b1c6537e66fc8dd51d7a0b9c7574df99ea637e41728e069ea70ba41718f52a903041c697547f8026002c03e4ddf9bbe082c6fb547d824a00f47e8547b8b9e0b52a3cc52d05d200dc0f852b5805e4ad403b547781b61a8436f547582f619a4a39c4ad038d48b61a485b501fa48b2a38c3310ebd434e23c90d2a8df06640df546d81fa074c96e524d9cf24934732546b848a1622a34c20d042e3b72a33cdd105c63992a32cebf1c120b8c7aa5463896612d425c8a52a8c329f42c08a76a56b4ad40f7545f8986131460a545d83923f5a93fd27f06cd516e991827f1fd53ef67de86b2a8b30104a2bc53703f95156219842d02c9514e2e185bf1e8551460298029020601da937c52103ae1b461b3870d0da135169378d449f4b067430e8fa521894e0623e93808af715ec11c47678c160cc40c590db06a211643b3544f8662182c32c8f9f1665513625e86e0a767131482290730d664ecc84b544b8d621d6c3598b3d2767051c9d95449a5a617d2a23c081288b180c409544384b23faaa20c219250549bea20926f04923602a20c24f049635a26a2ceb91a8a49ba8cbd031232d50fe0a7875ea87b133c3088646a87704f40ae5439818e10e2a1bc42d086217d296cc0ed25b2072424b849b07f211a40df5435801a002c184825904721444170451d805214741e89433872e0d9aa18c25d24b550be0809401084a2f62a16c1571a4113c6241866f09e1419622890648dc305443af41b7866206da33cc6790dc106de8348fdd036d50ae2d58bb8a8531ccc8399325896e4fe27e4c5f108fe3f2296cc1c925b10f561ea9324a3d311c48f45245885a4912836c4b720d949e60f0927882f305d40bc5305896e4c1444254278bde42ea96bc19720d23f7430792d688af0cc42d58ed6836f06dc0dc848f08ad50962af9423870e0ea23aec75d0e011d9e3b386fe9daf3f7483486590cb6123c76b542186621bfc382876920d2202c8f7d1ef08ad507e13f932304f135161268d44a83b23240378b10a837257c0c0541980de2c4aa0bc35f06b60faaa0ac60b0c59504e2da93fca82343dc4e5540f8c0611aaa06cfb9052e46429f7c42127dd502e23f90bea5fb11dc97e540982da06e2a03c477110950161a293bd26fd500e10382aa813f0efc04f51b7885e46daa00c421084e23e29ffc4b720754ff607793f2a7f7165c3274fbb8c1a12dc4428fbb0c594fe630693f78b0618b29fac2bd058602129f9c3bb07f5437e26f90de888f0de422345af85560ac410485aea7e31c343a05191877646220a2c2d90289069e25c9191034d4fbe2078bd4a7db0e2c23551938972)) (q (ReplayFast.packedGroup 6 0x2a3c4a4c8d124f623642098b5e91a72344547816d165a475c50844918922480a43cc48309dd12c62588879215e2d2243cc4b111a62a1ca65887891a712c483b8b4f0b020f1c2cf84391d1219bc5a88331096225cc2d18b4b289a282243cc4b1083e234a258c439096221e42658fd690f345344ba89310986167c4bd858110f22a2c4be94150eb62d644a492d9080a25da5acc7670b863b5a545c66f20f921e64988975019a433443c4a89a07a1962258c481096213ba45cc66f142512c626584b1229a22e45ab8497080a44245af48b996ae107c46c44b1899612c41948e728963391c21c914d0996167c26384b1151603345448581219a34dc45c83cd08e652bc82c866f0ec2505446d4a898872131c2588b5302a219bc5ac9471298a2a22545ce470872131c258914d15162d4c0a8866f16b251c4a658a889517391c8a684cb0b3e131c24b85811cda0c9c202866f087244245b0908316b60cc45454e47a29a125c505841f112610148848a0c9c87054c8864e41868e199a71ed23923e12d6e4bb8a8b0dc22d6a0dac18b23b640dc0da4317862e0c7a71dd0b1030138c601f915a9c57023c7c64e2589da386e85890f09c3300bca194d9b8cce46cc3324163807e058a69cc8bf219e1d6269ac06d226134b600f8023034646da3a9c47d101a42b41ba87529973495491d8fea8dc312fc3704b87831605b4873467583163e8a114c049202d081629a916883f302341f894770451059610281f9048e059411d86751c423fa473446758b8a34b46948e271c4a15fc29a80490bfa180419183290c2e4faa102c1f9048e09040b2823b170e081465c86751a5b11240fb8d348ceb00bc29385691c3a34a4169870b1fde0b3c08d8d9b011a08a417e832283b3076404680530ce932e65c381f9048e09040b2823b197238746948cb71a57049416742058726081265cc1f71fd6010464c4205970e07e4123824102ca081470e81f71a5d08165c3820503ee07e45c382050a4e091c11d94d91fd6411c69d804b193234646ce870b1ffa075c69582910b7234e2627c125019908160b282051c320a442dc8e2a840b05941028c45196d081665c854702ca07e41238d290a4e08ec0928c4f1b3603341e3805706ce1c2c7fe8204997305940fc82471a5208ec013802f196e0494a3f80c8989f00f4092918c988b0e5c017858524dd2e1e2bf81651c425344342c047087b08ec7f541f99c7e2e1c720843d02ca386c11d94d91c92149c1c88feb03ee07e402580411a5a14dc6df8cb907a2390c21b8d9d0e163ff43428c4f1c9238ec10a8e3105de311271dcaef21762bca6cec03920112e1e0b28e1b0a3b08ec7f4443d82ca386c11d843d0892390a21ec1651c3608ec9e0843d1972059470d823b1fd239041cb8dbf24a234b41e8851d0e163ff47f592551c9210dc5c38c4f85ce38f417781d71c612e1e5c48b87099a48ea21ec1651c36076e11d916682cb092c122824f1a5a059465c803d1c76049411d81db01910b5e02d807c83b738ec092947e82cb092c1228e3b0afe07940b28e7b049e34b411d8395005a14a416781db041a38c414885bb1c8d076e080811b1b3a014c94082d282cb08ec2bf93d9049609141278d2d03b60594925843d05ae53aa622d2a51c790b5ea3c86c70d0a0ba4122824f1a5a0124622857f189e4f6411d832906460bf430b82d71c7a0c2c725863f202d0b5e09c82d6887b53b41944165847615fc9ec824b048a093c69681db009200b4294816503e21b1c21e94ef1c9110f6342815d026e04fca3d8e3c83b701241ad821b041a076c7218e310a6a077c2a78329064653bc7e592650c02191a0b2d3d900923114627823b29de53ac1728e3d027e0ca41918165099e185c21e86471a8e403406754ef888605820edc21b041a076c7215025811e4092a76c6391c9539ee73d8e24a9a3534469954eb9c9209147434c4f988609146274e7b9cf60914720524ba49636faa74c4371cf94f669ec8e6ca9cf010c8cd54e59c7e090c71054e38476490aa70c5412915537e7fe81d6a9bb0f4421b89b8a9b708ec9e054d98a82535e11d81f8a9ab39fc1cb8e7aa9a708ec19454d19cda091c71f54cf9a6608fc71f54cd847603322e7c39100fd056e21b80390272173c173815aa32f081c8cb54cb839252eaa64d1790ea9531e34b80b2a98b0d0c84a54c38392420aa60d3b30e013b5e1988ed68cb74fcc2d2865aa97f1164a5ec451030948ee027923aa2bf448c256915ea97703ac96e54b9897e0544196875ea96f407c235509186624b5c84854b5832e436aa59c60f0cb152c60c590db06a2116437f870120d241148828656a3f713148fd4e8589a2165c74254af82a2447a9a7c33115b51c668df90b48d6f19bc8aa448b8d6e1aec38c87650c5a18a4245934e8e3b4e24247871c887712fc21d54ad829e52b40d286b5208a22fc380817f022a0d52a56c113022252ae1aa90ffa1fe05fa8abc66f22ad52a626784aea0db062c83654a7a1ba44f2a52c6b1208a41a4399865708a2139a9b4d3692075422e84588f0a94703ac91050a7896e429c91245f589fe152c2fa8606a9431214390549fa93a50ec819549d8956126c1b880c307c9526e2a0933aa74f4e9c27854338a4250caa4ccffd1fde3f7c27d8738a92f119c22f846908c6445c1cf8562994300bc65054958a62) (ReplayFast.packedGroup 6 0x1f2c8a6815f00fe1fa2360c5ab0a2614143608671080a1fbc3c6cb351c923e8a360c01100461e4c3e5903d0fed05a63d086c1099205a43cd840510851b060b487a10f361b0420987888d83120c1ad835f06ba101420584ef1086209442041698f42007c436878d107a19bc3ca8b5f02d2120c3e587b710721b048cc832b22721992360d1d30d811e3643687a10f361f8442d84130f19216e2898505080a216c59a8fa3030e3922437cfdd107521b63cd886788ae20ee37f910a904b49a41d547e18d9e1e863f0801f1076335c437833f0fc2007c41d8cd710de13c43fd835b0022008c87b915510da20943d0815d02da417c433847f0bf6112a66bc7e1109a1e6c2d58cd70fc213c43fd8331003e20ec19b86530a2614342db8e7699af0734278c7e109e2335c00f8cab107520c6418835490b319bc1a493a689e31f8400f879b09e210141af842f208e072441d88590f42403441987d31d2a3a4c433886d02a2182c6848824a08f335ca51883a89e31f8482384f110de216c311c4830c4513c63f0801f11a213c2418d1d30e0513c641d8831099207242785047880a1e6a81ec15f02a2385281bc18b0e89405e0e992209957074c84147e98fd21e9c3fb806f02a232aa806c35b0022008c0ae9009899a4b4a7f3c11921c53e8e1ad835f09920f924b8c9710e653e3625c90ea9cf7051c2ea8d2c9c9303142cd4e478e6e4342712d1bf09d934b626286b30d761d9484b4a118c1e0cbc2d58a8889230cbc50843b78c1a135c1db849090d3072490548639e123ccc1208f76909307242d1476f8eb247cc67446c5868e51d2236c347214205eca39401f8d8a11b442a846d0f32007c42682fd0f361efc2048841090a4074399904520e61dbc42890f706562b6c1a488628edf0d6c3598b3d028e05442ea844b10911b1600f846d0f361b143f3884d16ae121420488408d8b11b43cc8333032e2ccc362876f10e21e6a419c8330fa6131425f885e906712dc419485d895a191a00fc46d003e120c5ab87e68c470724537401f8f3610142368187108606c424184dd05fa10bc011801f0992188a236c46d10d234b442e46238346188c8834d2d865a065c5af81692081326630684c523be1acc3168031011230b60598b6b9fea4a8a236c7e108da1e82434c7e108da21a25acc10109ae0f1c1db84c3240a029c06586b1185a1bf2434ccd70f41188e337862290bb11b43c94847865e21c2419c4b9096621723f0c40f0f3511b6419879b207e11b43f0886910ba1f7c19788710eda335c42348718c1e16ac32c47afa5a21eba434c7e108da2d644348cd72192217a434c35b10d24594438485f86b6217a5acc4ed208a1ccc80e885719ae21ba42bc4ed208a4a6a3f0c46d06b60044011801f00321e9c40492e1065e45943fb938d09d911b63f0846d0f4e215c3fb87330f9640743fd446d89c6335c0bd8b5716c211b44338869110a23c6197908c8fc31f843d387df19ae0cbc84787d28fc318345b384ed208a1c04399901d0fc2335c478886e90670bf4419903f0f4e218c40188570e6640743fd8b5f0f9605a471287f690af0d6c822907309da1acc59e88570fed218e3d384e106b60044011861122ca19ac69687f702be132c0a88861839a374242fc86d22ca219a42ec35b0022008c00f80190f9a45943ed4857828e175435248338f3620cc66b885710ba13b48228733068e3e4487b886c90bb2d0c3ed485799ae1e6c419860d16ce11cc3d784ed208a1ccc4428824908f202c35c84ed1f221f4a419ccd716d6219c5ab84850812215a3e5c35b0022008c0ae87588f37217c2418b590f96218c42f866f205e20cc3cd903f108d208e0c587f1a16644323e5ce470fe23264430879b108e0d6c8b2885d0f96208c0ab84bf28e1391e42f8cd789062d5a64cc85f108e120c3e593f116b12d9e239934c90bf217c4114b6188fe4ba242fcb6710c62d8443088470f36217c23b88850e761c1c3998fc32126442c42e87f116d711fc5ab4b6196ce218c3cd884710be1f2c80e934f0e661fc48228b6121de20ca5b0c79b06b613b45b04b6790be1e6c5b387f116d6218487b92370f952dae3f887cb0f3611dc4428733208a062c3a2882296cf217c5b38833033a0d044844b678f3611dc5b387f116d621844428733208a2d5c23f885d09da1f2a5b5cb6716861fc25b3c79b108e0cb456d87ca96c3459442e4b5f89ba120c9744b5ba7b238825acc7f116af138c0bd92e896a3129424f846a969f126c66b46fb800e1bea5a5c07322692d26267880c80031a5c35080b30002036228fc51f072e367259cc4830cde181a596d01d029e461a082c1051b6d2a3e0828c98951722142288fe6950f134486f4a1188ee0d3c37f87030e0a41a445f880b23de060a4bdc14f295525de0c388d292e7204c40a807c9293183c54448d986523e9a469c8d312e62d9a469ca1112f625245478adb02da40743988fdd08724d3c838897716d62ce42da8b5f11a6104446c4949950e252459c4a8792f6284480e8733208a12e48708b2c92ef0cb41988b3926ba2daa4baced7210d25ce508843912f6120c4b98a8f12ea22fc381897721a223624bbc1c914de12c420b8b5692e740fc0b68b3912e64ed24bac97502fe25dc0e488d900da02124bbc97502fe12c4039808492eb053c596497386561adc5b584390662)))) (q (q (q (ReplayFast.packedGroup 6 0x120c3379106918f1bcc37f472984363a42375c17b01d6071a320c433290914de1648766885f16f470a43af867a45ea139c60f065e0d3c83d89230e0900de216846308b64f6c9ad80430761009e01b8c55004e516401b8c55004e01042178c65094610b424a8c6f04e631b43948c3315d231d47fb8c3b264610dc63883eb07a22c545c88213075d09ce01b8c5518d2150c1398271235509ce216803718aa45bc63484a3092a0fa41398fe8875f0b9c62f82ef18cd009e01b8c5518d230942178c65094610b424a83af0a6e17f4a2b8c7503ee1124369933b004e30cc11d827318da0fac61d810f18e20f4421b94dd0dd62e4438a814f0d3202e21d7c03718aa31a42178c6518de0ebc13985c718e10ebe6378729006e31546348c2508c6116c7f48c6d075e0e5c5888641267231d44638c3a962331b4619842f18ca128c24a8c7107d6093495648c7984a00dc62a8fe918da0e5c2178c65043a10b421b8b108e5300dc62a81f718d11b3608e931a885f00dc62a842f006e315492a8c750d9a00dc9e08c548d9b00dc62a86cd18de14dca458c688d9b30ec01b8c551fd231b421b846308b61b342ac83af184a31b41cb84a3085a12543888c43024e30cc1f283cd17fd1b3601b8c5522ce00dc62a842f84ca31a201bc0370d9a30ea01bc037206907c602193da806f2d4c76581f1047600dc6948c6f0a460ba40f986c71ffa1ca463688c7085e317a5a9cd2918de172c632442f9a5231bc2a3820f085e4a3c61c442f885e010c98d48c7885e010c965472983e208ec01b8d2918de148c17481f30d961c4c217854519311b367fb842e8a8b0e44041442f9a523094637839918de3094016821b16a61b343948523085e31cc2a2855c885f31bc63b8101085e319446384a708ca40f462181d1052a071a81ec42f18ca31bc612802d04362d4c3638ffd207931de612802d04362d4c365868d085e31941cc807700a6015461c828f18bd10be21785c318e510be21785cb18dd10be6128115005a085c5a986cb0d1a10b42a58c77085e077c0078c5f00aa01dc1c883950dba31b263bcc25005a085c5a986cb0e260adc46381f103ca10b4231845b18e209f41698c6d0a6a01241c0891b018a074c62148c7918e319424a845b220e172c86448c79d96231c63b4b5383e208ec83848c7984a00b40f8823b16a6231c838cccb0a5a148c63a85fd18dd231e25184630d8e1b2c7fe868d207a30e41fc80530216231c2058076a07b0a5c1478c73253a317a80cc54b085d3b2e16681f096a7309410d90c883e307c41948c6883e307c463b90190c4a25dc8508c33059e125422d812709dd07c663b907116a602148508c3321663094016903d0a5a406476581f10d8e1b2c7fe868d219a317c3008c6f051e30e402982cf02020e6403b50cd83ae43263008c6ea1672d4c8388c77203202148508d2b186542861278c710c7a31a25a9cd2916a631a2694c60118ed2d4e8388c770c7a31c481e84a3085a1254637820f0436317c6128ff7187634a401e8043186631b41f5824f086e0f445a94d2980ba34a480c507198ee180463790710b8a31c2694cd29188541c680c8c770c0231bc859903d0a5a41c4339859f21420f1c8648c6d0726463c1b350c98a76166c2b685bf18e542ce2a3854518be0a4463950a1a032129410792e718bd385e1cb8e16a07b31d4634903d065141f619e831ea033406481acc750bf631da80ccc6520fa09241258c3318e24064765c2e91d9630ea80ccc69203210b41c18c6d1d9630ec21b9035174541f683e8c64a10f01540ff507d98ee18046378219010910be218842f0a6246a2838c42d007600cc63683831865411e029810900ed40f631c8c76a06b18f463b4ecb808a5152320c6411d953fde216843302c53f26251842d092a45f41be4fa5807a10bc219808f2721117622d845c9f470fc406d92a70d3d3e2e02b83f125261b5435080da9f033cb46b482471de13a767c08249049a08fc74e4f819a7e352411e8d609a7f09041258d3e98bb09241268c5c9d9714e4a1b4e9385ea2d42600cc01083e106c4854c01920e109c60043118ad64a747fb8224861f0c441874e778052044403b4e59827e057a1b4c39706d11d5e19887569c9312fca1f434186823e9270bc02f24dd1f8e01d87e289e311bc2784e15898a50520adc52b02b5367623994ae95c711ec57142d38a4e0b4a694c12900f93426294946a99af0924a20436b8a5e0daa33ec2410cf91d3e12e874e999f15b45704ca180d2328221dc473087532662958d9c96bf12e4a2f417d868a05f259acccf003d2ba6020930e8afb099c962409d813a15f2436c4cd1f91216ea0e91b0908718749d1483d866e4c0241cc47725f512f625e91b4904b131c9ab436b80760daa404c197096e4f323fbc03d23191fbe10f8ae88fd326340a88a248c3f187c8b947e38a5e46740f745d18a52332a185c30b028617423f0c24b049a34a23dbc2e305ce3b2a223c4cd088d178e29585e28f4f385c6ec47a18a524a123cdce590f271e4c2de85c11cfd1e4e72b85b91ca91e3666584f7251d1dfe2d184c9229a4b22360d2031931035e04380d70889144e28985050f1905a67c581691f0113c60a8903482d310dc70a401f89e2007c0b487e30f421e6c289850d0fc216dc40487a70d821dfc00880230032107c3f787930396) (ReplayFast.packedGroup 6 0xd14a088965245a2c524b2c9a512ae0cb440482c512c92aa64d284b904e6273248cd4c70ddd20de39887330de641140acd07302b120d65d28b1113991da619091b287ff073c739418387fe007a0b5c16b127e28bc51e81830df7299423b88850e761c1c9af89fa8307139487c90ef14ce24fc51e847713ca05b41988769069e28f20b5cac308ee05ac5d981831792221439d87070e6a22fc3999073208a20dc41a84b916e2053c88281a506aa18b4126806b15f5060e0c18aa902f62dc480e8733208a2ecc25c84e5029e405419589190351060e5d9934f0d522f2a0b5c4e521de13940e68ac3181611dc0b08be1181e4d7419d816b0b6a103c5cc416ba03a1cd445f8733208a11dc25c814f1b8e06940c190b7221a06a419a802902d605bc3fa87f3031e1bea607cacf174a2e1c6104be189ca194c5f0934f1532053c3398dd09817139487790f908ee12e46058acf174a05b48724c0ba03a1cec3838be1269e4d7c53c4be196fe485c55b4bbf8b1e08bc13f4b9198422b3c81b8ba4958713944cb8ac3139643bc4d2895720da27349ae85b5162b103c4e04ac389ca43bc31289a512ae0cdc88a94111399294e05e9120937311a4892448fa70a123c47f491983121cb235bd073212d159e5f08a530ace303c35b901d13711ade39d870706aa0b1458a45678ace2b0c5f0929d1371159e2b38be08d531aa456d45678ace1adc6094567830e159c60846b794a626e448c832b065a1adc5df4919831617de0b690408bbf04040e545d9a7720c947274159832224642628b3d0d66477c88181588acf159c5c88c0e8acf26e494e8ac327e2294a0c2c16d0662182c88585d90bbe1bfc380870320f641047ee8ed720e622fc22885f703260654a049415030a44342b38053005613f25c8cb91158641b45294b9197222efc468927b110e10446054b91865e26e4956888725362e42956d2a5181e532c81f8ac297232e44529529da53a294a953c197289d4a9623b89aca53b4a74355d4cb110d0b0e161806d06a241ec381845908a21aaa94ed29b17232c545c8806d12f54a6e1618b14a5273dac75b824f1afd49be141827927424c7a438c33310e149a626490dea4b3011ca2b525596f62e0420a8b7898eb4f9c4c04c6798ea319c49b524b96be45e477c8157029e09cc4e452499a4238141238de2a47701cc4bd52379a063afc10d8f70a36f48741dd9236a0fb185c83e4f25803e137c8db4f079e6208f47834d6d85d23c926b5ce8d05d237426a8cc9d1aa235ac6228d6c9b27364c1738d78a46f002400980ce863b185c18e520586be4812910c397219d356e79986e99ab63c22350c0db0d421ba271fce211c7e08f472752139e124d2479952118126408c2bd864c9d3b024c74e5207812608e22f5c4cf0c2617ac32541f98ad607e2902c35d07f2007a8ffcc730036002c2679233089a11f48cd4f81803a4b1a25dc4d70975356e11f8d848ba73e042e98d5b047e36026adcf030ba709341208d5a8a3310b4a5442dd8a32009416e85d2a3e707dc7f58041025545e60ab814f132d3f1e8bc8fc6a3df3ff494e4e9d807a033a722c1651c891f8674e87e11c52092469b4e9d9c3a4f3c6974e999d3a3a628a7c161240d38f62678fe91c7a2d22226c4cf08993be60ab814f1399358e77c8d63049a3c4a68fcd1f047e091c6f84d1f9a3e09046924ef7a29e50d40fd41438286068a74ccef71aaf355c1278e989aaf35041228d56a02700340a190128a9b183c0cb83330a9a45aa8e9c01b001a03228e7c03f02b9453e2808503229e08e26a6c2b71a9a092c1248d949b9b31cca1d91fe8b6316c49ae4dc99b9637342dc8dc8a37f12b424d9212a36b2c6c2c08b26a367185c8d8c4d127f546a63b186b90349468e32f8664901b133423f880ca33b165c1f346778cee1a728ccc61d063d3bde74e8ea71dee090c6b74445a4723faa035c1a5035205fc014818f031a01b40358444861b0c349984a038696280a8c7c197065a4eda8c3c17b068645ea5a2c4c5168945ce293803506cd32968b9810d022a32928b9ccbb0216367a7e4c0431f91456e291821b1995456620d8940987f0f3c61f513980aa083403b513184863162875c4ff2561433e10a8686862302241068243062143362f385d2a19313441f4468780521a1a859c1651a6e39141218e28a14313345a3507189a20f9282bc4850755414600f91a30b6d410e9208d02a07b48cc0b046198c3216b43334e5f88f648ca17fc2ff1cbd3d567b192591ea926c64d89050a06b00248ac4ff7829e473a765c5d508ea4c125ffd49b17fd34a699286c08e531ca466a4c9988de414263bc575242131d60ab814f134931ce005904298e340c417d4c6f88fe14cc2f8860698db47e42b14c6988fe48ca633c153147914ce29a85331019319635890e0962312e492449238142507a0acc13900620564a3d465f8c3a1844192865f1622248c62fc1cd1ce5197e337865d0c3a197c1958611064a12b43008909039a39bc2df8e6a8cbf1874308832520ae184430e83250cbe399c337865f095a24240e647298e523b8262ad33b1919310e39d8c3b8e0e4d7a61cc153128130ce2f88ae4984b06448e58b3c8ebb1d74868462b854e3b9a2bac4c50c1212648229073035215d43154bff8da61504a244b538096515a588c4ad068e05ec39689238932)) (q (ReplayFast.packedGroup 6 0x63625f89b1031a3e4439990450fd206a20c6cbcf13a2301c8998b2482df12fc2f090652385037e06f874d298600dc3f8816f06621b844b482c52962055c4c5416f806e1d34a6180df0fe2530c4ad8a7d058a054440087fd097e0d5437f87010e0641a48228fc3117e44140d481a51b3a10ec878818f031a00d4295845902de195454e85a70b52176c27e47f193a62b545d58663831611cc3314173a09e47a206fc74d01be4fc4a6187f1128e05cc4a547f18c16530c239934d14e20b141aa88310dfe1c0422c906920e6454c2dd8e1481bf00dc06f874c8f3b160403540dfa9861e740c587f1131a25ac06f91128f3f14c485c479d92ba11cc7628a9e8f2b304447f474d806e19cc3a68157086a23440b088608e9b1d344688673086a0cdc0e681611cf2374419887e88e9b234433981cd0e3710d48a7894a8df3067419e872c8def134404cc099225d1bb62f08b4486030c041a846c18b2a4a2a33fc46f1249198e72190b12225123e8229073091d18be2648b468c3701341f345d98a760eb22d6c27b267e09fa2b0c5b5003e16b2269c5e11a590f2616482c511950c9e24d81be860b0644694860d060907d6306819106a21bfc38086f3208a41cc18193f90d8105ce0ab85e126be2d14380417182ae1d3201bd121006d05562ea875c806f00dc0fa83c902aa11bc25f84e7068a43dc0b8842710ea239443e417188de4d742da817102e6062c20889c5193226120b9cd9b12b505c643a888b0316326443d4155806e07d41e4834521ee074c25f888912b21e743cf89cf03160b242698999065a4cf4a5a8955202a399c5548e5102e205cc0aa80a3064e09b4132867f1cea388c365871a89a74d742da841313850f260fa8037079211bc0e984bf09ce1ccc39d90450e0e448c0c4911321a221ea1e4c1d311120b2419ac2d522be19741a390f702f6071484185d883eb00dc87281f5066a0f2480e91bd0e6641142768427115d0f26335904102a211cc25f83c92972200a1e4caab11e60f245e2433583ea0cd21e4c18b02da40e48d24335a6ba16d417e83450cd605440e98653097e10d40b08dc7079240748de8733066a41146e286f903520ca4376818f047608ac1108dbe8793054423984bf0cc6200c0c581a90d6a104c45f8e4311cd07d60fa82d58692468a0fac1d30cd6054421a908302c20c946e2414b97762ef45dd840b178900de1e4803703922162072c4850c0d02662cb90fa806f00dc1e4408b81da4fca01bc34721ee00dc468809901ca134c1a390f70116504c20789c4811711bc25f84e70e6641cc82287310de61354080842b1d8a07d40a581550ac206448ea93790c1a4c942eb8d290dfa0c14045891905a915863ca834702f64ef4a0986f5177507d623784bf09ce1ccc8398fc3208a447c88281a506c207d2269c34721ee00dc46889cf1332134c0ab898889a7158469640e5937626f42378ec51305026620d88d1006e0d1c87b84bf0856273c4cc8191076e48b44e14037806e234404c80e483eb18b4050857f07cd02661a386eb031247041a3817b277a504c00f86f50dd606240a8847321ee12fc0fa84ed208a18bc380866309a6178404c44d388162e2a0facafd16962ef2072c3470dd606248e08bc1162e13b406fc2c526c901462a8940e806f05441a390f7086a0f1c269803708360d1c87b922d00a213b482286bb0e021d949018099a6be2c8a028c405178900de1e3834721ee05ec9de84e1033a18748928f95218a23640b08f250232039408e80df013210cc6158c3f004a186c2b69495006e07d402843c9a25a44840e683c90dee2e6c4ad895908de366e762894a97372e6c83789832826103c4c24b9b886a05840c589cf137626240ab85e11d8a37145a2845306521afc0d980c5059a4e624c8cd2906052556196818b271a06a237bd121039a1fc40a884730202194c25f843502c2200c80e8733208a3f0c2768d9d1b8a2554192869106761bdc19a8dc692ab37140d481a50652063c01a823b0165200e5688ec515351ffe70d81a88cc7306c7628b9a879344b41e4841b0cc6200c3ff86cf12b1200e3678ad08fff11cc76286cf1535198e1e4841b0fe2198c36789ce8cc7062c33191130d9e2622331c6bb0eca1b3c97585618bc226221e4c41b097e10ac1e48561129a256c4ac81910cde0edc33189548ac311cc0a889910d6a1aec82c8765087647a42ea919515a22b043ff88030cde2ce41a285611b35465676292031525264623984ed155a3b1454943c98fe20f2435d87651322273c890c66f21cb0d148d14991a4064bac2f0897e87931fc40c583c921ca062c889818b097e10ac1db897e87931fc40c584bf085644840d583cf079246544ca841725b626428cac60d232a1d6c3165121939e271433786638b6a428c25486628fe3062c25f847302a21fc288ad3df0d694396889898aa08316d481bc65f26a140560c5832d271d2e662098b989f5f4e2c9c14d1781fa48ac7d746f582f61bac07592e3293a1d52247c4c5091d056637a8158982752740d04c11a1d24e0a607d23d04f5302e2c288d297c335d40868d16962b12a425583188e3b41cc822871c95f7125c254864a95e706449c44ac38b7e3caa463c32f25490c0646383009553029415e938e92cb126425483e482d705ac4b28b11203a1cec3838b7f26be2bca4b2c16b1552) (ReplayFast.packedGroup 6 0x301233cc47f099a05ec36293bd0cf21c940ae90ac8fd33fe42cd467f82d6307a33cc3790e4a20320b9c4bf02e5198e23081be864f0c9c27746438c162d9a2d3c01f244d135e26b9184860f093c6994301894e071a0b8cb1902ce245206fc5511f99028e0c8860f065e0c0201bc0a3030e037c16485a7060e109c01b895902e221844c443078b4e037c01b8307084e054421a81610202074c16483371b8e05c4198883114f5169e06f8427006e028c06f85a7086a058408081d305920d0c27e946d212a12ac32189d1133228444e14643859204040a88dd11b823714418841f059e18f413583e9162d169e0808caa89db4d7c58044d9a6be29fa21dc2c51b41037e051818701bd0c0e380935e81bf037c01b84bf06060c1c21d84d904e62534837897e89b312fc4ce918f12b910ee4cc895913a20cbc3214307860e3e448de87330e76411438384ed07f74d7c539430782a200dc25f830728e2215c555430795a652e45e7430381be00dc18184fd031212fc1838f910e6641140d491130fd223c44bf430789fa12ac4cc888913a2259c19780eb058a25242d285ab07f6270a181c4bf02a20c0c27e818903524114380873326be3e44465430382a200dc25f80eb068613f40c481a90d62411437990690e021ccc7c8935f164a2bf4197860f06a2196418182b70fdd0636268905481bf028c01b8187086a037c0c6830703a632ac0b0843b111221d4837887a887705446e08dc507730c841674307897e234418383b902ae252c4c483310cfd0ee61a58959128e0d666218f9086970cc4a584307839a0c1c21a8151069605846e08dc51ba218f46e58165051618046e4430786420b34727418d886a0c1c0e98161031a055c0a8887a860f0afc21a88d1039a0cdc0b0818d02ae05444b6894b064222820c6cdc506424bc206fc0df21de05c60b889d112ba41bc4c6417182a211cc1aa87030e0a22fc405910d203a2b4a06fc2c5057e037c46488d111b5037e4b58a7f0cc646f45d440a382e2063406f8037097e10ac18382c906b206441dc84d9065e183c4a4938f06a22aa42d385ab014e028c37f86f30dfa19e418143b993a634d45934359806e0c1c4cd815110622bfa183c88b125623d4276832f208a1c0497c835082e306340b8843b0fe2107c164860b09b212fc2158191065e25249ba938f06a2169c2d485ab0bae177405186ff0de61bf4183835907711fc642c86ed12fe2304575442f8c161ac435d842e887705c40c680df0fe20cbc25f843b10ef4bcc0fa47f1897e21f40a89471115e05ec1a188c3058a1fc41aa85ab0e0223bc822917482e321dc0c6803702e1236636088e282e305c446c8d2d0bc226344188af691c70f9c1f4836f228d23664ce8b0111830544418487781be00dc0c688f7111a13b4822870126be233a430c33102ae52c23a6c2c51181063601b80df031a1d3421a886113a6222c0b0898b02ae0cdc43b81cb12b60cc46e34877a4f6104c4e24861806e037c0c6874d097e0544430887711b251c44188a7c91b320c4a5688d890ef11cc0a888e90cc622f493d92f9123a44741aa85ab08b21bfc3809069208a441432a486182a224ac4188b268e9b1d344308877083e0b243b388e30396252c4a98ec5229a11c44a848e38c1612fc93d88e30bc21d72471c413130921de43d86ed0e024d7c43b48618c1612fc0a8947116ce21844188a7111b349ec2098af090c3182c5b384bf02a251c4456927b1182238c16285ab0fe11d363a6888d131a1bb442cc70121a11d362398ec511d60b240a8874d15ed20c603690ff21a1200e05f80c7203e45ea400c0a5235223fa3fec0fd27e51fc61aa88310dfe116483491528e9b01b4a5546ed82ae1bb238dc19d067a479229bc2891e11063606f81d3006e19cc0c6936e8977256429b8888831b074c339818d0975176e0e98e72897710d40b08dd102ae05444c5418d83a6420c339818d086a05846e8815702a21c6c8368988831b074c339843502c237440b8c1570fd105be380909e81bf06340b8848301be05bc2ed899b03220cbc25d864312b512ee30792d9039227145378847097626f22edc18d10ae054406f8171031a05bc25f94cb28e22ab20b7c5db02de1d3225dc4bb0ed505be197816f27e2532c4a5474d89061d349f8894c8e9b4b640e4899514de10144c945db820210eca6584bf02a251c43058b67152506360b880df006e06345e889d32972532c56a418d81be05c401b84bf031a2674a65895d12aa4cf43f4418d897e11cc0c694b90c1a13b45a686bb06c21d949fc92030c5a15fca658a9126fa2b1a0c6c4731d8a2dda0b8c0370ce6037c0c681710bb6273c845899a8bb7176c7c891bd0e6641142768aad031e3e322edcbcd09da0cbc822870106a20b14591418f831213f20b8c101031e176c0b88f910e621ccc379904520e625fc3058191065e2642370c5350ac5176e0c78999065e05bc4c4418f8c16040425f815108e64d34a38843b16e63e4439990451f8641cc7c681a51b3a385447f8189031e00d42c0840f01661a4434d80dd09fa073455380ef1b4513f61a189088877182c25f84ed065e1ac435d81f5085f41a43b2842f0cb1063601b80df031a2f446118e2513a5063601b80df0ce606340e6936e831b19cc21a817b06861bac9de8189031a12145ab86f502c20c94704924b0fd1))) (q (q (ReplayFast.packedGroup 6 0x30841978dfe814700dc0ac833500c60c940b0803702b2221c19a91c902f60d0c07880a302e2345c388808319ee055465740a3806e261c4cb832f014505c6478888682ab0cbc46d40f1939a2e9477c84d480c71e2c37b806301e103de3e5886081e3138c0ce927b067a05ec9de90e302aa03c43e584c7085a455c24180f7106a1d848b091370e1242147e58329095e08ac1e2831f0aae144416882d90baa2ffc1d79229102a4e0413e8147051e17f40b840f789c6067493d833d02f64ef4871815501ee3f543e584c7085a455c24187ef0e12465c041838f05f6142c88b82d105b248d41d785d517fe111c0a3817182e2434417586f10e0505c65ce8af50b5633120aac7cb111623a448e88cd25f2053c9af897b0e0601cc45f890d080a1fbc0b840638dee1e2c3a6927b21c605ec7ea806306724ef430584c50f96131c216819d0906138c45091610fde44dc7e584af013a05542ab48a1898a0e3c83f815524691d360bd8339277a438c3e584c7085a067424184e324f603c43a688350ec2458489b8fcb210a12bc194809d078a155c18f85110baa0b645ff913d230e1d94914870704fa0adc1aa4761898e10b4241919705f62284883474da4f605ec19c93bd0f96131c216819d0906138c3f7919705f60b4416c9235230e1754223913d028e1d843b286f10e0e0bac3a683548f17221c3c5841f0acd1e2e443878b23a223c420989c091e352b45cc48c187761fc619e80fd13720fe23c5c887059210944d78b89029e1c44a5546f78dee1e2c3f891570f461f2c0ce84e3083e26fc3f7842513691fc637b878b22ae1fc4460814f1062107c58d47f189c6455c0ce87cb10c21fc41648831283252aa460c41f172d218681993e50fdd1fc60a78425171d1e2e8ab888d11d61e2c48b817b0fe2243c9858405123d1fc646782c52475155e2639161067a1f2c216819d22ae120c2718ae51cbe48d409d831f1a2e1c247e59117070e40c42ab478ba2ae22343c584c70f9610b40ce848309c621b43f7890f02f60ce4871867908d6465c031838f05f6445c91a88cf010617ec2ad8d0a8fdf120c8a5836d217617a42fc942312311bde8ab8ba51df2273444384d590622c8219ac159006e0cd44b084d511de1bdc33fc67f110d1bde0e986f708fe133c2f792330686486237bcbc7174227240b0832f029e0d0c6e344d592c20cd40ac803709aa11fc0e9936f0686486484a87ee814713140c882c901464dd49c6910289ab221c26a867f883a05aa26ac1d3178e0cbc1a19372866b056401b833511de1352306c8c10ded13564438b430cfd0cd60ac8961066a259c3f8896d03a625fc26a89d316222eaa26ac97f0322107447984cd10da0c94624936f08fe138c30684d5131a17ec85f923518a9135625c84d5203a218439887330baa1bf4822892511e125fe4ce896fa95a2dda4b6c8f7111a2c4447547f192c20cd44b38c23098a11fc3f8496782b2138c0bd834716c24ef423f834703a6457c59492190e4a48ca19ac159006e221c19a867f8cfe107460f4335806e056444382c903a60cd24b0c15919552466216886d099a3f2c92648f1885a12341da8575095d1c267e6855108d519e686f93ed1f950566a658679006e1c2447888ef02b120de19784b90c1e529485a415991a2194c0ac88371335056648c88d10ca6182c0ac832512c219cc3ca82c512de0b34799491991a2194c4cc8837865e0c941a186731ec5056630584b9065e20dca528a8b02b21daa478c0370cf22344384847f123212e480e8733208a23c42f7896691e3246480e84b90e1211fc3999073208a13f44788189124a06a42ea814f227a2dd24b3c4fd124b126c0c490d892331c24477870912322f345d3860f065e242248cc32508fe194c075834309fa3e6c24d81890ce648cc7b185d5065e44f48e58b72922b4eec465470991a224544e48709132d245646889150972407439d87070e6641141a7832f16e213f40a790f2922b23445e3860f065e2e84484c14f119741ec1a7845908a2440241ac42d27423fea33cd4cb006e232c33c88ef11a220d2477d05322ca01344324861a03a1ccc83988608fe305ec5d48bcf13a243843f890450baa1c041a7832b0e5a126c0cc9232906b307c41a8bca8cf319e446588ef11a2106c479cb9717862c444df48ef96be308c5d48c1711a22f3c4e8920321ba4382465cb4311960d1c32f866902f64ef42718b6108fe03ac27e87251f36126c919471da5e20d54380871d080a2d72472c3730895232e33c8b5f006e159c468841b1195236e8bc8b7091972e8460e8bc724061d8c35c90e1139119e631186789183414c2f7847f085a48cc9f2813b16ca445c30348afa06639ec85d48a18bf648d243dc1df03c20aaa33cc03710f619e204cc5ef09a219ac308809890f70f1c5a1867f20a645941bc8865a87613f2430c861029e2ddc84b8baa90c3411485a8b4517a12166266886d201a11fc216903306da50949f2851b293e432a33cc8d1078e00dc33c867f08fe4034266885913a226744e987a309fa0d0c37a8199136a3b2c9194859806e0f1c46886790cfe133423f84fd0312066491985d50fe212e480e8733208a41cc0d4814f10af2ddc59e8baa8fe32f3c6118c2517511fbe2fd92328cf303ac1a48f9b2826007c33c9413003e0d241e3803702d6219460c86f50816) (ReplayFast.packedGroup 6 0x13148908acf0c162a640a7879502960d543808703208a41cc45f8e150b0201ac53c414b858a29e2078c0f100c600dc0ac814b060506d67e78c6c829707340a59053097202640a3831923b64114380873326be139c22981b5066225aa18cc16d13d9052e82993e522ca0d6c0268c731fc250ec2f784cf08fe48d404c8147078a0c640a58837129a407439d870707f50c668299165009a17bc30b8337063e0c64a21832105f60c7c14292f10793393472d82e51c390f164a5901d0e761c1c9af8a70860705648299165009a50ec2f784cf08fe48d4181818b0132051c1e483c5268217dc0b889d08793062c829814707920f4c198834b0bee25e21e9c18b13a22da40b682bf223a3ebc23c8c17284e301a1e4cba916560afc1a543c58642478204cd05327ca0262181d0530ff2026456991650bde11fc0a38a9b0ff201341ad84cf039a31cc91a943b12b23f8448a832b065e0bec5558617063e4f4c53d86d3050a2a3497892468133414c8b2804d06b617bc267847f085a138487c91770c2219aca1e80990be645b42c6919b23fe4d4c6e6415982b20c0a19dd09b16650c0e565818b225a307c19885f7139105c60c593c727a9052e25c895d0e322aba078c063029600dc07881cf060619cc19d936f02e2109c9b0892a82e3109c8368171242e223219dc303084e073c3398e73065208ec456841b10ea1df43bd84b9203a053c3998735208a22fc03588a886070c0c33f84270cbe4d4420d85b5003e0f1490b87710676220a1e2c5b5003e23843c0833b8e4a0cea181c67f0606109c45e4303884e106c45a88ad097221d459685d5067503c6031814b039e00dc1e2867326de03c49b6830326c2308a181c30303164fc424689d086074d8449440f181e22a6c45d8ad115a60c0c25d43c58cbe0f241e293510b6a104c60d43c5806e018c0a583c5079203c40e7818b0c1a107c1e9448d9c8e1d121e9d02f0bf60cec24743c9806e018c0a583c5124e239c0c588890e8a411438083c906a90f160788a9b11762b444ac8303883e2b14164814f06aa10943808abf247e2d12175c5d5203505c6475906d11d105562c380ad273647ec24683d28297018c0e6814b0ce64dbc0b8815505d60c0c9b089d286074d3c0b691d717550bae8368e7306520bac1668e5d058a25aa175d06d02da40748eb873b0e0e4d7c57b41559ce60ca417582cd02aa251a175d01d0e761c1c399904508ee12e49af8a71029e42dc0d2835500d20baa0b8c1cd02e20f140b6830318460cc49da43038ce60c0a1e2c67326de4d844e8430383164dbc9b68e2d0e8a0cc4822870126be2c920b8c673039a39cc19482cd14f605561628e5c8297018c0aa80370606052c0b881cd26de17ec0aa803700c60c0c0a58171078a0c940e6841b068a0cec733832d13250f1632f816d15b6475c195832d1032205c33487250676106c5b7417182e217ec817417182e2106c9ae833b0b6a103c4db417182da407456d91d70e661cec19590450e0e45548ed841b26be051c57785fb2815052e181814b12b6407439d870726be29f20a5c1710cbe13840a585d50bd20f144a6841b260a13544a943c58972407459687330d6e2a4a0a5c65f0296106c19d8952829712e423f842d203a1ccc822892508360f14266940b2176437c0a390b502950f165528b11152d0cee32f93510b6a007c23f84cd27c60f120b8d02f0bf64d742da801f0b620cec32f84e10c3e0f140b8841b12a5135642c847512a10c0e0e6830309aa18344e7903f17991836192818b26c62dcc4cc8745208a1c049af8afc89ab0c0c26a885f139e2e9c0a7886b03164d74392861f16460f149af8b5f165d135618181cd205e17ec26a455788f22e1a26ac61f26ba062c2da801f078a123c2c0871d059a13541628e4f1cae09dc93a853b1a5e0f3472944d5880a2c72247cb931376123c39b8744891f4d7c58b43c58cbe21b4a0593e526fd0c0e54d8ad112b213141e28aab21c241141818a7a878b1fec3fc935d0e4a187c9ae87f902de16d44368ac9080a2b1219ac5e90be205ba175c0a1273905c625c847f203a1ccc39d90450e0e249420d935f290e246453b416f8ac24d720aac03702aa056620d816a82ab00dc03180f1983a2b2c0c58ba113921d14822870126be2c7a031c335030e018a051c5ef10da1832031c03702b20cd403180a301e24724263848309c605541a1832502de0e3c0b8899b12d20cbc1648cf712923d8c03885ab0c0226cc83a89c482e30c940b8832f05d50e3e216897285d752b41648413084a107c7938b9d171a50345ca417195fe05c45ba416f93a62c9c0b88baa82ab472449588f51116183c197890911d103c619a80a3006e056403181552392018c241832505d603c40b7860b068605ec26284c7085a138c20f89930eba175472f923521763e6c17d80fd232d03c64ce80f112d50bae175834302f6131c16483550e024114839848f227a17545728ce91cbe48d40a3804d1f360bec41881a5051e0a6c491808485d725bca6090d082e3053c418416f865e4ecc0b74155866a4724262815902aa223443e832f10ed05560aa8171065e0b469d9908082e3182c26288c30f061e1446e935f029e1e543808703208a41cc45f879d1c29055647b88cf01e353049af40a3806e056419a806301462f244e5832502c22e8c0a791c90686)) (q (ReplayFast.packedGroup 6 0x1afe01b841317d91aae33f860b16ce1aac33f860b16ce053c01b86bf0ace029c0d286b5161222fc0b346bf8cfe182c5b386bf23a200dc2098be88d7f182c5b38037084a2f5a203c03708721b0420394cb1205101e0bd80370d7e2f94378930b080e2fb2378c03717ca10645ed46bf82f600dc42787cb085a120c26e886d0d7e1bb601b842517b51bae65e8e311b891b062638037087205ec37586c10dda517498588fb080a23f2376c67f0c161bb4a6584c5006e23ec47e85810c5a1d8c35c90e124f623b2376d4cb0dd91b060bd87cb085a120c26e8037109221b43c381990d7f44dc85d85e90d81066601b88490f0e21b40bd87cb098e10b40a784830dda23f435f88ed1a5a17549198199068645c2376c037081623e2375c17b006e10e4375841f0dda4c2c2098bde8ddb107c01b842517a51bae0bd87cb085a120c26e886d0dd644dc85d90330bd24f94360c6c10a360ef4a4846eb90da05ec26287cb098e10b401b8425107e104c5ea86bf175a06447fb8b028d7f120c26e819d0cf119fe01b8bfb0cfe2fd435bc4731d8919fe01b8bfb006e19fca6589048cff00dc20f8be70cfe10945ee467f806e215442984dd115e2ee40ce87ee89a7134c0c3865e89a7134c32fc037134d134e32f8037129e00dc4c789a9130219fc4d28c6709a519fea65803710fe00dc20f89a1115e1996212899e8cbf00dc4a78037298649ec0ce89a9130226ac4d1860b0cbe26948e186ed08a21dac2d586548cbf00dc4d1887f09ba101c4d080f71101196e2f0913c8c530afc88d46199fc24c2a306c17503321cb22d6c337064208ac9e98fb505b63e5c2d68b62875f06741d745f3819a1334922400b801617ca112c6db044905ce0a881728be70efc8be45e38d820f9a2d8ce3115c516be19688088b0f00e42f14575818a46722abc2451f3913b66ab824d1a7d0da6290836889b300b48ad44d587a245ca25dc1170fed123e1a186ea891b09a4921448b897e3672169c02f05a510be2918cd687f71334a4943d390f616ba1e2c4c109150dde27f91f8846b4eac11a435fa3ba520c0848a8e869701a40bf433b898e11ec26e842d246a397c30f8377033e05dc0a5cc7102950bd62638e5f033e05dc17a43199fd21dba17ac4c708f610b426e8377246a0bd2168c61f02dd060e7cf887082e3131c21683bb24d248740cf8a53272606820acc3431ec503c6914923904f901ae1ae835f0305018e30c8664806f018c078803702b205c42f7806b09060b44198818b098e0c64162834b1b42401c1a890db028e16942d580d30dfe11640b68759138a41a419d865b1f662cfa19dd381088e26cc20b89bc863317dc4b442d1a24217bc5d589d3029e01ac0b684c7164e0b1488d8479181207d62fd90d482e303c401b8ae5028e018c0fa815900d60b44198817085a32b942638e5f027633a4026943b27ca120c91a87cb031610b426e82d105ea061c4e98b2717a20b14196833a85eb187c19b907f02950b462638c6f06e619c460489d317562c9c23c816d058a44720acc06301e200dc0ac912100d6175482e818b05ea0b441968b77133a1d14822870109d90b4682e831905a2267218cc62503162ccc71686bf20e6215a17ad12100d6175482e818b09060c643d18829029e17ec7d682f48633448403585d520ba17a426286250f96062c263842d09062ffc1e283d3078e40cc22383fb0dfe1c047ee904520e62d142ba81ab0c520c64050857f0b0610bc4be89c726ce104c166888c885f00c40a7814920c2209c4158b8f173e103406b43fb87f64d7c57b855716250f4e17a842f0e02411483992eb07a510be1fd935f029e2bda1fdd35f12d50f4e4df8745172d0bd6262862503522d1435d87010eca0bd431443c58c4a448403585d520ba13140c58483028e06a45a286bb0e021d9431482f5062f17ec7d642f5a6be46d20acc03701e2018c0358ae5028e0bd4035818b098a2b940a381a9208a1c040ac8ce9009a07d431287cb098e120c26e8e5f246a4f94a1d813b09da1b4c30f907f123220d41aa82b7058a4bc458d91b526ce028424542f5898a25520fac4c7085a120c26e866f1672435463791a305ea43d2035c06b1f1e17ec7c78ae5098e397c09e813b27ca051c24192350f9610b426e866f0ce22b544ad8a9d14fa2454162832b065e25ec17d8aad00e6082430f8ac122c2052e7e583170a3501ae7c784c700d600842fd8e5e80d719bc1e985fb0c1618943e584c7090613745728ce91cbe48d40a3804d287604ec369814b00d60c940fa81cb071e323465e894b14e201b445641f58c4a0c94305810103ea2a4c539894d06aa25ec3ca870100e62a0c8228aa3059a069485d80a124dd01ae26286250c3e41fc48c879506aa1c04381904520e622fc316858128c2254c3f587ed00d5052e572814719d2131431284c7085a137415b82c525e20f14539822b066e052c995827d14ee5184050848b03490f4e337895d153e053c4028807098a29fc26c87010e06411483988bf220a18b49fb879c83eb131419781f4878b0cbc21786b2863303ec0d092688607527c3f74159866210bc3b3414b898e10b424184dd10da42ec33c91970e124c2201bc0f1030e00dc03180f10296062c8908159060617dc4e54303831617dc9f889cc82b30cc44e68b91208a1c049af8b2082972b343f987f512ae) (q (ReplayFast.packedGroup 6 0x1d8c4d292d70d720c644c781a905ea051c2ea8963206607d44cf4471890600dc26b887e8667134c19980a2876b03341da859f1b020f4e2c1858517c90cce11d8037129e26041e989a502c2319c199907713520ca48e18471133e45342c184518b3e3812199c03713020ccc35d87650cb6061c4d443d3830e168c0e4803710fe26a430583d3083e26821e9c037135220040a390330cc90ed601b80a5015a23ea1c5cebb1b06090c7824333806e07240d280a510fd0c5e7fc859c83eb079c2ad8ebd0bf23ada051c0a3029700dc21c40a381460e2c0d88037076a052c0e68b81029e07d45fb833317e2058472483171b890cce051838b076a052c01b8b8103ea2fdc0a781b1039a133c23f91650bde48d43698c8d0b5a0c5e190934083eb05b40c58037098a182c716874526821ac47ee906920c2034c5858ff721ce240422882cd279219520a5c037029607d40c38b8283eb00dc0a5816d031613140fa8b7f02a21ffa0fac60b098a00dc0a5881d1042062c1de8b6d066e07d40a381a90d761d9489e862d0baa160419d8b7a83eb052c01b83bd16da0cdc11584c50c4a20840c58ae518661d642ea85e90da644f43ad87631fba1ae483081ab01a602840fa82cd277e4c341e99367041216dc2c7927483eb06c40e585a28297052c0fa818702da062c01b8bf31c36444a0fac14f02da062c01b84c50c161adc3a28ae70d622ecc7ee906920c2034c0fa8887059a4c342d2865508a2439a0fac0371fee2c220a5c14f031600dc22a84db02962edc19985ac8297115401b884f0f96131c216814f0906137419b81f5215a397c91a833b0c3e05dc09e8be50296130c5869161226a01cc5ed41f588aa00dc2638483161a07d4261831717c907d60a78037226a01cc0fa8bda8b5b05b40c5875f0cea121c7d044db8f96131c0a7848309ba05b40c58037098a182c716874515ce0cac35886bb1fba41a43b29061227a034c2ea90ad1cbe48d49f28177027a439c89a845108f219542d284db175a3ecc20044db885a187c0a5930d22c20b34227442b859a0cdc9df82090b590ed61c580a3006e2fe41da818717f50ed601b8b85031606c43a286b11fba418406987450d6a22fc01b86b717ea053c0bf8069076a168a1e2d05316fd0ed601b81cb059a04bc05080c517ce16041e2438b8cbe061c0518037130200dc21c84d3006e26a430584c50906062c26d84d710fe0e2c4d2842b238617842288471227a267c3ad90690dfa454c1da85ab2212268a1c5c03713520e2c1de898e871700dc24189a909ae21fc30584c50f32062c1c589a10b02101431689a30ec61ae40d4833704560b34077814715ca30cc2f483d2871700dc3cb879909ba03140b889a308160c0c4cf417190da131c216848309ba05c41dd84ad1f960f9433c838b06f24c0a26bc1b1006e040420f81cb14de2682269c03713550ef696b944a81e71784a539112814703cc01b80a3030e2e02051c037087203cc269814f030e2ae45fc80a302f623bc5f883bd17c623245da84d717d6178c5ec84852551178e25f814f23d21c9c35d90e089af183c0c884bf0856135c63243bd806e2c2c0bd84e3109a212c2cb84d1018a178c5da81910d562f6424283e90aea43f425184a9077a0efc1b891370e7e412416e851a8d5700dc5f884bf1695178e74285fb0ed1028e01b84d301e6061c0a784391202074c051816117e2371425f8321176a06447fb8b0a8147134c079818703a600dc4808bf9157205ec8418bb50322183c0518bd920a64594a13930b18e601345f18b5917d5028e01b81d321062ed40c884cf1202138c426814f00de44d42618be308fe028c300838f1616156c65f44558ce23e3a227c44f118a01cc47c444f80de01b45814401a8562ec207bc5ef02c103ce2698037087203cc55c80f7006e178c5f18b8117ee2fe43058b6717e2053c262817b26162fac200890111a22ed40c886b30d62135c22a844f21cd100601b8bf7098a040405381d3034a420c3588bb5064a064462484d681ef00dc2f18be3170203dc480803717b21aac5da90e301da1002355c03717ee053c262819116962c2a200c03717b210045f545e3806e2e045fb8bf90c162d9c5f8847f109a212c35590bb06da17a43608901018a50942f146c1806e04040e988af21062ed2355c03717022fdc07b8901006e03145fc860b16ce2fc4266847f085a138c426884b02f611ac35583bb071a0f941bc83430c1a5322355c03701f32f642058bea81ef00dc5ec8b81029e040403781d30dd6420c19240f3806e10e40798a9515762af40a784c50c162d9c55b80f715661604202862d156a1d8c3568f8f082e2ac41c2817f00d2180490440f7806e2a5407c88b10c162d9c55b84dd0d562ac4457949f01ee2a82355c0370c162d9c55b80f9116221b406284c7085a13143f287e7090613742058ab507762d1c1f2857f06f218b43b186b921c21d1455081890cf211a498140f9806e120c08081cb083e29bc55940f3890600dc07980f911be4b640e48a6f16fa10145bd40f9806e03e420f8b7a81f300dc355841301f11aae01b8407884a2de207cd1d116f903ce2418037080e1aac079890325b207245378bed080a2f92079c407006e1aac079841f17c903ce01b84070d5605ec42788510906132435f83bb0dda1c847dc843301e603e401294392291) (ReplayFast.packedGroup 6 0x43a488544db879e0f3426d465b869e3b5c37f446d851236da0dec4c31e65056601e931a81e703cc0ac81bd039239ca0dec1bd1e6644841a18f630cb60b2433241bd9ce611b40de80fd052e3d8c7bc8e410cbe19fc33a88a68cff0cbc2d58a2c8ceb107c52c465fa7d2290a236cdb702f60d0c23681c71ec6196c32f8665914e0cbc44b465f89364354041810b1a05196e51c841f1131167611d82ce87d3107c20b889a82b303cc0ac8e73147e0fa49948f3287d3295409382cd1b0a0fa420b8405079a0f3c5258a5d1ed23ddc7d88cc722d9056651880f30b3a28fc9168a6b065e056232ad2771806105c6064651882e244a2cec7170b3918b643f899f00e2258a30dc65121a5130e089810d022a130a079c0f3030e317a2f1c2911dcd16b681684ae87d3167c1f48f768b3b244c2098c0c8a23167c25f8f7681e739cc0799121039911c690191cd215503ce23880f30a25136e7bb935b1ed103ce07984db278a27ac19789da89b703cc26d89eb13c227a44ed92030c161d6c3b290690e0e19642e1835089b7136c52c8a6d146a14444a244db81e616747bb859f059a3ccc16289f709b6435424b9109080a170c52f8a2d254e24f22cec4bf059a16162e48f3281e7277451c8a41144e03cc5214513839639ca288d203239a4af2281c4c12829136e2e18f7920c613162e58f70898736dc8218d84897f12fc4bb858514ad12fe2c1919e88e329a452a8a3113ce03cc53543e987d2302c60a445194d2160452a44079fea4a621f4c5830b022d520fac24d1b81069628185110b3506660b28dca81e7480c96b875a814b13149b440a3806e029405180f302c23e3c5c040f3814602940aa818101e638240a89053006e2dfa055c1271ce5028e0518181014a07d407940a5814a055401b8671170102960aa8181014608ec05280ab02c231cc21684cf033245942f7847f1fd2013491a943b190e069411d8fab0c9e15ec74d43bd82ba50ec993431982ca39b20ccc161099e10b4639823b22ca17bc23f8fe9009a48d4a1d8c8703320c640d2c6310a76069218cc23b1f56193c2bd92528333049c64640ab814603cc0c081550ce2053c01b80ab1bd60aec58540ab806e028c079818102aa053c052867120a608ec5f880ab248606646ea40ab8202053c05581271b8902ae11d942d097e492405580ad1fd211248b382851c02380c6578ddd072e386402a821525010296079814f02aa0604051867101490c5e7278d3304923882183ce6d060e38820d2c6af062d055618c8155030203cc01b8b81006e069470481511f1e2dfa18cc0a301e606040aa81f5829e38240d28037029e382411d8b0b03ce4f0475f41a59f1e05820aac0f3014606040aa86728333079c58540a5847600dc48081d3014a37142618d3282ab066401b8b851706131430581a502aa05845bf815108a223fc86e81f482ab069401b8199170a2e0c30584c50476160c47f87630d7205540fa8b7b0b3e114456b80ad1b0107d601b862322822a520aac0371706182c47f87630d7213140a3875906c207d40aa8b7a83eb131401b881d1042188c8198a9516f2062c1de81ab16da02840b8840b16f9069601b8199170a2e0c30588df034a2dfc0a88800834b066401b88df170a2e0c30581f51002051c8198406833306640b0814f09ba00dc241845109920c6453783e908e2028409381a51bd61aec3b2851305762c32238c451187a08ec2388fe90bc614f41f344719a4208ec6ea84bf03ce09241218deb1bc604a42b98caf0b362b8429d8e03075a0e6458143e9806e167218cc19902c2053c18c81cb1b890c6601b814f0332058433f817b090630f426d80a5034a1aec3b285130d7e10943908bda833308ec18c814f006e06641e9859f08a22b5c6c08eb9015a079c5824199833211c42d685fb07d1178e1f383e509561fa21f4d3e518e611ec537886d0f9608ec18c84c7085a13746748e5f246a04f43f483e9024e08a474d82f50af50fa611d8d4524a60fa47f28287162911c60fa81cb229a053c01b844f0dd5066633f94cb029e16b4639823b006e07d423891510332240c16080a5059e35a20ccc0370c16178c0cc88af11d9178e0a788008b5b17ec572459d97ea1adc5fd445184760f4c22845138c1623fa26dc03712061adc44344bf9baa38141278d208917137460987ee88e31f2c0ce823b063211ec263842d09ba07d443687e908e231cc9f291511a8a494c144833d224a186c80f44719baa3814223824b049e09146f58d211fa2378a0c0c0f3014608ec01b847109b62e0419184cb0ce23e3c5bf8473097e05442898a9521aa062c0b68b7903521ad445f905903020e542454513806e438ca6180fd11be104c5be44dba9a6028a26bd3a10fd1134e1088e96898731cc8a8447181e6053c051823b006e0c8c23890ef1572062c2618bf108e6445488944c3814611c411d8323065200dc87781cd0c2e11fc82985ef099e38f49199235027604f419b8b0b063e0bec0f382bb050a3872238c23b030e0ca204ed27b013903ce079865e86670eec9d290de81e7134c0518333030e03ca1dac59d0ae24622079c23b006e0ca4079859f07a60ed401b898102c2319c70243b584760ca42cf803707a60c649eb8eb883eb08ec01b83b481e7120c11d8329031600dc23885131f5a26043cb89a9098a182c47f80f30eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf341ca8a44885f08ec12e80af01123c221f6d0631ef10fa60f591eb07950e865058403141907ae7998d031922324c75f821708da0404294839107d2361474786ab08a23da4365842f250607ac7b8852d07420e6c7bd857726b251921f4cd0308da14a41c88ebf1e660fb47b883ad00920fa411d8b3124250fa610b802d07d213621f6cf33079614c4375823b07da484a375c3911d7e085c01683e9250a14b42fe8f7a87d31b2c34683e88a53340c7998ebf019614a4358c41b148914a610b80cb082a27da236cf330196130c20d889c87971d7429483b51eee0f2c6c283cf0a5211b4020889d020e36dc3668e7288db14a43ae83b507963ddc6c283cf1d7e093c50582810eba2274083846c8a53340c376852907220f2c6c28f770d621d7437585270bb2021c6db875f824239ca376cf77079636141e780cb0d8310845224537847607ea294c75d079636147bb83910a5214dc7b443cb9eee032c3ae86c1024a340c37682670afa3dc41cc8fe91ed20eb41e58a448ddb3afc37682451e120a2c2dd8f788d831d747bb80cb0d820334133823b0dd91d7679985c91eed0fa682383e88eb300f46488c9304420e7c1d382d708d5088621382208e9b0a6c773472d841a0a1477346ed9d7e340c649872d1ed201243769237041a08141d0839b1dce246c17b83f28ddb340c01687a10d961a3421386ed0a6a1cde2e28f708ddb340c8b4839100ee014c02a86ec8e5b3afc681839507961f8c1068ee70e4f16ec1488f788e3b02bc20e80b688a300a434b868d08a202ba35cc0290d721a2482347119b0a340c29d83910e32044438847199d7e090c6e18f088e2336141188ebf005202bc34a86910d163fbc3888db7051e44e477347119b863c2475f8d8528a2080410685e31ef114a675f824f0a52340c0148c91192604441e780b90d2a1b246659237041a3b9c17b8fce8e1349f478446fd8a7a09a495c46f7810e1b5e08382de8d7f00d4a1083668c5701543158db68d770e44681810f09aa3ddc01a83cd01721a54348870f1fde0d9c27c927d24ce3c2226ac035049a0f4426a8fed01711aae6c28f33021e00d475f8e8f042e07bc95a86cb000a4a8233fc26906c211241d645d982220f3494445379d7e340c01a83d109aa093c3f18715041a1a6477386b9051e36da288cf0901124a6227acebf0a5e00d40f7842f03e6082c33f8f7089b7152c89f4451800a39da110c41b04410b7e1c982de87830a5c6db42df879a148494442318112021c29b42218842241a0d7c53b22d103ce1cc83951ee208147b440cb87823ccc0d787d114aa1f4c06580f3046217242e584050b8608847bb8f7114ba3de403c807b0a62152c0719275004a45b47e58f9705be4332110cd0304620e441e08f330442032c07982fd0b92172c2e18f771ee23de4298916d0476098c13a8f091d7e085c01686fd07d336dc08c8e72878308840658125023606bc52a8c911926105c2028a4b14ba444424b84a909560f041f4826f205208a41d643e9835e3ddc3268450844306bc52a8d85044227f41f48f33079a3da49368f7104321b4c75f43e98442032c1dac1291ce508860d78a551b0a0f3c7bb83cd1ed214ec11880cb01e6101452e822122da0ed21b1c3cf079a3ddca738f68846306bc525841714a90886681802902020882113c2c513ed088e0918e72837b1664a4a85d8835f06bc79985cb0b8617247b88f791eee14c42b681870b3106be06581af025213d20d7c0cb035e435426582cd0a2106be06580f3035e144431284cb0c2e192c4bb864d0a72370c784848d1d7e090c6c2812709e506be68180cb01e60bf411d81bd1b0a049c08d80c104aa09bc0d78db706fa3c247bb8f69011a0b4c36b8226837b340c26d8a45127601cc4fb40cb84463ccc06584c31145032e1118f33019608c40668d85037a224c6ad8e8f049a0104a188f7685530f3c1e68f7703e23da2118c1bd113a03cc11886bb055108c61f4889c8197088c7998d03019603346c2810f1126356c747824d1d023dda065c2231e6603cc37b8d8506c64354261889d0d7e08c413180cb1eee012435546fda08e4afc8f342a98902441c20284972462227c1c282a8837b088c0de436384463ccc7c7918309863da444e889b06c6221a37bcd0304463ccc079810f0052088611d82fd04563c2404482211fea02ba29bc5371b6d088e1118a55083e228a376cdb7051e3b9a111c0f30446144406686250996185c3258d8512ee193429c8dc31e12090c35ac48d1d7d088e079822304ae1ad435fc33724611ad686a822304de361404186b51a0501be448892f00de27d2332c20f1ee1088e11d80f305fa3ddc35d8f090cca0e4435f8d030dda099c75f86f724620a5414682231ef23b9c36d8055041a4dea37bd0d50cc91bc617b846a8ddb3c247bb823b05fa36141408089044e1b6c38784d50dd71b4c7b446bf872203cc17e86bf0d8300f4a3f80ca8d7f3c247bb823b1b0a0a0404482270db61c3c26a8f691f1e45ba332c6bb1e123ddc11d80f305fa088c36d86df0d921a5c33246bb845603ca26dcf8f09b51ac61e786b08d73021c08180ae8d6b0fa4358c11111391aae1e58f688ccb08ec0418d030cca3afc29487a1005a48dc10681f30cff3b9c2fe82ef23d9199611d82671fe636147b4808900520f4405b465f88e6390a0c2c1852076) (ReplayFast.packedGroup 6 0x418a0a6c26f1a55023675f80b701e6001c06583c7029a3b9c0b18f09011a361412183a10d2a19ec843408d80aa00b41e383df1ed214bc1ca83670e2a1a3c03b810b0781001e7bb87371eee02dc07980cb0a96053477380071b0a088c89f808d01e602dc1458f09048e022406583c700520d72111c0cb01e602dc0a68ee7000e36147bb83c71d7e093c0b1948f1e11058e079828b016d023668183a507cd001e2a58f77078e15f475f828b1e1215a41228223041a340c14b8db700ae023439c86db02c600ec00342238afa3afc1458f09048a152c14b8db729321b1c3d081ef1a06058e7b483a50dc1053605b829101e502de7bc814d01e6088c05b8269089102de7bc80b7029b16fc7b840b7816e3afc1f682231ef203cc06583c7029a3b9c0b18f09048636141ef8f6903aa07ce6958d0283ab14bc01d820d00aa0e54368928c82c7032c07982231d7e0fb405b814d1dce3de41e3857305122b846db805702c636141188033020e02c4348869b07e2036a0b1c0cb09a203cc11182891b6e3de46488c9307b2408c9f98e95205e0c3c1f88f6314c2278c1988a3a829b14c47bc83c7051e42e46db8391050a3c24121808d1b0a0f7c7b483f1007614bc1b3870b0d3604dc8dc8d02826f014c08580da816f3afc09b8f71016e3c2411181631a063de42b583ed01e6032c1e3814c82c7032c1e384d90d961a5c38983a11c323da41ef8d84826f3afc1f68f7901e6032c1e380b71e1215ac04281371dce0834681814d9a56361411883ca826f088c29880f31ef2032c1e3828f217236dc1c882010db61b7c3878697074236141ef8f69007614bc1b340b781e63afc7bc80cb078e0a246db8407050a3b9c02b947d1b0a08c401980b70d221a6c1f8810701b5001e38786c903aa0d5c297836b000e07cc21a8137029a058c70444079d7e0fb40798d030e5a02121f6c2231ef203cc06583c7047609bc12b8d851e1208c42b583cba91a0e86019900a86e70944224435d96d602da111cf790b763dda079cf33098a03cc79984c51d7e1d74152856d0196324464985310a96088c11d8e8f2426333c15083d907c2408c0f0830f0c2e414432583f906ba4122111cf3301961d7415282231dce082c1e383731e120e846c28033022602e434a86910d923fbc66584f9250d0e8679982231dce082c1e383df1ed21f8c1c890628447152c298856d03be088a1b9c2a50eba3ccc06583c706e63614019811301721a54364867b054236dc14e8ee704161e321b9c1e10a9614c42b68c9119260f641f09023061e0a848288fb920c50d8e2e08f70854b3ccc2e18f7883d7022420380b681e7516479980cb078e340c079875d03d604548f58d850dd20a947b8821d07320aa46db829b0d0e3b9a154c029010e514434480b0854b03cc0f581fb847611220f5c75d01e6340c79980cb078e04548f58d85005202e434a86910cf61a2c7f781eb03f63dc410e83991cee1ae431541fb819603cc3ae8f331a0647ac6c28029078e045405c86950cf61a447f781eb03f63c2493e84fb054a3b9c02a821104050a962a5856d0a7a0774111c2a720c63ee40ffc2a520a107ee3ae80cb01e63ccc68191eb1b0a00a41e3811501721a5433d86911fde07ac34d825d05421d3c6db812f053a189402980871dce25dc10888d70d72102406d41eb9b0a340c7998f7927623b9c2888f791e66340c08a825d053636dc09793f307e22352079cd031e66032c1e38ebf005a085c07981eb1b0a3a3c08780b90d2a1a44364867b1fde4a1427b84f90b863de438482a1053a36dc9478ee683d73ccc75f8217005a0f1c1ef8f69022a14bc1ca87e306ce484c38a868f208e01dc6db80550e9903ce7998f771d7e092c681802d042e17442de8f790d8e3fbc7fe81eb1b6e014c33e80f31e1107ae75f8f330496340c10b802d0ba21b1c7fe82a7210e3b9a079c29d03fe3b9a065c3cb01e607ac37e81eb079603cc0fd8d8504623afc11183ed085e3dc406582431e120a246db81070dae3da429d916d1ef23f4c1f883b5113d032e1f6822307223afc0f583cb01e607ec6c2823101960e845058363070a10741548f6911260dcc08f916d07f910be11183911d7e07ac1e580f303f63614118853124da370c7b48f0904860d8a1f6c22307223afc1e580f303d607ec6c280330462032c11d871d0d2a1b241b18f6924da3dc42919283041e3b9c148852886c714bc1e686be84470f2c07981eb03f6361406583630d8107ee1378c4e83d703cc1e582230a7a01040fd822303d603cc1e5804104ba507a111cf3301e607ac6c28e8f04463da493684c484473afc01984c3079a02e434a86c909e907ae79984c501e6032c111875881e70f2c68181eb01e609a48f58d8508a219fc21740f383d6340c1e58ebf01e63614118846d1ee20fb41c887111ed214bc2ec446d9a0603cc6c2811103d60f2c1188ebf05be0fa47b4853b0e310fb629890b91b863b9c784831107d903ce0f583cb04de033408d80f308da3dc41d6853b22da14a62df8f7888db36dc1e580cb21523de47e983f108362942079cd03019603cc35843e9805a47f426c41eb9e6613140f583cb07d2490a217cfe91ed10fa668181eb07d236142288f33021e00a41e5853d03ba08ec12e842f0d763c243488f6901123fbc1ad916f25323de42a592750bd63e5a228cff31ed2)) (q (ReplayFast.packedGroup 6 0x22421bfc66f054a189401b837f166a0c9419494c309f628944f58a59128a00dc0b6905f14ce160401b8503080a2982294d35f1401140e16680370fba03bc0978277017603045008fe1058a4c2c6758073149d13ee01b84f709f3100449d44f786c61d94383803726be442c4ea446d806e101493d893c86ff0a943378625064a0dfc26c846d0e024d7c01b90d11121136601b889d24f613162098a5086ff061401b837f089624b2236c03720e60d8c22cc41f114d112e01b894510e60d8c19892f686ff00dc49d4185806e072c20084c10b0211640b6844b030a0dfc2d1905f14cd116601b89eb111e0d8c87490d0830b00dc45387770ee60612225c037144a0dfc44a4401806e29643e487c713c20b3c50d437f8c160b24198816d21b6427c2448ad8859f0cc416743638b02140a188c5810ed641cc28142cf830a12242fb42cb867e4662152c671006e07fc3378a6d044627a415280370596530c45242cb806e438c20980fd14bd0a9601b8a6d044627a45198037054a2294153d2d90c46297c2028a56854b183c19780370592427c83d8a890e0611642d588bf02f60d0c8698a5f1a2e2932111c331006e0d3c37f8fdd08ae3b5ca048a5f0b4a034c7d993f3149a105c52b41ff8ce2250a0fcc3371ce907560868113192d05360888d12821305b419883510e0622fca5e92ec819b0594660402d873227d2014c02d04360e6495b84d8800f0424014800705123c24681828f1dce05347bc80cd1b0a0c4475f82690ebe0b3a0a6c109052e001e0848d031b6e001c7b8852902160a441458ee71e1208540ea40079a0636dc0858007006e05347bc83f103f2240447e8fd3280107e66db814d1ef20fc401492051a0604240858053000e00dc16684f7108a2fac20d93ef17be07fc7738285051a0dfc7848bef03f244a437a8ab483ff001c01b8b070212340c014820d0d69053668181091b6e042c0038037005207fc13482cd029a2312101c41b11f507fe2a590630ada333c854940d078216da0eac3990a8e014c0148fdf0d0e1b546c291eb0d1a3afc01680768213340c79981151e6604240ea8ee7054e3de41b1810903aa3b9c1538f79000e00dc64880290a620a6c2a782a30ac64d2c24282f705de20f43908f550801075600380371a063ccc10888c51616042420780ef160d04267998d03000e00dc0148db700a6080c1118f71043a17047bc856d053a154c084853d23d607fc6c286e90b6e0fbc0ea422384063ccc6818007006e324c64880290a62153c2b184850446085c75f91eb26760bdc2fe812f1c123f3c2258c6711bd088e1018f33000e00dc0148b0b0b86103c7bc85f5160d080e79984c51a063ccc7738211000e00dc6db880f00a600a429882a50ada152c8318203053e181482841099d7e3ccc0848007006e3c2490986e5059613e4111420380523ccc00380371e1211b410191eb2425080e10184fb0dc918ae0b6847720b5075604386a120010336014811b23d609bc81280cd1d7e01241e381d51ed1080e3a882028c0b4814242856d1f720e141fc916d24ea0eac57d86050bde0e0c996446d800e00dc78486e908d914b67cb852c8c0b412457d45f583be0bdc83190190c0a1c822f2cdad0486369a1b4c5e5193d00be017836883ff154c0ef85b503fd17662ec87d08347474c0d145eb97fa19522f2cce1048633222c2cf0104863ada2bbc577022616122f1c04103f9176601b884a8ba305d4a3745778aee34522c2c1071b5d15de0868d688ad7316463c8249186915a60139131186914b66698f990199148e75b8d7f04863c02288d4e51a6513de29893fd1fa64aca27ac24f1b0900a67bb85851eee1c9c01442238dce1b2493540b7816e3a84673821b1e5502d605a822319cd03262ff86488027002400980c88987048c907446da9321b8a228c611242911260908e6c885f049c736402980521d721e7c81301010b5e30282d7150a020a1dac23b019103ce02f81628157015407940299eee02ac6c283b5005239cc2ed8101024236dc1e780870b763de41458f09048e30b21dacd03076a176a203c2931b6d0fb624c85e4879712648b141f389364602055c1f304aa02ac16741f38bb63c2400380371eee0f2c75f8267262e07cc21c864907a50f2e122939e83e70f1c773857d1fd23dc47b48e1703e50f068bb829521ed0e860e981c286ff0a44146866686d71094600435d86ba3d941cc8cf886bb0e4c1ca8cfa861f0c3c7b5423184621ca2187ceb7048a3c02118c231041e085466442319d6e33ec1068ee08447042c6d741ef8a1617d20b1c4e3296d02e680f81c6816b04540868ca8800702d400180b880c303fc030874a81e700a403b406180c203fa065c24b1ed502de05b8cc9043a3ada05bc219042e33ea046c39106fd00ee0f08fcb0af5001e07980b7000e00ec37e82691a0611247b8808d042a178a046c0f3016e001c01d826908923dc437e8d0301960f1c8f58d85046200a41488ee700aa04441cc80b10d1201da01dc0b701e6001c06583c71922324c75f808d029a340c1488ee7041e3dc4298949720c60e441d383a51ed211ac0b1803b0a5e0d9c78487150d3207bc6c28243074107be01e812505ad053675f820d0bc5023675f8007016e03cc06583c7011a340c0b18f09029a3614019824307421a543648ccb03de148c7b48f71074a) (ReplayFast.packedGroup 6 0x1b1e01b93c48d831214a1246bfa36e004a0acc11702b106be1ef81ae8d77184c866467989be19e206bd4551b99035606a80d68d73505c47146b589ba1fba310c01b202501ae035885a8a2f0d0c37a4001810e000216ec51705b908de31082368d6347d49978d448d5711bc23b893e8ceb0cc433a46a7832212e457981a9223207fa274c41b09d1122619884888d431f4c01b884c8d2b00dc51a468f957200dc4f3467586a2122637f87571fba41a4244848725a9192e5fd803714d918667de888489d32684274899e8bef1bbca3d45b1a2b224ea27dc1e1238a1d5227cd06b264913de25b904c89b3108420784d9133d13a6213887f081e136686089a288db11fc303444ba03a1ccc822841b03ff112c0b5406380c607fc00f444b83223e321dbc4c1076d0cee23e88e4854f50a480e42239e760f346ba40e7a242039a0ffc5b5269501c6206806f00e224e2073c1ff030e039c19d822314da532c7c7894513d6299c0b6905f1449088e07382231482182c49b8a1716ce112a111c2a708da136411184fb1285088e27b822289b313e452b446da9960cea22cc14720a64eb221dc14720a6319a1e7c32f0c1e054c465433b830e10ec19d848308b224dc0e583cf1259116649b846d064910ee19d845901ce10ec5208a170c86112e7c78a3c8447088c4f4443b8676107c452889106c643a49af440d80da01ba200c60b0c1e28ca19dc18701ce0a9c19d8f8f0acd0cee19d82a712750cee1538a5714b2190c50d43299ba253a4746430394be00dc5f642f5957600dc4f44063868a018a153c0e7054b132466d41ff89ca06020c2c32f129103ce0c5816d0d4d01fe2ad8cb080b711ec40a805b00fd017e95582b080b7016c02f8fd481cf19c433780f3054a07fc073818506520c94a618483166a00dc26e89eb0f4a2764496864313ca10b426388150b4604a408e822b066e4c3440982ab0aa606843558080830b00dc15389e881e719bc3388325054a00dc0ff80e700d20bd40c287d70fb627a44528a2321a21c0c45f817f02a6107c53280f314ad061607382a5064a0bd401b81850606229c51282c9081a19d2181c2a5006e0cec26c840506c649ec3b28c3b13f106160e5818485eb0c94152803703fe250c4968945067611b449d42a5854a17dc30c42a58c4a07fc07385f70f761efc49b89dd0cde290c1528a17064a190c51e80f3147216c42028a3b02f64c2a079c4c709062054216819d09ba1fbc75780f300fd0a964ee8623054907fe337830303fe1a540ff868f02da0c0c2258b35006e06c4073806909ba18941948483087613a4094811d0c9628943ee8b3b14ce10b440a82f508021604260934504560cac15882ab00ba082435081a10d5717d47e642f5966a0bd2325d30d0b4a181676b883a887705b401b81b100d229bc200843b144a2cec2d18a66887713042c0816d06624d120ffc44b060600dc07381ff128a1894198848306520c943028129023a4c342d2843b125d181601b89450c1629bc49d840506c624f43ad906910f2196424b864a88970c0c0d881cb0896181434ac671044700dc1118a6c8d1f19c41924605860606c40e580e7030b06148a68082889700dc0ff862509060f3e01b8943089629bc49d43038ce2039c26e83250d1e1a543dd87bf142e24dc33784831486190c51e842d098e205430283031472101451d88130bea0202181c4830f7e1eec18184c7102a10b426e83ce8c0b24dc3378a430c8628f40d881cb0c091a9e23986a702a238ea350c03714b2105c527468f89ca1a3c520469589ca1a3e33780a28d132adc01b89e48d0f00dc4ed467f91da00dc44b467d916219ee01b888e8ccf2ac401b89de8cab23e401b889a8c971694851461b94a60f9a30cc6711481135e31a8e6305d2387a23cccbb1caa086c70e437594ea4a7c57c4171885a135a073c66f0bee039c49b8a170f761efc52186190ce20ca41928a410c162d9c51e861b039227740b883031472101451d8ccd06ea17d2181c4dd060505c651b847902e228e41b184050ec628ec356910d059a03bc0a38825025d05c63dd87bf018a102c0b88a3a8c371eec3df84dd1132072c0ce8425146e1fbc51c84051476180497a461981ce17dc5218937142e19c4520860b16ce168c51e46059132131c241893702da29bc7eb8a39146e186c1b145f789ca19bc0c045f581c618621bfd2191f8d060e0c1916a854b277451c92d9080a28ea073c2a50c4a00dc337837f0bee2cd431180e7128a27ac0b68325144a417c53382f5806e19bc3ee85fb05e9122e2c182bf27a217d486d40e78c4a0c941948623018a00dc073892d059a24bc09782c501de36842d5893c81cf031459a82cd066e04bc06980ef01ce143c245833110de5022245c60b0c4600dc4ec89e316ce2794245840b13bd17de241837f0c0a17dc1528625064a0dfc01b866f144a229c164840d833a00dc3ef87dd0992120c26e817b128a0d543808fc32126299c216886d0fde19e4527840d14c117de2fb837f090618160e58a6e8bef0a941bf833b8c1618941928483006e2d5c0bd8339277a0cec439889516ce17dc443433b8c4a0c9401b833b1182104c49e433b8c4a0c9419c817b277a120c5ab8037118217ec868833b0e02104c7e18a1d2126296a2fbc5fb067517d624493428b8300dc15f82c91125140e01b82c50592))) (q (q (ReplayFast.packedGroup 6 0x18f4339422b84560212393c2810516351238bcab3006e2782350c3910ac503e69f780f88cbf5004a1789008cb736646c484371a4d190678c8de7086e3c322d6c6410b59174e7908d79047e3bf2287cc5718ba30ba282c7170a0a103c20989128a0b1c5c488842718190f46766824d1a9d0d467798d5c83c73b6479b8e171e79003e282800f0f2e11dc0f1884f103a1eec0008b870fc9078e007881d0a0a1e5c23b87bb0876000425c88230fc9008623b9270803b3e444af865e801f007428284b7001e00dc3d9878f08ee139c21387310e761dd47ee870706aa0d3c15b832b10f60f4406980eb00421e940c4936a804307840f182ca801f003c01b87d70042141425b82730ba6143a010c5050cb60d4400ec00f006e1f5a00bce2f1cca0b94746400f801e44b401b85050fba10e43d2400f806e07840f1800f0f66067483e400fa25a143c01b85050042003c00e801702ba414c84587cc8cb700dc3d245d383be078c1a3817b05f517068df80848a0b176439380e703ba008400781e302ba1412287c0370fb914363db87a68a0b51942fd8df8893307840ee932d23ea021213dc27b1d3602121e8c1e103be143c07782aa86b71c0c45f86ff20d23f74599910f22190b36242935483671264911415f802207848e2407fa4863fac023827e80472e0401b8a20803f0b34042401987a2159a008cb3500221e6401b879080230064008801f0f5e00643e585c0803f00dc0a7882080331de401b87888023007c1ad801100461434282801900fa06cc3d5806d0b821f2c666815f0f8a158c03f45c1884e1a820d9c019002201f401b881100da17043508833000206cc3f345c1803e0d6c6668425108109fe2e9827f010916be74f8eab05ce374a269c26316610a061409253010912c62f78c8c8873122488541f9a8ce38ba0b3cfb92322034c2d292cd2811052e0b384d2810b052c2588439010a275c1988a13065a28149908a0d2242103c5074085810a16bc0e481f9141d16bea5d808489631cdc50685af141e12c450286cf142610e42e089d70e96105c50580850b5e283c39b8a0d096228143678a13087217044eb93fd0b4a196a3a5c08514124bc439ccda10b4a4c4239bc5af141e12c450286cf142610e42e089d708ae1bfc97883528b83530c04244b18b5e283c04285c113ae072496c84b1081628322e0c439207e24c22d7c0850b5e103c50645af88361084505904b14110d4625b918e83f30214207841b0842283450590c11411021621c85af142607e44eb8331010a283c24485c106a116be0fc89d7010a283c39b88930b6a4c8421c9177140a234c9fa85ae83f30214a368736810b10e439b81f913ae02149168a12810b25dc449860b0e72281419789310586021239cc1f913ae49ec39b41f98e7222e42e081b112ee18941989091140a120c0e58a6f0b3e12fc0fc47399126107c2128a0b2296282239bca0d0826224a39ac1d303891bce2e586f28e5b2f8c01b8a548e5300dc5284727903a00dc3d64721901e00dc3d4423383c208ca38ec5bf0b763b0c774820d1a0d1c6605e83bf21911c5616683228e2729d401b89d48e23514c7a685cb1f091c2637a8f3d0b763cfa37ac5c50b7e3d12379c5c30b923e0a377d3fd14bd1bb60fa8d188dd735148158e9a8dd313349d044f59eee13d475f46e788ee11d449c4203818a133410146e5883628aa328c36d0d81169e07785a686d712e4967422186d60884328890a8dc728940008ba88dc3227400089128697051c1a546d78b8a3caa368c41f13ed1ace0a988aa8d030004051461989ca028a23cc4ab09360f9413a83e2842f11e410b8cb7043a389a269c6810c3251a426946a79a1e341421b8cb48d031864668820b19b9186667894691d5917de01f83bc842f11e410c8217197d13a69bb85ea89b3103c213889e88a748d47ff9232889711dc0b68681244906ce23b816d28364892052c18b0c164ffc05284f70eb6114c7ee81070365063e23b818e85d74c141758618860b15b42db420386da42ec36085e911b107fe4b8901c8323109c10141678c021caa0a8cc0f05050006272800103a6420c0a884e9029e00dc80e8b110e6a23b445f816715f10546272800103a6420c0a8803713022d0c2254151806e2e1401b800111be13940e99083006e2db40c88981203a1ccc82284b902a200dc5b6901d0e6641cc822847709722e0c81d8619083a17dc0ff418f8baa13da000c8d100020c1427280371686136480e8b110e662edc822818e860b234401b8981060a112e01b8b6d203a1ccc839904517062cf43599203089617de2ea814728162dea1e2c0eb067a0ac2182d01d0e66411401b8b6d032212e40a8c1510351063e0c7874482a300dc0a381510789000626c88d1000200dc368400189ca13f40c488d101d6136480e8733208a04040d884b900024294468803716da139427e84ab203a1ccc82286a71406103c5be92df27864952000d01d0e66411427280370ce600045888745176d0006192901d0e6641cc82287310de611dc01b8b8316da182c153841b09ee18648ef83051b6e00040a485f68da32e145888bb889d300dc27444d9806e136436541b58a6a06d2365c41b134113a621084e88d8b0a7414d86c4881b040420641a38122068a154c103055107ae11f81ea82f348140bc46c9a40a48ba1b5c10106d5) (ReplayFast.packedGroup 6 0x2db42a9c5530d06136c19245538d0606c43488553099e414c2f786830362154c23f80e7207a05d437c4691806e1a0c0d880e70d221b8c2a99053028e2854197860f119624ca348cb430d0700dc2478683142a0c94348912d14491a4601b91ad083610842598a1b1432509c50f4683806e1a0c5128439091d1a0e01b93210c47103c50e45bd9f22287a2a9c48f0aa616f2237c46f08ee261a2dec00101ce285450f8325142e2d0c84586e28b1323440e94553891e136e0ce80e709f9123e54a803713b107f650a803716d907ae5da80371461036629e859a81173d1c2e28f408013002443480d90002060404581eb01da0eec86181dd000e010426d86c91ee20a542e58f3283d7036401b800910d200040c081dd01d6001c020817b0686001c3aa807901f1022e004886901b200dc0008bf9011606047bc408b8b4a16ac0458bea81b3002443480d90b4a022c40081fd03ba145a06cc0d9001207ac247800910d203ac00f81dd0fee03ac28b83430d9215d2247d4d30b063de47bb83ef8a7a1faa1f5c2c514010f2e2109407127222149e882030d55036606c849b091d0366004886903d61fd453680eb079603642d285ab0ddd0f2e871832481b30f2c00f83eb01d6002443481eb0fea290408081b1078e1f2c06c82c513fd03761a186c881b335d47a68db30006021c348869b01ba03641f780570b6e154c76e43cb87d600240f594d30796162429b800910d207aca6987cc8b13150c1f343eb801207ac06294d307963de43d284ff0a02150c7d485b6879714f43f58f7883d70024434862309a21894004810109c60f1c3a680371006165c06287b30796099436983eb03d6162416280031df63d2479d86990d06149a0f5c0c509c60f1c1f584a3095616240f58efb1e2a171c2de8f1120ce3c5a0f5c0370202000c3488fef011207ac9518f7e8b1312ac2518d751b2a171c2de8d8f20ce365a0f5c4ab094604042718003006a1a4434c86830a4e3d240f58f871f9a154c0758eed293236ea293c5270b11200e26888028f9b010400343cb8b2e03143e686d307951d363a68681147d0ce619c831a8e9b1344004874d00021ecc3fd462389a2188c401c0090e99188e004859704b22d3c247461b949e16ac523457583fa29742058a4a83fb10842078a468013188c0fe804f001a00240ee857529c6186a400ca6b0b5629720fec1fd0c47188c33941fd83fa134421e8597018a0fac3ffc4ab091d1fee51f840f14751fe66b18f47048e35ca2e9ceef0ba6091c6b341bf8ed206fa384ca3d00022fc20fec54303f91bce37987088fef011c020812e8feb00dc0008bf687c714741f147f39af6349c1738d988f0711fc41a423b84761e0a3f7c23b240d1d3611d874c8fdb08ec77b47eb8476400a283c23b0a0d01fe11d807e8d6308ec65c408584761ac2008c0110109080e1018084888b08ec22246eb84761baa23cc47901091fa690680848ef71dec042415182a20212274c4e901091f9e11d93968fcb08ec5404171847605c23f1c23b1d39004e11d80128fbf08ec95c41a38476068a228c45101091f7611d90a8834b08ec0d247db8476454201dc23b007512fe11d84be8be708ec2f9442b885602123e9d367010903c607880848ee71dcc04247d184761fa238dc71b01091f3690a80848f972efc04247c984763e0235fc23b0d7d1f1e11d92108f8b08ec8f947bf847643aa3ddc23b1fb51ede11d91c6897708ec25d47b3a78602122bac5750109188611d8620861b08ec18640d1847603423d7c23b15c11eb611d932e8f5708ec81447a98476333a3d3c23b22d908a611d82288f4b08ec8d5457b847615ea3d1c23b23e11e868f180848f3b4c3404247998476496a3cbc23b24011e5611d933480d701ac042479184764aea3c7c23b25891e3611d918c8f1708ec7f2458f8b1e02122c6c58d010909d613a808484d309a4042426d84da0212132c265010909de13b808484e309c404243218642021212dc25b0109097e12f808484cf099c042426b84d60212137c26f0109098e1318084818f031c042426184c2021212ec25d0109096612c808484a30944042425784ae021212ac255010908be117808484a7094c042422d845a021205fc0bf0109167e11d859e8b4308ec2d040cf8476033a11cc23b04710a0e141808484fb09f404245958b2a02122c9c593010909e613c80848b3708ec2cd432384760c8a05dc0bb0109030606080848f1346c404245978b2e0212062c0c501091e1e46480848f0b4ebc0124027804e31e411e8c588f0704945404781a9be1c2a3becc3914411d367f4924324a21d32119ce6d1c42092c7274011802208ca101c01104051dee0088c8289f7004427d437f80220dfa2fac0110be914b6008852c8077004401d433380220cca0b1c01102c502e600880b88ef300448d7442b802210aa3bbc01129911dce00888028d6b004435a4679802219e228bc0110a2d1dc60088a528edf00448bd43af80220eba392c0110e491da6008901e846b004411a4767802250123b2c0111fc11d860089278834300440d0475f802244ea3aec01116c91d6e00890488eb3004456e475780223f2a3aac0110ea91d460088f988a37004428d402580220092283c50727291d3e09283e68e9b0f2c97240cb9d6e032c795461b8022186a3a5c15d02c201345a4473781ce)) (q (ReplayFast.packedGroup 6 0x75c36a868d00aa0e5c70b933300ed078e6758f371db23cf40f180a92441108e6f68ddb188a37ba20ccc7f190212ba1e8cd65048236520eac11503a90d4612083d106a2357c6228c9a882b240400088988807039c0e9431f831612e4490802280231d5c008831e81e3018c007816118e640d47f1813f088203c401243fb9e4616e478f4081872202021e2c3931e750d3e7518ea51a821bdc6d2430b821a041c64e414d822a0532136c26d11510ac62d782b11bd20b946fa42b185c635b2157c2f106160bb40e042ad89ae36f46e7427793aa00c44f9426d806223120b5c16b17e1089e17782ed055907460fc8022835704040e840a5814a0ac2072c50d1d6603947ae41499ad638ba072c2e91bf9018e073826d04ee1cb40a48277044e00c4072806301ce109420982af0356464455f42af806e039c3fe8a5c829309dc113803701ca052213bc277044e00dc07284d884ef039403180e704ee3ec407e93f3044109de136822700620394031844b2322109c45a426d844e00c4072806304da09dc20e82af1f6219f2157c27708061074113803701ca227a13bc227006e039420f814884db089c01b80e501ce09b413b8419149509de072822701ce09b401b88a284db107420a8654844f039c03180e504c2089c32f42618836107c4804227844e0b448c88190844f2f8c8c882d081cb018c07380e5044e108c1308a3f064a4d740aa426181ca089c211806304c209b40188276844f039403180e7078e089c01b8031080a105c15780eb14ba3f4c52542af81ce0abc9888abe84ef039c19283c50d1d089e07280e7044e105c5ec422781ca018c073840526222faa0f7ca3b0062278a072c0e5064a018c13b826d0f3a03ac9ae80e70e6e07bc0e6813483df047474585c31cb9039603183210b2e18f4503841b08420ccc1a780ef1fa62912031c5a500c607bc21c80e50642165c113834f806e00045d78be722521c5a113c6e514722964113818481cb10e40f780e504ee09b40738325084e10841a780ef026249ec0e6434f81ce1954239867d0062226447d834f0b2a0eec1fd4473a3a21b82225c427084222ca21cc1ef00c60394211815501ce0c943968a3f077600c43f8868e8847039c2cb872c83df0394031841b083e105c0738181029228fc525803125be1ffc34740e580c603940f744118e522f7a0f7c1ef0667106c2078729066507be073872d0302101452e40e580c615b42db80e70b2e19cc07280e701f106f607382d1006206ac213840f116d0396328848503dd018e2b6800f0b6a018c07281bd0ac10dae0738a7b00622c2a168c2d117d6104c48042d1884e103c47e41ab85a2104c0d5434f804641bc0b540f981f200dc2ba41bd8c7a0c942fd861e81cb18f40738595037a17ac28282cd00f601e423480e506490cee19982af855e101416843338836103c5ef40e584ee09b400780e7034223440e6884302620b642d340638b6a039c03185950a7214c407285ea80c7003c03141bd8b2a164c0de85ea85a3039c564803117d50abe0738ac500622f8a0d5c0e7117600c448040d581ce0732018c031207e03520d4d42713e903560d480d5225a06aa101c03710e506ae01882fd064906a60738031006e40fc4a0414981ce228a052c2f3055d00c60528031029200dc01181a9064206ac7c8801d0e761c1c9a3892e835706a401b8149087243e453341a9829200dc0d486fb127d06a60a4803700463e4400e873b0e0e4d7c4974149806e008c073894114c605b40a4905f031f0c845344149804605b40a984730c5100c605280e7006206c401b81cd128205240738037001e063c990886d14ba10143964149806e039c5358331069e0d6c19b81471cf2414c3394031806e052421c81a9280e1cec3838529029206a4a03873b0e0e0d5425b844b00d24bf4018832b0362462c0d582b70c4a534c07381cd028e003c0c793210e4a0cec27441ab83520524018832b2316501c39d870725fa051c25b844b006e003c0c7872506764d7c03741a983520524018832b087200dc536918b006e003c0c785b510da0c0c2018a5683530524018832b21ee0c840a4843902da11dc01b84590c51063e9ae872505a1052601b80e701aa4d740a48421127242ec2d84149801e1c9206ac03708722512052c325014a0cac87b86c6814b00dc0738a31126a00c623b816d23b1008e01880e7004500c62a986990aa6285c2a9818f170603545c2803111be02942ea841d04062dec5bf90bb0291063e2a9803111be285c101841d16fe2deca13814988462de206ac6830aa600c446f932108222df2018c6910002123c0c5855306d6063c23f842d0d0618743488001091e062c25c85531036207c00790f929a62604315901d0e6641148ed81ab028e00c40a4841b16f60354266844706662df20c7c6910002123c0c584b90aa6063c27b9053028e06a48228733203a260227bc55316fe1a44101c001091e062c2a98202831f154c3488001091e062c0c7836b96fe080e8e08980831f154c5c18b850c161a0c23f82030936067c4c0818f2465080e23f86830d22534c2a98b850002123c5c1822b0c160dac195818b001e106c5bd8203099a2de423a898109ee31dc2ea9235063d1a462a98a168d07154c34886830d362e148948a168d3744b41924691891e154c3484699891e1a460008a168d07) (ReplayFast.packedGroup 6 0xba41728dfa819b3b1c6eb82e71d6102b6056863d0c72008c7438e2905d20b946e58e610b2a403c85940ad8c7a180406680ad1cfd033634281db0202167472b8d37021e3302056c3230d0a076c31e8601015a0c2417780cc815b0c8c34281db29b6147431e8639004614343468691244238dc17b90c7015a015401c821d05361f1413640ad8c7a38dc14294db0c7a008c31c851d0d221a14286863f0d621894073819902b600dc056815702d50666a6d863d0331056e743815b1cc11a467be8e0b05ce3d5a346cd0d19660b9c67a40cd82ca42cc0668e7f1a6e38dc28e94d5219d1a0e31e86030bf618040738253050a0a1c144828b0646438c18481cd05f61a0c0bb874a8d07414c0118dc90cae10ec33dc031125a054c344430d86121e2c1864679926e00044d3429985323e6a2f4c535200905d60ba903c8aaf1a3c20d87168a8f4f7451f451fa66e0c24807844e87eb0fd439a443d830228fa1e8c0e713fa01dc84789fa847f353411f83d11b0a536428f423f849a08fc7bb8f15004653647c4843d009650d42a3451f804610f4a6d94350fe511061458668884705dc23542d188ae00dc168438f8ed21dba1a8cd1f1bc10906266844481e303c41738423195903c678e8ed319ca311478f40559e8e37c41738f2080731474a6c802301e20d4468f82411b26361c01c81db19460bbc6aa821100aa07ec6c54351a9b203c428e80231ac2358c68e82e71ab2076c0fd82ef06a103c6011823f049a03c2054c397015103c678980f129b63792078c51d1e160b9c77e81db19c607ec78782ef0a3e1e04768404582a6080a008c5fd0bf617fc073832529a6018c115949b0022007c135816103a611046298e2f1d1234f47418e4b071e155c10d8cc280230c94a69949b00c61f4c19294d30bfe0114007833702c231cc078943b0bd217c43b2907f002119be3b282fa8cbf2c2c01b89fc8caf00dc21d8c748ca3332467982e51a0118be16082bf0c5112fe1e98037097d18b6209842517a918a6311890111be080c3108899242e22c2310c62122421052311c6191131188648288990ca61a021bac37525221c4a0afcd0300df01c40af82030caa00dc039806e8c3f0bb417782b48bd7185c2bd45e59b46041c69e45bd8436083c66c40b9850e0a2405c45af83a60c1a2d3c51d07cd1656184832280ef01dc585455d89661aca186c5ad0619151e7ad82e71c2514366c98d24815714344828037114d02a62a3855d072e1d043a1870d0d1a386405480aa8347021401381a28af315e42b6827a8ac31f5c01b884e869b0d342a9c67b207e080a1a6c03701ce05ec8908891114e0cbc7b186010a063d7c1a6855b0dfe19548348d17108e227a101c20310fd1436286855301ce074c841867d006221fc18f88988aa719fc28680e70aa6226420a91291161154e192860f006e0cbc2a9888720a6051c46588728aa7422c286c0e70ca60604451435782f61cd20ecd08b110d00be1ab8039005e0764385445b8da6143422d4529a70e28f222dc45b08c60eaa286c46308b651641d444f7934a00dc49f44d98836109c44e43e38f320f8a0d1c1a3202111c62388ff90fa219143189010891316fc2e58f2e88e318ec1f0859e88bf17142df8f7288af115c26c841314b9115e26c88a280cf117c230806688a3179468a440d8c621f421e5c51101a20c1a1dbc167142d06e604987e4832f059c0518a1682cf017c01b81b91442059c84e8a2282cf00dc0b3805f0b6a28740dc8a21081a276401184830cde1b3c7d681fd1436065c64783b6837300dc02f84f702cd060e335845082cf40dc02fc03700be059c2108a1882cf017c01b8167084e22520b3c05f006e059c39885bd006e017c20681670e62106c50d89d9144a1224198800f284e0f2c5114167881a00dc51289d9036e115c76b80d30d7a287202fc037126611c401b8a25081a276402f8413143a1434511860b0662059c20f8a1a80bf00dc2388a250a1a288c305840d13b20cc40118895126605b4294848b143a060c2d58a150cb2513c3b68189003e0cdc11586c3046e06e4069805e8a5300dc512840d13b227bc162873888e311c401b8895084a2862238c0370a1a288c20689d9144a0cc429485a50b56287407793fd143624cc0b684710916285400f879c8a5300dc50c8933006e28942868a230c1610344ec83310cb21db4361876b20e62884007816d289e45aca04848b03122854069836314360314294840b143914a626484831f6e18bc23484630b2a19e2286c037030e2882274c2b7057e0314097440d806e1034274889524f61432206c40d05aa19bc27481d30a51103601b893303fa2894307832f09d22254164834302f6154c0e384a715120d4c2d586ff0e06287483488bf2942195c20694be8aa707f401b8a2509d2225416480fd14222872294c03709d222541a1817b038a03f4286c413143913a6a5d8037039228840078421083613a227bc5b50c4513a650d85171431135e531905314d1016e263805a8973516c13c448f823238aa239c7ed04b1113e74c827c84f347d413c444b88661882141cd45050510e65ea8037148d01c6080815f006e01c2185c27f0f6e09ea0afc44f0c59016602c815e83ab075468881131b3d07560869480829b053418581d5194d0536085814c83af33f4673824b199101de00089f280ab)))) (q (q (q (ReplayFast.packedGroup 6 0x8c07381cf029105ae24d885c82cb0fd4235415b8fde0a2c1414157841e3b6208ec2e51ea1043e2e486d681e3533c72740dd9cda393c1268d3281ab45bc8a68ff0819b12b425084a709360c4c06840ab85d237aa045c61d0af501561748eb8807301043cc403182ae3102004c0ab00721804066803101aa0154004808b042e02a2045d4db009603c2004c055006203340558009007e022c06e94db01e309640ae943b027e0b2a06ed4d304561f4ca1d900f0595022e00494d300c500c60048325019a0cfc0458009231600c41f7806280630334073833f231616d404586d303ee00e41f3833b0062155a045c039015200e404580d5019a02ac3008023042e17ec1a28159055a0bbc15582b30612493a045c08b0156018c00487d30649033600480e70ce502a61b5827701521c4a055c08b003e02aa056ce35198a16e42de8e288157039c004867300720c9499081bc815300c418f896281170024a69405580120c9201cc17b01ce002437c8324801300e40048055011619ac34080e7147e007c0ad408b8072022c19086250cd602b2045c00901160adc961408b806e00e4004826b0c7a18fc31c860101ce022c23b86ab0dce509c20d893a811700dc15b83550e061c1445f880b09ce12d40458567168e103c52d408b884202a4850808b127502a619990bb0ae9022e8508a4508fa41d41a590ac80ab00e4004826b056e18f431f863901ce022c01b803113ce24b423b92c306aa1a24382880b09ce12d438b90bb168e09b420481ee801319ac00480a900720c8431280ab006202b44ed892d13d6015424840ab8012022e0548023087603c2004c3430c7a0024045829d0c021bca045c08b0cd602a40bd8039064218fc31c860305f627cc50089f1246a0cbc1e8408b815605ec27180a90072002412f82590c7a18e4300802301ce1cac0e9811d1f36071c30191cf094e07cc40984fb008601ec04582c50a8d022e1a7808b05d237bc2e28df0815705ec004863d0c020714150879a815302a401b80390642008c33580a3019a037405540a98cd61a02004c66b0152039c21e80a900720c8401180e70156002433c893701bb263c894894e8013008c01c8321015202ac0048271001e039c066810f02ca074c08c80c1018a28e420280dd1475059601c800904e202a401183210156033408794bb0072002413880a900460c8405580cd021e039c0adc4270829043e01c8321144e18e401180e7039a277407886350a990336011868116220332055c9ab17722c4452140a980720c84312866b015202ac21380ad806e008c07381eb14d62504307832f079e232c0a384d6815300243358039064218f4007860101760304062876501521e4c056810f006200dc007815b06560cbc3af89da82b700dc83c815a815300dc00780e7039a046437980a90b4a02b483c810f02b71964a598487004224d2087c03708362962056c03701ce07ac5359329030902a619594030ea9002600480ad0cd602a401b803901ce29ac19081eb0c1e0cbc4658940815319ac05680090c7a00e413e80390642043c0b080370152056c53383eb258502a601b80a925860b144f8415b8922422c27b40ad801218f401c827d015a03c408780e70e1205ec49b8a3f004615744f980e700e628dc22d94a10ff5043e369916481e300e449b8321144e039c51f89dd0cd62b7c52140ad80720c8407380ad03d6263c00080cd863e2a82056c023015a2c443358180815b039c33c894f134e44a433589aa801318f401c827d004610ec01180e7006e00c4056877d02a624b43358427040600242d840ad806e051c0569053127d02b601c8321028e02a401b862501ce19ac829805508b2135c1978427004202ac0049462815300dc8298a2e80ab00e40a38321004619ac829843b0cae00c44f5868913b60f3c496403980aa043c31e8039015a113c19180e7039a3f9c0e94039a9b6180431c863d021e0154342851d05c600e43fc81db05de03346a88525048e3bcc7668ef519be085405440cd83c635ba02ac0ad00aa0c8c31f863901ce03540ad86f880ab033401186390c7a043c0b5816503b61474226860101ce03c402a82bf0576197c03b8b0913e641bc38940f1804606640788f411e7233bc2dc8f4b188a0a7476d40f1804607d417380f107f507d60118def0b7237cc078c29d01e1066612685c71aee348c1738d8c82cb1a14066c10f0c7a18e4011832306120ac42e480cc82b711840ba410f815a1674090832321c60354056c323048a18f40fa80ad29b61f82056c6390c6618f4056824503ea0594184810f0c7e008c0cc82b1049a056a0ccc19903ea091405686390046147422686ed061b319c01b867a85c7008c01c87f90ba60b9c1a84199a94606620fac68303e909b63338031146d0916056810f0c021a142e28e26833302b431c8023033209140b280930fb61edc15642458332043c05686330c7e05940b58309204e31043c585ac833316740cc41f582ca02b20ccc6390c7e18cc31e80ad021e0664a6d863d0fc106660cc87e1049a008c0b2816b03ea396c1738e4c8333056c0b2802302d634ec69882e71a3105ae184847282b7008c6a58c310a1e13b468d82e7061a350a0abcc5105ca311a087c0ad0496091401181e50c7a18e40878e450d060f22087c32306123912066c0cd021e3d641718e10821f) (ReplayFast.packedGroup 6 0x57c04180ac82bf00242cb828102be19c406281d2849b2be401b89f0848f17ec0afc0090b2e0a0406281f70012165c10085c10502031c062914b048e05ec0e3915d02bd091e0048512843f00247b142018012165c10f8247050219248a58f8f22fe0f1c004827b052a1894126825904ca00bc68487471fde080420342658c4a3b0476485270e8e3fbc10082931b5109660048f78849b002478442478012165c10f8281018a0d0c00483fe843f002400a8597050203141a18671039e087c122c16711be109c5c0421f8012486a105c71d198904fe0048c4a82731714017411d833a0ce200ac0090b2e0a0400a80c702b90056004813d0b2e04fc09d827b0502031400a81cb0686450c14782fa802b41dc00481830029042e1db816700022e02056c06f1979005600480150b2e0a04062827b0216073c5a08139052a0a340f680ad023a197a0f6c0090bfa18043244139801204f409f831d05fe07f42588160823b051c15b832b052a0a3405687131072258c33a896a8217074c2e88293243101560048054820f002492e8f2b04163ada02ac6651d7d00be01780550216448431180371122042c02a802f020e04368908628820f00240178055021604e47b98037058a3cb414a82971ec244844538331065e19f4871867e808f0024023810680ab002402a8f2d022636040868db5022a056467e410b8012091c7364107854209ea02ac00902723dcc085800900aa041c6c0410b852e36d202ac00900aa33f409c8f73052e042c6da405580123ddc004824d1dc6087c00482671d7200f409c8f7305163c0c0178c8919160a5c6da85fb1eea01540f6820f048901560048eb900aa0472126c00902720a447b94247805e074a122c2d71ed5087e017859c826f0fc409b4139801216941228f9280c70e541e6927f28a100be004825900c600241268db504ca00bc1408259050a3b8c1458f731d7236040438101041a3e2a017c009027233f4004802f04ca360412c824d1b6a007c28e8f6707ce0f341ca8b05006e0aa209cc009048e0962017c00904b200bc031c24719f900be0048259005e3dac03183731e05018e004802f1ed6087c132825900c6007a017c009049a36d412c82151dc60a14781801f00121474a6c94db1ece3dd47028437005e04e41778f5084cb0024217825884bf08b43b24055801201548078e0484b3002412c86011eed09660048f6b0b963cb2126c00904b2093408c827f1e5a0a842e18f7284b300242244253806e2912122c601048909360048e6c848f04a4736424580123dda11fc0090682405a119c00903ba0784288421d80123e9a10bc1ff11bd07e630e937108ad07de00485da83eb00240e6831683df002474741e780120d720f2c009039e0c5a0f1c00918c6009c3dd41db8012024c0488c63004e40420e8c0092425071600484cf0a3211742228c628383073c0c740c98012180c06441bd801239aa0dac0090631063e0048e3e83030024431417580120c1a0a4c0091ce5039e00484f481cb00241194063801207ec14040458012001a019c00929a1008e00480328023011444340098012004200cc1250b39005e09f91ce8013002416a801109c6005c23f8019064a414c2f784cf02ea060200cc4db0021005e03180e702c2005c0048dd103a60044340801909ee299c531849111a228ba00cc009003237dc00886810046039c0728a6b128227f41e786430572063c0f540e58012039c6e881d300221a042598359140209cc46889f080c7005c008868102c2002401180e70cf228f451f90890baa01dc00c8df70aba039410e8e0e802f008c63380110d020024073801702a64eb40bd80190df20d0c517832f0a523cd200bc0e70046319c0088681128224fc1ac892e8023002401180e7039a00440b0830d1ba100460a4800900222d4ca4d846c8023039c0e681b529a6018c192801101ce07340048023002e0b6c00c851e836b11fc00480230bde133c8b292350da6005a0a4d05329a6018c07381cd00123a2400c8e5d029217f42e38e828293002401181490da61a920ccc4e52242028a072ca3d02c2382449b80e51bb207ec369925928b2018c13289f31c1a1a9c6938e131bee01cc03684d481cb079407289f305de00646ef4185877613243698b3723d60f920b5cac31e5d02ce4fb840513f102be29c80a98ae6166a019c23f1e6500c6a5084a322210066004803102d6061481790830066534c30b94d30012008c05481e71c5e07dc36994db29c2123469e83291cfa459487d80191d1100ce17e81010012018c190826b04a609947178e891c9634f4019808929121b7c34b80b3015e160401b80a313520c7c17a41858646007c018416b8062039c090816a830300240b0842d08fe45942f78607009a06d20b5c1cd21c61c52018c1850646018c1928403001206040bd803105da0abc0b581c0806306140048403064a0c8c031826503a2003c004802302c231cc216847f22ca17bc267804d0c0e48d401886470a661d9488b875c830306141918265064a100c00480230302058423f85ef099e06620c2c4030012008c17e83b92106534c031826b04a609940c28e891c9634f40c0948902c21b6c21a870f0e5e39f4221843f033348d400b418188060024011818103f238bc05485fd05de3a0c1078e38830b0024011847f0bfe05840a441818012)) (q (ReplayFast.packedGroup 6 0x3ec390814f21ee2c3499092030499053e80e8733208a29d431580d315b6062c1ba8aed029e1d1420e81ad161a10ac462418581f627cc059807714ea197c31580d31f72108458140fb8166197c2078b06816703ec3298619016503ee059803722422c3a059c187224202cc27b89f31402061412692d90e2603ec8484185a2420afc89084f7016627cc5008311066227fc4fa841713ee24bc0b6848b018a06141ff431193aa530c27b42bf925e27cc50084f701664b64389833113fe05b4245822b25be0cdc25484ab055103ee4f98a0109ee02cc96c8713066227fc30582bf01de03ec4fb84e91fa61694188865889d327cc15f84f7016603ec4fb841713e903ee07784c92096031407d83bb1f8a13a2059c4f7140227cc4fc80b3099221e40e488670e2513de28484fb09ed1426448841313f113ee27d89f7099221e407e81ca89f7107c44844f789ee224421289f489ef22447dc86d089eb07041ca832289db00f4020828289b71fd45204359820e096410c835889af126c0ce80d08653104c51d40c986520e5406444d5947200043964253a7ba106c2108252815f07bc13c82830c6e02ba25cc5010a1112ce7e486ae82d747ac0da4009801205aa087c009021d056e004815a81e3002407840dd80120372258c00918bd0e2e004838a89130024244449980123d4a246c0090ca1121e00493a888e700242bc446f801216ba236c0090a450f2e00483ca862f002418b445f8012117a05ac00901690da6004836883af00240eb430f80120c3a185c0090615117600490ec804f0024013445980121f1a22bc0090e35114e004878888a3002439340cb8012032a03fc00900fd113e0048498810b0024042444d80121baa225c0090fd1112600485f6888b002470344438012114a0a8c00902a108de0048236887f00242bb443d8012161221bc0090ad502de00480b6877b00241de443580122d8a217c0092525105600484b8881300247aa427f801209fa17fc00905fd08d60048234880f00247c9440380125192141c00905050ffe00487a087f700249d543f5801220f21f5c00925810f460048c628793002461443c18012331a1dcc00924c10eae004926286ff00249184373801247b213cc00904f10dae0048fd886bb00246a9435980123a421a8c00918b50d3e0048c3686970024630434180123b8219dc0091d6d0ce60048d7c865300247b4432580123bfa191c0091e510c860048e68863f002476f431d8012193a18dc0090c910c66004864c862b00247974313801233fa186c0091ed90c260048d82860f002473742fd80123b9217dc00918b10bc60048eba85db002475a428180120a02171c0091c410b860048cc884f7002413d42dd8012371216dc0091e9d0b5e0048c6a85ab00246f542cb801231e215dc00918f50ae60048f268563002470442af8012399a156c009184d0aae0048c4c8553002418d427d80123c6a13bc00919ed09ce0048f2a84e300247b7426d80123cc2135c0091d7909960048e7084b3002476a42478012327a122c0091a6508ee0048daa846300247194201801233520f6c0091c9d078e0048cbc83b700246b441c18012339a0d3c0091b4d068e0048314832f0024767416380123bc20afc00919c1050e0048ca8828300246d7411d80123612085c0091ee104160048ee68193002468140ad80123dea055c583005d01860048f33020a361202fc0091e6501465ec8001146d00b60e6806080370024228401580120472006c3bb0b65002e0048230800f061c00480070156005430085230b7e002400a838b000e180c3008281001e18c431b80a104f2002c0068751052a0c5418d84a105e20142006c2db0d75002e00480150a460a042c8858b014209e402f80ad09a2003428586bb0b6e0a4414b83bb2222063454392350702002c021814306d208c4340802c801b002400784d10ea215440068c871bf211ac09d903c801b002400782e1003600340a08163252a11aa055c009002a02ac01786010b8a0c3a055c0090156017c00780150b2218dc31883df0216318c013847101921dc435f80f90c024bfa085c63707b218c42c880ab00be003c00a81250216137c90e925f0ee2118c06484708217003c07c83df0c6218dc05e80c30d8212141d5875107120b72003c0090156005492b9213024e482c00340ab834600240af805f015a0054268810b0c6e18c40d181970c5e002475080ab1e0d068e2ce8014832f00240f182788217002400a859d04f50286004856880bf017c0cb824480bf00240cb80ad002a028413c805f17021084207818f16f22df408c8fb88143059c0048197170200540858a950382049c5ad80a1076e068c31b83df101a11bc32b81a6838300240cb810b002a073428841a3802a068c0cbc0ad09ca065a0d1c00902160ffc00392128307351c11d415fa4260052064c009089604f46fc40ad96860f04056800904f2005413d861103b613840d1866d038102b6004800f078209e400a827b0c22076c06187651686164401384e1202243e4004827b0c22050c90986370e461d9a003c009000e049492b40838012495a030c0090a21005600481830012080400a85970502031c05f80c509a2091c3c48b63094a127c007815f06fe020c82980c903da01843b2846b01be372430f86571bf20eda041c0090b2e0a0413d940d018a) (ReplayFast.packedGroup 6 0x23c3db878d0616075c0248047022a0c8c18a82d305361c2c0a591ef04b1032624e83e2807700bc03f819d03f2043c2a580cb018602f406485350dba0f74157878f04f611cc0ad829f00761d8422140c9833a007411f80c88197067400e802f01963fcc2e484f4840b19e44a7419d80fe00bc0fb80452296120489584be8197007403f81d7033a0e6410280ca85f707dc022419d83ae00bc0ce84f48117022c2f58672857f0e54192423f83ee01fe03f8283047e0ae60fd81e6847f0ae403fc23f00fe09e2125c4cb0c76011211fc24b047e079c097829b0a3a0afa171c0b700ed08fe298824b025e0a6ca6b823e8563435402242ad8c020112125c1110021090626885eb063908fe0a580768477002c03b41538382054c139421d83a6037210bc3eb095d044610b81150222076a10bc1c10226091a0eac13103aa004210ac6690ce504ae095835f0021063e231842d07060ea20b5c16b031d07e62e485bb062907de0fc81f70246180436981e683f307dc0ec8077024607e2101d1eb03f3180405b41f780ee07640f681f723d618040a741f783b207b42e4802e83b3049c09281e300ee076401785bb060e0a2c0da801e83b347ac171821b0c0206f20cec24b072a0bb20b8c2fb055a08341a54167828608ec10681a682c3085412c4153872e0c8a083c10706b20d020a7c2e3043206f2086c27307260c8a06ac5d10f0902be2d180d480df0a0c98f827880a309a41f34015870a0072008c051021a01bc33f8553006e01bc33f8051002a221c101816702c2435c00880ae80df00dc19b806f114e054c33e81cb029d054e01b8051002a221c101816702c2054c32180af856219c4452406fa24201460378629006e228c45380510cfa140c33a40519956014204ed4a10039014633f820300de18a401b88a7114601440ec406f80de19f4101809d006e07e481f867e813b027444c8901040601bc354867c813b2264481806f0cfa062c4808217040501be037823f0cfd01be037866b03ed01be310803711461dd402d88a5090a080c0e9832b08ee106c09f88871f76227439f834706ae457c27c857f24320a8414b877b04fd005600a867f00a2080a00ac09d033a11ec26384e3006e1dd419e88c1113e087445385ab002a185c0b8844b02f6438c16c83af0ee60cb440a844700960ba40378312802b067423d84c709c6126422b80150be648d48718241051202ba0b8c47b098e00dc45281710155027604e8037113a067423d84c709c6229441a8020865b067426384e3006e0cb444e84550f060084452409d867a067426384e3085a185c257809d05510cb60ce80370eea1ad2195c0510cfe00dc89081f880a300dc81f867d065607dc0e985fb02f60cb4453805116520d1c3a9432d865600dc45188c709224464452432ba07e19f41a1834c8623120400e4261a1aa00720c8c26103222f8a174c2a1052e09e2170c93b006e2682161c27b024a0a020afc1c105c208f40af42bf8e5601da15cc51d05050abe24291f684ef10b422d8ff0849b099417182e905b9079e0f381ff875a00720d4ca2d006e2ec20c2d14d0039059621280fb877602ce8c4801c80e30b1403b4051868e05ec89084e103a607dc8af813f0c060592010c581005d007600e8051006e293c89080b300424c8420784388043014401b8021149a00745279121016628a449c94070e623f74855866700b748b407c4021803a014401b912d149d0076010805b003a41dc059401d80a203ec00e803700e228a207dc051006e24e200ec05b004241dc0288037076e008449c818500a202cc02d80370662007441c91191491016e028805b0042420c3338331066e0aba02dc051006e2934514893900a20cbc01b87c10f8600841578343076e0b3c333402180a200dc02d8a29004203ec0e7927b01f103ee0288021006e016c51488d103990086028803700b628a401080fb1136072433383310ce207fa07dc051006e016c5148021020203ec3338331035207fe19b821e835319c401040fb80a200dc02d81a914510086010866703fe014401b8a4d00b628a419b81cb127205b4245801f0572170c302402180a200dc02d8a29004203ec05941ff80a200dc02d8a29004202cc198866701f7072493d8655082610e2010c051006e29342728021066203ea010c02100a1016e02d8051006e24e4059807180a20cbc3078037076e0f3c46388cb14924464526405b80a200dc49c832f076e40fc1e786671492072402d83430caa01c413b41ad858601da0d4c0510caa0b2430b819d0ca6014401b914324f6005414482a10c360c52028c051224213940518a3680a3267c059847700a2199c51b81a916f210ec8c941a997b628dc02886670316267c05981ff16f10616841866681f743bc3334021896e00dc010893881672f6401b8a4a80ef02cc32f8077006e24bc23b80fb14020614126832f135a27fc84680b30cbe11dc03b80371f22139c4fd84b513ee06a405984210cbd061603b803701f62804059833721de1c4c0e6814f86620aba07dc077006e02cc32f80fb2642103c4fc40fb868a02cc07d81cd0e2601dc126832d055d03ee03b8037016603ec87789f081f70d24059860d0cbe01dc01b892f08ee2d0c4ff93050baa13f424d89ef21ae31a44fd407792c627cc059865f203a1ccc839807714ea2b6c1958185160a))) (q (q (ReplayFast.packedGroup 6 0x2c40198075015e02543ae808f024e046c279800d01f1023e057808f12ca01d42c88095095200cc07c80db0dfa032a047c0af00ea164404a808e81b7001c14590a2811f023c90540af815e004c01981250252036c83b80f881b7137c259818c815f12ac01980af000e0a2c85180cd830e03e2057d1eb095614748384033806602bc06d83870d82157c28e800705160eca057c033284e02bc1c880750862173430986bb0bce0c74009807b0252396437e8075063a001c066824d05ba0aac13285870d5e0c8206dc033015e02c403a875100b61ae2058c1dd03c2001a057c033281a061c16840a5870a3f4c16687a68067061c01980918022064420f803709b21cb201dc413083e00ec01b8bde806700cc03a808f1fad00ce03a8033011f04a40094033816a023c8888fd309560a2c14a81c30122049401686fd0065024688884ab0952128c1c284df025a08a482b408f81de02d203ac49709a2132c03a80b525be018a03ac07509a2132ca66859d043901d603a853d09a2132c24b87a7016a462403140758996134424d8497012201d431d808f015e046405240af810607bc14480a5816a4444031408fa99a073c04181ef05120a1c1d040758996134404780910996134424b80750506028609180128123024407280910996134431d81ef03a253343f190990169024626584d1092e024431d80a1016a018c8c491110f4e1f7408f83c10759028600894cd01060a242f240918996134424b8075011f53342374075816a018c8c4911102361142031c01d04a6105c396405b824a004a015c02b006e2e0c015803700c601d402d4087a2960072031c4db05ea2fdc01b806280eb4484015803717ee2e0c26d82f500c7485c4d4405b8c3200ae015805b0022018ca5d82f480c7018c18180750c9616ac3028a4080ff0a5c0f6407580c60c0c890840f14d1018e820805b002200ac029802b215e120c2778a57092e4b7c20b801c80b7109c534802b090629bc20f8a5680a719cc0a4402b9286018c02d82f5039600ac890864a8057290408087d90faa0cc403a94091666064c0ca80711b4204241a985ab00a60d6c06d802b0ced01d64378a4080b7018c02d81c9002249ec209830280c7016c2c481cc80b729045198063039a016c325832f068619cc10f405b80c607340e9805b14d2158428b841b14ad018e8908a411466192c200894300c640fc17a4063865e07240d6801080af08bc00d403b883e131200dc47304f209ec00d80a5248212ec2c7401b803611cc052822707ea09e413d80770296080c151840906e607f200dc5fd05c5004e009859d0036004c09381d90291006e01d80570122328403f80ff0242006c17681a700c6079c298811507160f341ca808700a6040c1f881370d3e1a74351870f0d161a4c38f836706ca01d405884290a5613c2031c07f0ae603fc02b81210122006c0d3808700760bb4650801303ce1ebc1ca83cd0496007414582b105e218dc09b826b0d3e14ac8d0401b80ee01fc00d8573024203fc02b803b01223284009820d03d20a14145800b02ce0c7c17e87ab010e0f1c057401b81fe01fc04880570036086c106843d01421e7c2428601011e011200dc0ff00ae0484048801b048600ec192852f1942018a090c09100260a2401d81e70c02020a08ec1010b3904563d380070fd503fe01d80fe80ff0244009802f050216ec03f40ff83ce180408e40af872a487c09b405780ae0da4048c03b0571015e009859d00260a240a182850402015c14583130a92091c04381011f4500ee009803b0b39022e049808a807700ec00980910092049c07f85a3015e045429a87cf07ae1dfa08ac02f080e0a2c2e2830e81ff004c04881d9008901fe145807e819701148a58f8f1fe1024628e803b005e11442dd807f8612093c178403b81fe01fc01d804d20a500ee29d81150c8a01fc21680ff049600ec065851d01223fe48cd847d056218dc856813d0e95045607f80cb00fe14ec1bc8537000d03fe065807f007614ec2cf859b06da0de407f853706d103fe00e851d09720e6423640cb8a7602a400982850a3a03fa03fc03b0a76004c03f8ff106f6032c054828501ff01dc00581870559032e00e800706d20e643f3856308d902860cb824306b902461a782d704860d4203fc03b0a76004c03f83db05620254050851d00ee024414283c902e21aba048c51d0122001c95740a18026167405084a1094e14ec03f83db0562025401d8013019604b407f800709ae061c0e640ff807614ec03f83db0562028405487eb071616fc300846c819702541448121000e3f5c3f58673052619a2050c53b00fe0dc429b4095894a127c256840c8123147405086ae80ff14ec3d3859f0c8a15c48c48187016900ee1ef81af0026167c3df87970f2a092c29681d90561004e03f803b002601241ef853b07061f2406784d3012202542cf87bf0eba071205ac3330e5a1014023cbeb006e2972009c01300fe0bec009803b00fe02d40f38531030e167c05483e1008e00740fb90d4816b01fc8f5803a811f3eb4895859e808f13d40af82bf072a08f4176401380fe004405a81e7007614c4009804505820aec16581ed08e206ec0e7401380fe079c00994cd007614c400880b5011e137402384f5059607b400e914b199a11c40dd80fe808f0b04008403b80760044017807f016a) (ReplayFast.packedGroup 6 0xa6c3ef812a8323097404d418f832205c40c0818f04b6026a0c7c171031e09fa0c8c17101e2063e14e86f282e305c40f6418183da0bbc0b8c231042606f2052c3370099026e17982ff03460132047c2ab027e1bc203ac0d102e101ce18884ee809b026c03b80a500e601d40f581fd0aba060423f808f0056133c82985ef22ca40d491a804d0da60204246408f811e01d40f5809b00e2429a052c07503d6029420781a8814b01d40f58427002a01d40f580ef07f20eec20d80a481170054045416d80f601e43aa409787760572047c075013607ac5138001012e05b48eb81fc8117057c07e930680eb01d4212818700ea022c164818f0136023c052819106aa060438180e51a71023e0c3802b00ea022c1649121011e4bbc1b1408b811605160c3802a8117448451384e5028901d689084e5030e00ac03a8145144d01d604d84832242023c0c3802b0326060426384ef02a6025c03a808b059e07f20c9c18703234484047809b032207f20c7d121011e026c0c7818103fa061c0c8c6430055063e04d818f00da01da0c7d12108aa00ac04784e500ea022c04d81fd0b4605140a98a27059e025a0c6c81308d6040406e4181945e00dc5d94171817203e20b5c01507f90046018801101d607320b3c0b5002a00720afc0fd2285057600a83f8820304042e7415b82020ed203ec10100f905560808544826b04040e94011826a0042098c131002104ce099801080f701ec008407980f20042062c0c50021007e00f8010824f049c008412982520042092c125002103be077801081d703ac008415383920042074c0e9002103b60768010817702ec00840c181820042091c123002103860708010823f047c0084151850e110206fc46701bd032624980c881e305ac07841458c4a0552029c00100a502a600680a8828700341f740d9801a036209ec00d0fd504ee08490c8826f00342cd412f801a1e1a096c10908b90486006859e823700342294119801a141a08bc00d0fcd045600681a4821f00343d44109801a165a081c391070103fe1c8837c803b0ec400e40f987520072072c36d0039038e1b8801c80f701ec00e40dd873a007206dc39b0039035e1b7801c81a3157c00e40cf873e0072066c3a70039032e1d2801c80f301e400e40c388fa007205ec389003902e61c3801c816b121400e40a5975e00dc515409b931e00dc49a40978d0e2a82048cbe7006e2962047c6951771022e41680370f6101d641780370f69014e03a84e500a6004c19b803701160cdc1fd847f085a073425882ab0ce6204c30e81a1089208d40bb8144811711fc40a8043007e126c26686a5046e17c42d083d3005d014e03a84e504560cdc22582d908fe0dfc91983fb066a07340294075866e018e30b916520a601341de4061803a51740084039821e00ba018c12f0021008e9368043001a008c01c80610e92121c1be84ff0a0214fc1d1803128fe08b4161403180c6003c03a8283022e1bcc3b2866b006216da03ac00d003d018e007800d02a2483c1408091086a132c27780b90395018601c800d00c2018c05d85ef099e10b4007804306360c7424f944707460e743788e9326b219ba031c02300720184006801f050501868a2903520a500e6a73839d008600342c9926503e217bc007847d215a00e42fa80b5001a163426e90d50c62035a01cc00f00720fcc8ff87648073137426f850480470034011825d04ea09a4021841480473fcc021854324ca45bc13b85ef08fa077418e93e1093e1d740ae813b226d003600680630072008c030867104390186009800d007213b4031844d004619c403a803900c20c74045806303a606d2030c013001a00e427687a28047003401c80750632185c01184590301008e01c800d004500e60318011001a023c05280bd0ae608e404b8061017a02942b9823901361e2c006808f002601d43188039086e085a05ec08f001a538c13c40a5802600e40c3808f001a030c05280bd077210dc1f5861704f2135c3578095072600740318485075211a40e990c6814b018c110850501fa0292061c08f001a018c0f240bd811e0034009879100c6061c0e98316811f004c03181b9011d02860c780a10039023e009808f0072001a058c79108c6116c7d283f9003a028415e862c8143129c2528c7d07261062047d4cd00c7023c0508062815f0eb40a9801c812b0ce417682490645018e04a80af00c6003413c83eb00ea10dc0f7863101a243bc0fa40af801a025433881ee812b538c031c00d012a018ca6c828280c7003404a827f00ea0c742f580af030e018a057c095001a169c14140958142023e04a808f0369018e03180e30169023e04a808f015e00348dd80e4815f023c00680c3012a02f405880af048102c604a800d00ea09eca6c851d03660c72057c7a301c902560478013015e02f405887ad0bd60254219819f0556404204ac0950ee21afc03c80cc816302bc04791eb000d02be0478013007a033c26991eb001a01d41e880271a8e18c40e8409581621f22047c00d01ba538c006831680b71bf4009403388ca0c02006c033003a00342128010801b0034019818700c50036006808f012a0a2c057805b08be10ba057c00d0e320254120851d0a821e941f34095811e0034003851d0e9e079a047c00d0e32023c003857d0b4d023e03a82410bd617e418c400d8b22)) (q (ReplayFast.packedGroup 6 0x6c09b856f0152042402d808326a219ca041c0750105006e04281fb0a6204dc054801a810b021400cc0c5003e0062046c0130103048c0664075824a004a035c53b0a3a02a40514065878a3d0a02cc813204200c2029c0b500e9012603d80e303fd010e1c680e907f100764098100801f014c007801f00b2109426482610c02003c021801d0092016400f8053084a061436986cd0475014e02c800f00920a2402186d300a6023407f853b0a7e168c140848f15c9014e007801f0076016400780490512010c00f86d301ea00541fb929700a50166007801f084a107c20984270e5a03ec02340498092003c00f84250826109c0b5804680930074007801f084a05ac02482b506860162024c00f003e10940b5804303c208b412b828704aa01247cd838f03e600ea024c00f003e10940b58058803b0824007828f003e10940b5842708260a1414680430092011c103842503be137400e80db00ca00943b284330db1019601d8059077e02fc7e0401d884a0c44103817b03be0074234875500b310940c0803a8093003c147801f084a05ac06b803a8087003c00f8043084a107c21380e30e59010e0c3800f003e010c21280e280871b4c007801f00860124212803b01b605ac1fb828907aa0a02021c00f003e010c212841f084e038c01d8015003a0c44396400f8da601dc0078059008606543954059801e1bcc040806b00b2137427086730e21016603b800f0da6041c1048193055e0204369805703be019428d843108d6065c02c406588d2118c2aa80648103003c03b86d3016d01ae084802280cb11ac0c680dd1dd6023407793f280b3064c3a4808d01861b4c0ef800f08d2019400e82f9013605dc13c805900d5003e00786d300ee040c06880810296064c08182af019649cc21680cf0c02063a040c6d301e20a6c09a805d0102032a09ac099026a0312068c10303261d24046842d01a2066430082f7031e17a20ccd26d00ee1b4c0a5410380ee1b4c081400f80ee1b4c0078103808606540a5400f8da6064c00784dd0332023408180f1085a08b4350876506ed066624181870da6015c0c9800f09ba036c068851b086211ac0cc931304be09ea0ccc0db09061b4c02b8193001e1374068851b086211ac0cbc25f01e10656024804304f20a6c04c41938a7614d437940098012172c2e1830c8323042c2e3805e831f32142e18c94811f0734047418b902601f20c4c13500ed060e150843e826b04d404741818bbe06120bec4270826011a0bdc05d00f9000600087fa82e70004194416f80020eda0a8c0011001053e0008528829b00041f4413f80021bda09dc00105bd000e0008002825f000451d412d8002296a08dc001147d04560008a6681fb000451c40f7800224da079c001148503960008a6a817300043de40a780021ee2051c38b0b7e11b204cc14d0061021600380ab005501b605a80f880330f9c3698282800f04240368085003201b40428109001a026408d81b30da6001c12a86010071026603685fb010b042407b831a80db0424006800f20a60264096831b0c2a0fb40d985ed0eb602fc06382af00da040c04240998212006400680c500020edc0c381090bf6046c0d986d3026a093200cc13b0bf60062042c0b916a101b6007876480cf04d40a4400183320002029c281030e0f52027d0770055012e0a984ef092e03b41fc8469064d00de27784250621006624b84a90639000600c8001006e269c1028f9103161ccc8229113130100660008037134a269c025802b08fe0064365404b806e00044d38205134a014c0269129013226aa01fc12f00990066029804d05d611d4072880d1cf64022000c03f0002073403b808f203a1ccc839804b001a047401584b100260a9c47f84210ce60064026860900f601e419f823302a20684154404b807e00040e68077011e109c00f403f80ee00fc025813500da078a025c0a70d1e00dc27e849b01e60d0c306807702f600ac01f80131096007c075804b0eee2e04051820702fa019c35b814b261e48d45f8404b806e03cc015803f0026007c053868f09fa126c0608085009e012c5c092d30d6e2fc2042c07704f2052c36280a2807f029c34784e3007e0d0c87784fd0c1a126c25384ad033604fc01e8041010a0f2c08e8128807f00fc07e81150246029c347803701d6212c1a1817b09fa1834019816d09360624255813f00864b4c1f28bf102e6135209fc17b006e0d0c271884b0eee028ca2291a2807f029c347803f10c9045607e801f019903f6053868f026a4b7401b80fd08262faa079c0a70d1e2d0c05386810d1d029e0a780690362073401b884b01e62fc405380cd001a00ac09f8149055619cc2c1847f005e048408a81170dfa1ba4266816f0eb2060c1e540a7806e053c03480f317e206c40e6813f0556060400f81550186204c03e803d102a091426680a717c506060d88171839a03320a7c1b1039a004c0f18077011e01b400f4127823a049a099c46108d203e2095c54b0d41025e04b8015234d03c613d83df04f102f605e88130039024e049815a819b01dc047c0cd03c6023c118821103d90336066808f0889033e4098080819b5164078409b807a1d9403e80ba811f023c177809a811f0a6c0ea829b0256081c01e80f101020334067808e8257329409940f183da053c0c08171031e47ac29e819101e2) (q (ReplayFast.packedGroup 6 0xb54173827c801317840b74003801e004c00280210012016c13180650a7605bc001836b03ce0cec00b82e505b500260108279001e0024010808103cd002629d803d0011008602d80530042010402180568043016c011804700a615cc2b685150a6218043bc80770aca001402d802b000e01945a986d30d4a017c162814f014e02e407985dd0bae05a4320865b0b521cf40448224800b01dc0038005004e0b14136800f0025001601584c1000a15fc0038021056e0b1c162802f224203cc30586270ec61014356812f01de00c403480f702fe051c0b78ae518cd00be01082c50053106c08d4021800e107c009826c800b010c0208007015a09b41358601000a09c200dc0ab003d006601080268027016c00f4007800e004c01440078bf6001c57485fd02de01dc20182ef0031001e2fd8007293600a402d801a8053001c011c00f003d001e00385fb0bfa14e401e8710800f17f42fd8191005d001610c80768007172c001813900b6095c2b9800500460c8a002c13900b6098c93382570b9616fc00780071ae23aa4676814d000a00a2003c05b04ae001a001c5cb0b8a15641b0839303fe00d4001803b0dea0a846d8813f00aa35ba01dc00f0ab20d841c981ff28fa00d42df85c5023e0a2c6dc813f1b21000e01a83930a4216fc2e28003007609541288d911a920a446aa820f00ed00ee01a85c50b9614841c980031ade096c75386f500ee0a740ab403580b6098c2e582570a420e4c0ed8003801e0f3401a83671fda000a011c0010a7600ea006c00d0023004401540018002008a032c00100dd018e000855680bb0004261405b8002048202cc0010e59015600087e280a70004a4a404780024c72021c001263101060009314807b000493a403b8002166201bc0010acd00ce00082e0805b00042084027800203f200ec0010121005600087168023000409080aa801f0004212800f0bbe022c01d400f8002107c2138425007603f439682c9006e125c059807f02b9002e2558042800f098c03540018016019c0058063000e0004007807902ca0072007c0070ce6004400a8027001e259433440118b6a0072005c007000200b40058673245a05f2005c02700221b4c007803d00ee0a4402d800b002200b48578027007a010407184eb0da6005400782e9052a00cc271818b000100f600a80270022003c36982e9087e0002008c02d000e0044339922d003b05f40004011804e00544b2805b09920f94255801d00220104099803d069219a417481c680831094000403d804e00540168007003a01dc15b84c907ca0eec85784eb0056259402a807309c6016c00081ff102601f440a803d02de4d7c3809073097a04b45088114807b05cc000401d803a0054000843f002a016c1748008803b448400a802d215e13ac03984e3000200f40888041003900f600a84c907ca0eec255807300b601b406f8008805b009c00a802d0022016c02e402d800200b43fe8425007900b600a800105d200b42128097007b021c0be402d802a00045f0807500bd005602d802d002a0f7c01c4015808e448403b802d007a011c264887909ba009c063805b00020b1c057806509d6020c1ec80a11026040402c8053002a0c12041c02d00b600e2032c047099200b402d806504c1011e016804680f31984339403d80b60024016c02704de016c203802d00ce0a5401e4067899201e4000403d804e00f4133805b00660a4403b800b005a137401380c700b6000403e8155062202f201ec28f004e09bc133805b052e01dc0ac820a805b00040be8001084a025a013c02d00b600e403380010582016c1ef80af007a024c03380010582016c1ef80af007a0f8408b808503a204341e88027075612240368015060a1974041406d80b601b2042c06700020b0402d83df015e00f41ec83e10232036406480b10ade020e6a3815a80cf016c01c800100ce050c0c1827880cf002402dc6010002016c03340798bbe00da03ac113000101ae150809880c700040d5814880b30c4407c404d80c6013202ac457009901463ce804c809343e4026404783120002016c11d0001006e07381270291006602a810480231b4c02840018002006403a800100260064000802d0a3a01dc0088129023e42bc00d80d702ea04f4035402d803201dc000800d00220f9c4b28119002604a408f86fd215e006c024807902660354016828b050e08540a4401b8ab61084236840b05164fcc02340198002004401c8009027a050c29d801907720ba404a85cb03b604fc0a04019811a000600880c5003e0064084800900361b4c12e805900ba19cc2da8001010601c413940838b960c8c0ed8163011204ea02ec05f0b96042a02cc011018a006400d86d303ce010412e8479013601cc4b2801f0012113c26e84c909064484934805901be108c012401b803e002413c829d020e01da008c0a300ee006c062801f010609e4116805b089e02142988011011e03ac3b480a9013e017414c8024815303ac14f812b02d9027e00d801f00b601dc04780eb013d028e03b805b010a006c00f80c50a620044047807b01d61a84095854f013f0d0c15940838036007c062805b0106010400840838036021400f80828137038404f4083818a097420a4073892a128c1f2405b8c020a9200dc0850a62006c08b86a100b6132403981290025016e042810f0a62) (ReplayFast.packedGroup 4 0x181870026000c006803f0016039403b80050c1e001c00580e5001200040a8400b800619ac89384b080132a240044007858a0022002c32f001100060078007082e03bc00c815d092e004403080010262004c005400181de057424b801100c200541e18019000201740224001800a00240158031000201dc1628016802b0044077815d0946006400a844f006201ec0bc809c802b03bc0ae83c300ba18040b34011800a00ac0c3800d802a018a005c0150d1e003406080bb002217442ec8025001606fa00ac015001e0066006801e802f088c0034015800e06c400b8417000a00540154017800a00ac0c390bc802b05c41888fbe8027106c0034009800e0024014401181da004425593cb0095004607686630095001e013800f000e004c008805901d6103c016815f09560572009c01108420162008c011000a013a008c007001e054a003c00700b200260028144800f00cc00a903f002a0014015800700920072003c0050056001c01b80a50099001e7c88731001a003c96b8975036e1694069801f00a100163128003800600440114003800600ac00c80050c0201c402f4005801e00ac001801b0071000e015800700b6001401080030a7a09a4004933b0da61a9403b814f00260bbc2f181c102c209ca009c14f02de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31111 : (runProg 6 (evenMask 217) (s31111,get4 s31111 0) p31111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h40 h56 h64 h78 h87 h91 h92 h104 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1448 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4247,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R (R Z5087 u78 78) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u40 Z2050 40),Z5791,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7258 u30 30),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4742 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1146,(R Z5209 u90 90),Z1146,Z1146⟩,⟨(R u107 Z2273 107),Z6476,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3326,(R Z7389 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z353,(R Z4863 u96 96),Z353,Z353⟩,⟨(R Z1489 u30 30),(R Z5372 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2507 113),(R Z6854 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R Z7600 u30 30),Z3615,Z3615⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4981 u76 76) u90 90) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,(R (R Z5612 u90 90) u96 96),Z1781,Z1781⟩,⟨(R u56 Z2748 56),(R Z7005 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨(R Z3998 u90 90),(R Z7831 u64 64),(R Z3998 u90 90),(R Z3998 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4432 u90 90) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1063 u23 23),(R (R Z5122 u78 78) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u56 (R u40 Z2066 40) 56),Z5862,(R u56 (R u40 Z2066 40) 56),(R u56 (R u40 Z2066 40) 56)⟩,⟨(R u109 Z3151 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z247,(R Z4762 u78 78),Z247,Z247⟩,⟨(R u87 Z1190 87),(R Z5258 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2321 109),Z6724,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3388,(R Z7425 u30 30),Z3388,Z3388⟩⟩,⟨⟨Z387,Z4889,Z387,Z387⟩,⟨Z1554,(R Z5407 u84 84),Z1554,Z1554⟩,⟨(R u49 Z2525 49),(R Z6908 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3708,Z7639,Z3708,Z3708⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5013 u76 76) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1877,(R Z5638 u90 90),Z1877,Z1877⟩,⟨Z2785,(R Z7064 u16 16),Z2785,Z2785⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4556 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1099,(R (R Z5155 u78 78) u96 96),Z1099,Z1099⟩,⟨Z2200,(R Z6236 u16 16),Z2200,Z2200⟩,⟨Z3202,(R Z7325 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z285,(R (R Z4786 u84 84) u90 90),Z285,Z285⟩,⟨(R u56 Z1217 56),Z5283,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2337 45),(R Z6775 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,(R Z7473 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4916 u76 76) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1614,(R Z5467 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2557 113),Z6934,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3794,Z7680,Z3794,Z3794⟩⟩,⟨⟨Z773,(R Z5036 u76 76),Z773,Z773⟩,⟨(R u109 Z1930 109),Z5727,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2847 56),(R Z7176 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4153 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4668,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1130,(R Z5177 u78 78),Z1130,Z1130⟩,⟨(R u107 Z2230 107),(R Z6366 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3246,(R Z7349 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z329 87),(R Z4830 u90 90),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1305 u90 90),(R Z5320 u84 84),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6809 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3525,(R Z7534 u30 30),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4941 u76 76) u84 84),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1731,Z5493,Z1731,Z1731⟩,⟨(R u124 Z2668 124),Z6967,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3876,(R Z7772 u30 30),Z3876,Z3876⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1989,(R Z5762 u96 96),Z1989,Z1989⟩,⟨Z2965,Z7215,Z2965,Z2965⟩,(R Z4204 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4252,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5093 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u40 Z2054 40),Z5816,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3105,(R (R Z7264 u30 30) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z200 1),(R Z4746 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1177 87),Z5214,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 Z2301 45),(R Z6586 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,(R (R Z7394 u16 16) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z359,Z4870,Z359,Z359⟩,⟨Z1497,(R (R Z5376 u84 84) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2511 113),Z6875,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R (R Z7604 u30 30) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z618,(R (R Z4986 u76 76) u90 90),Z618,Z618⟩,⟨(R u107 Z1819 107),(R Z5619 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2759,(R Z7021 u64 64),Z2759,Z2759⟩,⟨(R Z4012 u96 96),(R Z7851 u64 64),(R Z4012 u96 96),(R Z4012 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4466 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1068 u23 23),(R Z5139 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u40 Z2071 40),(R Z5996 u30 30),(R u40 Z2071 40),(R u40 Z2071 40)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7303 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z263,(R Z4768 u84 84),Z263,Z263⟩,⟨(R u87 Z1194 87),Z5262,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z2325 109),(R Z6739 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3433,Z7431,Z3433,Z3433⟩⟩,⟨⟨Z396,Z4897,Z396,Z396⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R Z5433 u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2529 49),(R Z6917 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3733,(R Z7653 u30 30),Z3733,Z3733⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5019 u76 76) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1884 u104 104),(R Z5646 u90 90),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u56 Z2792 56),(R Z7081 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩,(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4568 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5159 u78 78),Z1107,Z1107⟩,⟨Z2204,(R (R Z6257 u16 16) u30 30),Z2204,Z2204⟩,⟨Z3206,(R Z7330 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R Z294 u78 78),(R Z4793 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 Z1221 56),Z5293,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2357 109),(R Z6784 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,(R Z7485 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z460,(R Z4922 u76 76),Z460,Z460⟩,⟨(R u87 Z1618 87),Z5473,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2588 49),Z6942,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3817,(R Z7684 u64 64),Z3817,Z3817⟩⟩,⟨⟨Z812,(R Z5042 u76 76),Z812,Z812⟩,⟨(R u40 Z1947 40),Z5741,(R u40 Z1947 40),(R u40 Z1947 40)⟩,⟨(R u56 (R u40 Z2856 40) 56),(R Z7183 u16 16),(R u56 (R u40 Z2856 40) 56),(R u56 (R u40 Z2856 40) 56)⟩,(R Z4159 u78 78)⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨Z1134,(R Z5185 u78 78),Z1134,Z1134⟩,⟨(R u107 Z2239 107),(R Z6414 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3263 u123 123),(R (R Z7363 u16 16) u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z333,(R Z4836 u90 90),Z333,Z333⟩,⟨Z1327,(R Z5326 u84 84),Z1327,Z1327⟩,⟨Z2477,Z6824,Z2477,Z2477⟩,⟨Z3550,Z7557,Z3550,Z3550⟩⟩,⟨⟨Z512,(R (R Z4950 u76 76) u84 84),Z512,Z512⟩,⟨Z1755,Z5502,Z1755,Z1755⟩,⟨(R u49 Z2688 49),(R Z6973 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3881,(R (R Z7781 u30 30) u64 64),Z3881,Z3881⟩⟩,⟨⟨Z896,(R Z5071 u78 78),Z896,Z896⟩,⟨(R Z1993 u104 104),(R Z5768 u96 96),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u124 Z2975 124),Z7227,(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4276 u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,(R Z5100 u78 78),Z995,Z995⟩,⟨(R u40 Z2058 40),Z5826,(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨(R u109 Z3134 109),Z7288,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4752 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1181 87),Z5221,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z2312 45),(R (R Z6598 u30 30) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,(R Z7402 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u40 Z366 40),Z4876,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1507,(R Z5384 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2515 113),(R Z6885 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3637,(R Z7626 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u45 Z628 45),(R Z5003 u76 76),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1837,(R Z5626 u90 90),Z1837,Z1837⟩,⟨Z2777,Z7031,Z2777,Z2777⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5143 u78 78),Z1076,Z1076⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6044,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3186,(R Z7307 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z269,(R Z4774 u96 96),Z269,Z269⟩,⟨(R u87 Z1198 87),(R Z5268 u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2329,Z6759,Z2329,Z2329⟩,⟨Z3451,Z7440,Z3451,Z3451⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4906 u76 76) u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1582,(R Z5454 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2549 113),(R Z6921 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3758,(R Z7658 u30 30),Z3758,Z3758⟩⟩,⟨⟨Z724,(R Z5024 u76 76),Z724,Z724⟩,⟨(R Z1888 u104 104),(R Z5710 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u87 Z2831 87),Z7114,(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4145 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z4584 u96 96),Z87,Z87⟩,⟨Z1122,(R Z5165 u78 78),Z1122,Z1122⟩,⟨(R u43 Z2213 43),(R Z6288 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3210,(R Z7335 u16 16),Z3210,Z3210⟩⟩,⟨⟨(R Z299 u78 78),(R Z4803 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,Z5305,Z1254,Z1254⟩,⟨(R u109 Z2363 109),(R Z6792 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3500,Z7497,Z3500,Z3500⟩⟩,⟨⟨Z472,(R Z4928 u76 76),Z472,Z472⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5480,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),Z6947,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3848,(R Z7701 u30 30),Z3848,Z3848⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z5050 u76 76),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1962,Z5752,Z1962,Z1962⟩,⟨(R u113 Z2928 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z160,Z4732,Z160,Z160⟩,⟨Z1138,(R (R Z5195 u84 84) u90 90),Z1138,Z1138⟩,⟨(R u43 Z2244 43),Z6434,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3302 124),(R (R Z7368 u16 16) u30 30),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u87 Z340 87),Z4853,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u92 (R u91 Z1389 91) 92),(R (R Z5345 u84 84) u90 90),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨Z2484,(R Z6828 u64 64),Z2484,Z2484⟩,⟨Z3566,(R Z7569 u30 30),Z3566,Z3566⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4956 u76 76) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1770,(R Z5602 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2713 113),Z6979,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R Z3974 u76 76),(R (R Z7790 u30 30) u64 64),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z907,(R (R Z5077 u78 78) u84 84),Z907,Z907⟩,⟨(R u40 Z2006 40),(R Z5774 u96 96),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u124 Z2986 124),Z7234,(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4428 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,(R (R Z5118 u78 78) u90 90),Z1002,Z1002⟩,⟨(R u40 Z2062 40),Z5838,(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨(R u109 Z3143 109),(R Z7293 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4758 u78 78) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1185 87),(R Z5241 u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z2316 109),(R Z6715 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3380,Z7411,Z3380,Z3380⟩⟩,⟨⟨Z381,Z4883,Z381,Z381⟩,⟨Z1515,(R Z5395 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2519 113),(R Z6901 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3670,(R Z7632 u64 64),Z3670,Z3670⟩⟩,⟨⟨(R u109 Z657 109),(R Z5007 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u40 Z1856 40),(R Z5632 u90 90),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R Z2781 u120 120),(R Z7036 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4084 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4532,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R (R Z5149 u78 78) u96 96),Z1093,Z1093⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨Z3197,(R (R Z7319 u16 16) u64 64),Z3197,Z3197⟩⟩,⟨⟨Z273,Z4778,Z273,Z273⟩,⟨Z1212,(R Z5272 u96 96),Z1212,Z1212⟩,⟨(R u45 Z2333 45),(R Z6766 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R Z7457 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4912 u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1610 91),Z5462,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2553 113),(R Z6929 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3763,Z7671,Z3763,Z3763⟩⟩,⟨⟨(R Z749 u16 16),(R Z5030 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1913,(R Z5716 u96 96),Z1913,Z1913⟩,⟨(R u56 Z2841 56),Z7167,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4149 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1126,(R Z5171 u78 78),Z1126,Z1126⟩,⟨(R u43 Z2224 43),(R Z6314 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3235 u64 64),(R Z7340 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z321 u23 23),Z4811,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u91 Z1292 91),(R Z5316 u84 84),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6802,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3519,Z7508,Z3519,Z3519⟩⟩,⟨⟨Z483,(R Z4932 u76 76),Z483,Z483⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5487,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,Z6960,Z2628,Z2628⟩,⟨Z3868,Z7728,Z3868,Z3868⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5060 u78 78) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1979,(R Z5756 u96 96),Z1979,Z1979⟩,⟨Z2953,(R Z7201 u64 64),Z2953,Z2953⟩,(R Z4183 u78 78)⟩⟩,⟨⟨⟨Z174,(R Z4736 u76 76),Z174,Z174⟩,⟨Z1142,(R Z5202 u84 84),Z1142,Z1142⟩,⟨(R u43 Z2251 43),(R Z6458 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3321,(R (R Z7376 u16 16) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z344,(R Z4859 u96 96),Z344,Z344⟩,⟨(R u91 Z1403 91),(R (R Z5363 u84 84) u96 96),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u49 Z2491 49),(R Z6849 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3608,Z7576,Z3608,Z3608⟩⟩,⟨⟨(R u107 Z556 107),(R Z4961 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1775,(R (R Z5608 u90 90) u96 96),Z1775,Z1775⟩,⟨(R u113 Z2720 113),Z6988,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z3980 u78 78),(R (R Z7795 u30 30) u64 64),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5081 u78 78) u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R Z2044 u104 104),(R Z5782 u96 96),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u124 Z3089 124),(R Z7239 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z960 u27 27),(R (R Z5089 u78 78) u90 90),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u40 Z2051 40),Z5797,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7260 u30 30),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4743 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1147,Z5211,Z1147,Z1147⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6490 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3328,(R (R Z7391 u16 16) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z354,(R Z4866 u96 96),Z354,Z354⟩,⟨(R Z1490 u30 30),(R (R Z5373 u84 84) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2508 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,(R Z7601 u30 30),Z3616,Z3616⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4983 u76 76) u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1782,(R (R Z5615 u90 90) u96 96),Z1782,Z1782⟩,⟨(R u56 Z2749 56),(R Z7006 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z4005,Z7843,Z4005,Z4005⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4444 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),(R (R Z5125 u78 78) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u40 Z2067 40),Z5868,(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨Z3153,(R Z7299 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z249,(R Z4763 u78 78),Z249,Z249⟩,⟨(R u87 Z1191 87),Z5259,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z2322 109),Z6727,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3390,Z7427,Z3390,Z3390⟩⟩,⟨⟨Z390,Z4892,Z390,Z390⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z5410 u84 84),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2526 49),Z6912,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3710,Z7640,Z3710,Z3710⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z5014 u76 76) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1878,(R Z5641 u90 90),Z1878,Z1878⟩,⟨(R Z2786 u120 120),(R (R Z7067 u16 16) u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4560 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,(R (R Z5156 u78 78) u96 96),Z1101,Z1101⟩,⟨Z2201,(R Z6242 u16 16),Z2201,Z2201⟩,⟨Z3203,(R Z7327 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z286,(R Z4788 u84 84),Z286,Z286⟩,⟨Z1218,Z5286,Z1218,Z1218⟩,⟨(R u45 Z2338 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,Z7479,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4919 u76 76) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5468 u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2558 113),Z6935,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3799,(R Z7681 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z774,(R Z5037 u76 76),Z774,Z774⟩,⟨(R u109 Z1931 109),Z5731,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 (R u40 Z2850 40) 56),(R Z7177 u16 16),(R u56 (R u40 Z2850 40) 56),(R u56 (R u40 Z2850 40) 56)⟩,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R Z5178 u78 78),Z1131,Z1131⟩,⟨(R u107 Z2232 107),(R Z6368 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3258 u123 123),(R Z7351 u16 16),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z330,(R Z4831 u90 90),Z330,Z330⟩,⟨Z1315,(R Z5321 u84 84),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6814,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3545,(R Z7535 u30 30),Z3545,Z3545⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4942 u76 76) u84 84) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1742,Z5494,Z1742,Z1742⟩,⟨(R (R Z2677 u84 84) u120 120),Z6969,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3878,(R (R Z7775 u30 30) u64 64),Z3878,Z3878⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1990 u104 104),(R Z5763 u96 96),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2970 u60 60),(R Z7218 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4254 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R Z5094 u78 78),Z990,Z990⟩,⟨(R u56 (R u40 Z2055 40) 56),Z5817,(R u56 (R u40 Z2055 40) 56),(R u56 (R u40 Z2055 40) 56)⟩,⟨(R u45 Z3108 45),Z7274,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4749 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1178 87),Z5215,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z2309 45),(R Z6588 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3353,(R (R Z7396 u16 16) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u40 Z360 40),Z4871,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1498,(R (R Z5377 u84 84) u96 96),Z1498,Z1498⟩,⟨(R u113 Z2512 113),(R Z6877 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7614,Z3632,Z3632⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4989 u76 76) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),(R Z5620 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2768,Z7027,Z2768,Z2768⟩,⟨Z4046,(R Z7852 u64 64),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4467 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1070 87),(R Z5140 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6034,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7304 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z264,Z4769,Z264,Z264⟩,⟨(R u87 Z1195 87),Z5263,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z2326 109),(R Z6748 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,Z7432,Z3434,Z3434⟩⟩,⟨⟨Z400,Z4903,Z400,Z400⟩,⟨Z1572,(R Z5438 u90 90),Z1572,Z1572⟩,⟨(R u49 Z2530 49),(R Z6918 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3735,(R Z7655 u30 30),Z3735,Z3735⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5020 u76 76) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1885 u104 104),(R Z5652 u90 90),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u56 Z2795 56),(R Z7086 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R (R Z4128 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4570 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5160 u78 78),Z1108,Z1108⟩,⟨Z2205,(R (R Z6258 u16 16) u30 30),Z2205,Z2205⟩,⟨Z3207,(R (R Z7331 u16 16) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z295 u78 78),(R Z4794 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1222 u23 23),Z5298,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 Z2358 109),Z6786,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,(R Z7488 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z466,(R (R Z4924 u76 76) u90 90),Z466,Z466⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5475,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2602 113),Z6944,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3823,Z7685,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R Z5045 u76 76),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R u40 Z1955 40),Z5742,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u56 (R u40 Z2859 40) 56),(R Z7184 u16 16),(R u56 (R u40 Z2859 40) 56),(R u56 (R u40 Z2859 40) 56)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z149,Z4702,Z149,Z149⟩,⟨Z1135,(R Z5186 u78 78),Z1135,Z1135⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6416 u30 30),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u124 Z3291 124),(R (R Z7365 u16 16) u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4837 u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5341 u84 84) u90 90),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2480,Z6825,Z2480,Z2480⟩,⟨Z3553,Z7558,Z3553,Z3553⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4951 u76 76) u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1756,Z5508,Z1756,Z1756⟩,⟨(R u49 Z2694 49),Z6975,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3882,(R Z7787 u30 30),Z3882,Z3882⟩⟩,⟨⟨Z904,(R Z5072 u78 78),Z904,Z904⟩,⟨Z1994,(R Z5769 u96 96),Z1994,Z1994⟩,⟨Z2978,(R Z7229 u30 30),Z2978,Z2978⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4330 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,(R Z5101 u78 78),Z996,Z996⟩,⟨(R u56 (R u40 Z2059 40) 56),Z5827,(R u56 (R u40 Z2059 40) 56),(R u56 (R u40 Z2059 40) 56)⟩,⟨(R u109 Z3137 109),(R Z7289 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4753 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1182 87),(R Z5236 u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z2313 109),(R (R Z6600 u30 30) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩,⟨⟨(R u40 Z369 40),Z4878,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1509,(R Z5389 u84 84),Z1509,Z1509⟩,⟨(R u113 Z2516 113),Z6889,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,Z7628,Z3639,Z3639⟩⟩,⟨⟨(R u45 Z631 45),(R Z5004 u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u40 Z1849 40),(R Z5627 u90 90),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2778,Z7032,Z2778,Z2778⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5146 u78 78),Z1077,Z1077⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6050,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3188,(R (R Z7311 u16 16) u30 30),Z3188,Z3188⟩⟩,⟨⟨Z270,Z4775,Z270,Z270⟩,⟨(R u87 Z1199 87),(R Z5269 u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 Z2330 45),Z6760,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3452,(R Z7443 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z404 u104 104),(R (R (R Z4908 u76 76) u78 78) u90 90),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1588,Z5455,Z1588,Z1588⟩,⟨(R u113 Z2550 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3759,(R (R Z7659 u30 30) u64 64),Z3759,Z3759⟩⟩,⟨⟨(R Z746 u16 16),(R Z5027 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1889 u104 104),(R Z5711 u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u87 Z2832 87),(R Z7117 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4586 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1123,(R Z5166 u78 78),Z1123,Z1123⟩,⟨(R u43 Z2214 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3211,(R Z7336 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z300,Z4804,Z300,Z300⟩,⟨(R Z1275 u27 27),Z5306,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R Z2381 u78 78),Z6794,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3501,Z7501,Z3501,Z3501⟩⟩,⟨⟨Z475,(R Z4929 u76 76),Z475,Z475⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5482,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),(R Z6950 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3854,(R Z7703 u30 30),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z5056 u76 76),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1968,(R Z5753 u96 96),Z1968,Z1968⟩,⟨(R Z2942 u123 123),Z7190,(R Z2942 u123 123),(R Z2942 u123 123)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4733 u76 76) u78 78),Z161,Z161⟩,⟨Z1139,(R Z5197 u84 84),Z1139,Z1139⟩,⟨(R u43 Z2246 43),Z6438,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R (R Z7369 u16 16) u30 30) u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z341,Z4854,Z341,Z341⟩,⟨(R u92 (R u91 Z1391 91) 92),(R (R Z5346 u84 84) u90 90),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R Z2485 u104 104),(R Z6830 u30 30),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3589,Z7571,Z3589,Z3589⟩⟩,⟨⟨(R u43 Z530 43),(R Z4957 u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1771,(R Z5603 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2714 113),Z6980,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R Z3977 u78 78),(R Z7791 u30 30),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩,⟨⟨Z908,(R (R (R Z5078 u78 78) u84 84) u96 96),Z908,Z908⟩,⟨Z2038,(R Z5777 u96 96),Z2038,Z2038⟩,⟨Z2989,Z7235,Z2989,Z2989⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4429 u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R (R Z5119 u78 78) u90 90),Z1005,Z1005⟩,⟨(R u56 (R u40 Z2063 40) 56),Z5845,(R u56 (R u40 Z2063 40) 56),(R u56 (R u40 Z2063 40) 56)⟩,⟨(R u109 Z3145 109),(R Z7294 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4759 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1186 87),(R Z5242 u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z2317 109),Z6718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,(R Z7414 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z382,Z4884,Z382,Z382⟩,⟨Z1516,(R Z5396 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2521 113),Z6902,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R Z7634 u30 30),Z3675,Z3675⟩⟩,⟨⟨(R u109 Z659 109),(R Z5010 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1866,(R Z5633 u90 90),Z1866,Z1866⟩,⟨(R Z2782 u120 120),(R Z7053 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z5150 u78 78) u96 96),Z1095,Z1095⟩,⟨Z2178,Z6182,Z2178,Z2178⟩,⟨Z3198,(R Z7320 u16 16),Z3198,Z3198⟩⟩,⟨⟨Z276,Z4779,Z276,Z276⟩,⟨(R u56 Z1214 56),(R Z5275 u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z2334 45),(R Z6767 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R Z7458 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4913 u76 76) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1611 91),(R Z5464 u96 96),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2554 113),(R Z6930 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3764,(R Z7672 u64 64),Z3764,Z3764⟩⟩,⟨⟨Z752,(R Z5031 u76 76),Z752,Z752⟩,⟨(R u109 Z1918 109),Z5718,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 (R u40 Z2843 40) 56),(R Z7169 u64 64),(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4648,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R Z5172 u78 78),Z1127,Z1127⟩,⟨(R u107 Z2226 107),(R Z6316 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3236 u64 64),(R Z7341 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),Z4812,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 Z1293 91),(R (R Z5317 u84 84) u96 96),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6803,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3521,Z7510,Z3521,Z3521⟩⟩,⟨⟨Z484,(R Z4935 u76 76),Z484,Z484⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5488,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2647 56),(R Z6962 u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3873,(R Z7729 u64 64),Z3873,Z3873⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1986,(R Z5759 u96 96),Z1986,Z1986⟩,⟨Z2956,Z7203,Z2956,Z2956⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z4738 u76 76) u90 90),Z180,Z180⟩,⟨Z1143,(R Z5203 u84 84),Z1143,Z1143⟩,⟨(R u107 Z2269 107),(R Z6460 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z7379 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u87 Z345 87),(R Z4860 u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5367 u84 84),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u49 Z2495 49),(R Z6851 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3609,(R Z7577 u64 64),Z3609,Z3609⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4964 u76 76),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1778,(R (R Z5609 u90 90) u96 96),Z1778,Z1778⟩,⟨(R u113 Z2725 113),(R Z6991 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3981,(R (R Z7796 u30 30) u64 64),Z3981,Z3981⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5082 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z2046 u104 104),(R Z5788 u96 96),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7244,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4249,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z5091 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u56 (R u40 Z2052 40) 56),Z5802,(R u56 (R u40 Z2052 40) 56),(R u56 (R u40 Z2052 40) 56)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7261 u30 30),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4744 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u87 Z1175 87),(R Z5212 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6492 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3339,(R Z7392 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z356,(R Z4867 u96 96),Z356,Z356⟩,⟨(R Z1491 u30 30),(R (R Z5374 u84 84) u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2509 113),(R Z6868 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,(R Z7602 u30 30),Z3618,Z3618⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4984 u76 76) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1815 107),(R (R Z5616 u90 90) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2750 56),(R (R Z7008 u30 30) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z4007,(R Z7847 u64 64),Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4452 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R (R Z5126 u78 78) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u56 (R u40 Z2068 40) 56),Z5978,(R u56 (R u40 Z2068 40) 56),(R u56 (R u40 Z2068 40) 56)⟩,⟨Z3158,(R Z7300 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z261,(R Z4766 u78 78),Z261,Z261⟩,⟨(R u87 Z1192 87),Z5260,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z2323 109),(R Z6732 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3418,Z7429,Z3418,Z3418⟩⟩,⟨⟨Z391,Z4893,Z391,Z391⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R Z5411 u84 84),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2527 49),Z6913,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3713,Z7641,Z3713,Z3713⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5015 u76 76) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1879,(R Z5642 u90 90),Z1879,Z1879⟩,⟨Z2787,Z7070,Z2787,Z2787⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4562 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,(R Z5157 u78 78),Z1102,Z1102⟩,⟨Z2202,(R Z6244 u16 16),Z2202,Z2202⟩,⟨Z3204,(R Z7328 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z289,(R (R Z4789 u84 84) u96 96),Z289,Z289⟩,⟨(R u56 Z1219 56),Z5287,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 Z2339 45),Z6779,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3467,Z7480,Z3467,Z3467⟩⟩,⟨⟨Z455,(R (R Z4920 u76 76) u78 78),Z455,Z455⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5471 u96 96),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u49 Z2576 49),(R Z6937 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3800,Z7682,Z3800,Z3800⟩⟩,⟨⟨Z775,(R Z5040 u76 76),Z775,Z775⟩,⟨Z1939,Z5733,Z1939,Z1939⟩,⟨(R u56 (R u40 Z2852 40) 56),(R (R Z7179 u16 16) u30 30),(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4674,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1132,(R Z5181 u78 78),Z1132,Z1132⟩,⟨(R u107 Z2234 107),Z6402,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3260 u123 123),(R (R Z7352 u16 16) u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z331,(R Z4832 u90 90),Z331,Z331⟩,⟨Z1316,(R Z5322 u84 84),Z1316,Z1316⟩,⟨Z2435,Z6818,Z2435,Z2435⟩,⟨Z3546,(R Z7536 u30 30),Z3546,Z3546⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4946 u76 76) u84 84),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1753,Z5498,Z1753,Z1753⟩,⟨Z2681,(R Z6970 u64 64),Z2681,Z2681⟩,⟨Z3879,(R Z7777 u30 30),Z3879,Z3879⟩⟩,⟨⟨Z883,(R Z5067 u78 78),Z883,Z883⟩,⟨(R Z1991 u104 104),(R Z5766 u96 96),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2971,Z7223,Z2971,Z2971⟩,(R Z4214 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4256 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,(R Z5095 u78 78),Z992,Z992⟩,⟨(R u40 Z2056 40),Z5818,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u45 Z3115 45),(R Z7277 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4750 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1179 87),Z5217,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z2310 45),(R Z6596 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,(R (R Z7397 u16 16) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u40 Z363 40),Z4874,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1500,(R (R Z5380 u84 84) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z6879,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,(R Z7617 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4990 u76 76) u90 90),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1828 107),(R Z5623 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2769,Z7029,Z2769,Z2769⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4513 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1071 87),(R Z5141 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6037 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7305 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z267,(R Z4771 u90 90),Z267,Z267⟩,⟨(R u87 Z1196 87),Z5266,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z2327 109),Z6752,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3437,(R Z7433 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4904 u76 76) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1575,(R Z5441 u90 90),Z1575,Z1575⟩,⟨(R u49 Z2531 49),(R Z6919 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3739,(R Z7656 u30 30),Z3739,Z3739⟩⟩,⟨⟨(R Z696 u30 30),(R Z5022 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1886 u104 104),(R Z5708 u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u87 Z2828 87),(R Z7098 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R (R Z4138 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4572 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,(R Z5163 u78 78),Z1111,Z1111⟩,⟨Z2206,(R (R Z6260 u16 16) u30 30),Z2206,Z2206⟩,⟨Z3208,(R Z7332 u16 16),Z3208,Z3208⟩⟩,⟨⟨(R Z297 u78 78),(R Z4797 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1230 87),Z5301,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 Z2360 109),Z6788,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3496,Z7489,Z3496,Z3496⟩⟩,⟨⟨Z469,(R Z4926 u76 76),Z469,Z469⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6945 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3830,(R Z7686 u64 64),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R Z5046 u76 76),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R u40 Z1956 40),Z5745,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2893,(R Z7185 u16 16),Z2893,Z2893⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z158,Z4704,Z158,Z158⟩,⟨Z1136,(R Z5192 u78 78),Z1136,Z1136⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨Z3293,(R (R Z7366 u16 16) u30 30),Z3293,Z3293⟩⟩,⟨⟨Z335,(R Z4849 u96 96),Z335,Z335⟩,⟨(R u92 (R u91 Z1387 91) 92),(R (R (R Z5342 u84 84) u90 90) u96 96),(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R Z2482 u104 104),Z6826,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3559,(R Z7563 u64 64),Z3559,Z3559⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4953 u76 76) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1768,(R (R Z5598 u90 90) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2708 113),Z6977,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3885,(R Z7788 u30 30),Z3885,Z3885⟩⟩,⟨⟨Z905,(R (R Z5073 u78 78) u84 84),Z905,Z905⟩,⟨(R Z1995 u104 104),(R Z5772 u96 96),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u124 Z2983 124),Z7231,(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4332 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R (R Z5116 u78 78) u90 90),Z999,Z999⟩,⟨(R u40 Z2060 40),Z5830,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u109 Z3139 109),(R Z7291 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4755 u78 78) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1183 87),(R (R Z5237 u90 90) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z2314 109),(R Z6708 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,Z7408,Z3375,Z3375⟩⟩,⟨⟨(R u40 Z372 40),Z4881,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1513,(R Z5391 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2517 113),(R Z6892 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,(R Z7629 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u45 Z633 45),(R Z5005 u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u40 Z1850 40),(R Z5630 u90 90),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2779,(R Z7033 u64 64),Z2779,Z2779⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4529,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1082 87),(R Z5147 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2155,(R Z6066 u30 30),Z2155,Z2155⟩,⟨Z3193,(R Z7315 u16 16),Z3193,Z3193⟩⟩,⟨⟨Z271,Z4776,Z271,Z271⟩,⟨(R u87 Z1200 87),(R Z5270 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z2331 45),(R Z6763 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,(R Z7454 u30 30),Z3454,Z3454⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4910 u76 76) u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5458,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2551 113),(R Z6927 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3760,(R Z7666 u64 64),Z3760,Z3760⟩⟩,⟨⟨(R Z747 u16 16),(R Z5028 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1890,(R Z5712 u96 96),Z1890,Z1890⟩,⟨(R u87 Z2833 87),(R Z7141 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4147 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4588 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R Z5167 u78 78),Z1124,Z1124⟩,⟨(R u43 Z2218 43),Z6298,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3232 u64 64),(R Z7338 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z309,Z4806,Z309,Z309⟩,⟨(R Z1278 u27 27),Z5312,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6797 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3505,(R Z7503 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z477,(R Z4930 u76 76),Z477,Z477⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5483,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2617 113),Z6955,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3861,(R (R Z7704 u30 30) u64 64),Z3861,Z3861⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5057 u78 78) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1975,(R Z5754 u96 96),Z1975,Z1975⟩,⟨Z2946,(R Z7193 u30 30),Z2946,Z2946⟩,(R Z4181 u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4734 u76 76),Z163,Z163⟩,⟨Z1140,(R (R Z5198 u84 84) u96 96),Z1140,Z1140⟩,⟨(R u43 Z2247 43),Z6442,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3317,(R Z7373 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u87 Z342 87),Z4857,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u92 (R u91 Z1392 91) 92),(R (R Z5350 u84 84) u90 90),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨(R Z2486 u104 104),Z6835,(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3591,Z7573,Z3591,Z3591⟩⟩,⟨⟨(R u107 Z551 107),(R Z4958 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,(R Z5606 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2718 113),(R Z6981 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨(R Z3978 u78 78),(R Z7792 u30 30),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩,⟨⟨Z928,(R (R Z5079 u78 78) u84 84),Z928,Z928⟩,⟨Z2041,(R Z5778 u96 96),Z2041,Z2041⟩,⟨(R Z2997 u90 90),Z7236,(R Z2997 u90 90),(R Z2997 u90 90)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4430 u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R (R Z5120 u78 78) u90 90),Z1008,Z1008⟩,⟨(R u40 Z2064 40),Z5855,(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨(R u109 Z3147 109),(R Z7295 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4760 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1187 87),(R Z5245 u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z2319 109),Z6719,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩,⟨⟨Z384,Z4887,Z384,Z384⟩,⟨Z1517,(R Z5398 u84 84),Z1517,Z1517⟩,⟨(R u49 Z2523 49),Z6904,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3677,Z7636,Z3677,Z3677⟩⟩,⟨⟨(R u109 Z660 109),(R Z5011 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1867,(R Z5636 u90 90),Z1867,Z1867⟩,⟨(R Z2783 u120 120),(R Z7055 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4101 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4552,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R (R Z5151 u78 78) u96 96),Z1096,Z1096⟩,⟨Z2196,(R Z6198 u30 30),Z2196,Z2196⟩,⟨Z3199,(R Z7321 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z277,Z4782,Z277,Z277⟩,⟨Z1215,(R Z5276 u96 96),Z1215,Z1215⟩,⟨(R u45 Z2335 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,(R Z7459 u30 30),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4914 u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1612 87),(R Z5465 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2555 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3769,Z7678,Z3769,Z3769⟩⟩,⟨⟨Z758,(R Z5034 u76 76),Z758,Z758⟩,⟨(R u109 Z1924 109),Z5720,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2844 56),(R Z7173 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R Z4151 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z5173 u78 78),Z1128,Z1128⟩,⟨(R u107 Z2227 107),Z6334,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3239,(R (R Z7342 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R Z324 u23 23),(R Z4827 u90 90),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u91 Z1296 91),(R Z5318 u84 84),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3522,(R Z7511 u64 64),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4936 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5489,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2652 u60 60),Z6964,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3874,(R Z7732 u64 64),Z3874,Z3874⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5063 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1987,(R Z5760 u96 96),Z1987,Z1987⟩,⟨Z2963,(R Z7206 u30 30),Z2963,Z2963⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4740 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1144,(R Z5206 u84 84),Z1144,Z1144⟩,⟨(R u107 Z2270 107),Z6466,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3324,(R (R Z7382 u16 16) u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u87 Z346 87),(R Z4861 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1466,(R Z5368 u84 84),Z1466,Z1466⟩,⟨(R u49 Z2505 49),(R Z6852 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,Z7584,Z3613,Z3613⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4965 u76 76),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1779,(R (R Z5610 u90 90) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2726 113),(R Z7002 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3983,Z7828,Z3983,Z3983⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z5083 u78 78) u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R Z2047 u104 104),Z5789,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7247 u64 64),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4251,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z5092 u78 78) u96 96),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u40 Z2053 40),Z5810,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7263 u30 30),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4745 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1176 87),Z5213,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z2300 45),(R Z6500 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,(R Z7393 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u40 Z357 40),Z4868,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1492,(R (R Z5375 u84 84) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2510 113),Z6874,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,(R Z7603 u30 30),Z3619,Z3619⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4985 u76 76) u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1818 107),(R Z5617 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2754,Z7018,Z2754,Z2754⟩,⟨(R Z4010 u96 96),(R Z7850 u64 64),(R Z4010 u96 96),(R Z4010 u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z4465 u90 90),Z35,Z35⟩,⟨Z1067,(R (R Z5138 u78 78) u96 96),Z1067,Z1067⟩,⟨(R u56 (R u40 Z2069 40) 56),(R Z5994 u30 30),(R u56 (R u40 Z2069 40) 56),(R u56 (R u40 Z2069 40) 56)⟩,⟨(R Z3179 u64 64),(R Z7302 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z262,(R Z4767 u78 78),Z262,Z262⟩,⟨(R u87 Z1193 87),Z5261,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2324 109),Z6736,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3432,Z7430,Z3432,Z3432⟩⟩,⟨⟨Z393,Z4896,Z393,Z393⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5417 u84 84),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2528 49),(R Z6916 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,(R Z7652 u30 30),Z3715,Z3715⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5016 u76 76) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1883,(R Z5645 u90 90),Z1883,Z1883⟩,⟨(R u56 Z2789 56),(R Z7073 u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4564 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5158 u78 78),Z1105,Z1105⟩,⟨Z2203,(R Z6252 u16 16),Z2203,Z2203⟩,⟨Z3205,(R Z7329 u16 16),Z3205,Z3205⟩⟩,⟨⟨Z292,(R Z4792 u84 84),Z292,Z292⟩,⟨(R u56 Z1220 56),Z5291,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2356 109),Z6781,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,Z7484,Z3488,Z3488⟩⟩,⟨⟨Z459,(R (R Z4921 u76 76) u84 84),Z459,Z459⟩,⟨(R u91 Z1617 91),(R Z5472 u96 96),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2579 49),Z6939,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3810,Z7683,Z3810,Z3810⟩⟩,⟨⟨Z776,(R Z5041 u76 76),Z776,Z776⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u56 Z2853 56),(R Z7180 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4157 u78 78)⟩⟩,⟨⟨⟨Z139,Z4676,Z139,Z139⟩,⟨Z1133,(R Z5182 u78 78),Z1133,Z1133⟩,⟨(R u107 Z2235 107),Z6406,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3262 u123 123),(R (R Z7362 u16 16) u30 30),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4833 u90 90),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1317,(R Z5325 u84 84),Z1317,Z1317⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6820 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3547,(R (R Z7538 u30 30) u64 64),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4947 u76 76) u84 84),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1754,Z5501,Z1754,Z1754⟩,⟨(R u49 Z2682 49),Z6971,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3880,(R Z7778 u30 30),Z3880,Z3880⟩⟩,⟨⟨Z894,(R Z5068 u78 78),Z894,Z894⟩,⟨(R Z1992 u104 104),(R Z5767 u96 96),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u124 Z2973 124),(R Z7226 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4216 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4274 u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R Z5097 u78 78),Z993,Z993⟩,⟨(R u56 (R u40 Z2057 40) 56),Z5823,(R u56 (R u40 Z2057 40) 56),(R u56 (R u40 Z2057 40) 56)⟩,⟨(R u45 Z3121 45),(R Z7286 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4751 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1180 87),Z5220,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z2311 45),(R (R Z6597 u30 30) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3359,Z7399,Z3359,Z3359⟩⟩,⟨⟨Z365,Z4875,Z365,Z365⟩,⟨Z1506,(R (R Z5381 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2514 113),(R Z6883 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,Z7623,Z3635,Z3635⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z5002 u76 76) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1833,(R Z5624 u90 90),Z1833,Z1833⟩,⟨Z2770,(R Z7030 u64 64),Z2770,Z2770⟩,(R (R Z4050 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4515 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1072 87),(R Z5142 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6042,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z268,Z4773,Z268,Z268⟩,⟨(R u87 Z1197 87),Z5267,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2328 109),(R Z6755 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3439,(R Z7435 u30 30),Z3439,Z3439⟩⟩,⟨⟨(R Z402 u104 104),(R (R (R Z4905 u76 76) u78 78) u84 84),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1576,(R Z5442 u90 90),Z1576,Z1576⟩,⟨(R u49 Z2532 49),(R Z6920 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3756,(R Z7657 u30 30),Z3756,Z3756⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5023 u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1887,(R Z5709 u96 96),Z1887,Z1887⟩,⟨(R u87 Z2829 87),(R Z7109 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R (R Z4140 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4582 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5164 u78 78),Z1114,Z1114⟩,⟨(R u43 Z2210 43),(R Z6278 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3209,(R (R Z7334 u16 16) u30 30),Z3209,Z3209⟩⟩,⟨⟨(R Z298 u78 78),(R Z4798 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z5302,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2361 109),Z6790,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3498,(R Z7492 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z471,(R (R Z4927 u76 76) u96 96),Z471,Z471⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5479,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),Z6946,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3847,(R Z7700 u30 30),Z3847,Z3847⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5049 u76 76),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u40 Z1959 40),Z5746,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R u49 Z2902 49),(R Z7186 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z159,Z4708,Z159,Z159⟩,⟨Z1137,(R Z5193 u84 84),Z1137,Z1137⟩,⟨(R u43 Z2243 43),Z6430,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3296 124),(R (R Z7367 u16 16) u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u87 Z336 87),Z4852,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u92 (R u91 Z1388 91) 92),(R (R Z5344 u84 84) u90 90),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨(R Z2483 u104 104),Z6827,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3560,Z7567,Z3560,Z3560⟩⟩,⟨⟨(R u43 Z521 43),(R Z4955 u76 76),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1769,(R Z5600 u90 90),Z1769,Z1769⟩,⟨(R u113 Z2712 113),Z6978,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3886,(R Z7789 u30 30),Z3886,Z3886⟩⟩,⟨⟨Z906,(R (R (R Z5075 u78 78) u84 84) u90 90),Z906,Z906⟩,⟨Z1996,(R Z5773 u96 96),Z1996,Z1996⟩,⟨(R u124 Z2984 124),Z7233,(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4426 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R (R (R Z5117 u78 78) u90 90) u96 96),Z1001,Z1001⟩,⟨(R u56 (R u40 Z2061 40) 56),Z5831,(R u56 (R u40 Z2061 40) 56),(R u56 (R u40 Z2061 40) 56)⟩,⟨(R u109 Z3141 109),(R Z7292 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4757 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1184 87),(R Z5239 u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z2315 109),Z6713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,(R Z7410 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z380,Z4882,Z380,Z380⟩,⟨Z1514,(R Z5392 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2518 113),(R Z6900 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3665,(R Z7631 u64 64),Z3665,Z3665⟩⟩,⟨⟨(R u45 Z634 45),(R Z5006 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1853,(R Z5631 u90 90),Z1853,Z1853⟩,⟨Z2780,(R Z7035 u64 64),Z2780,Z2780⟩,(R (R Z4082 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1083 87),(R (R Z5148 u78 78) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2175,(R Z6068 u30 30),Z2175,Z2175⟩,⟨Z3195,(R Z7316 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z272,Z4777,Z272,Z272⟩,⟨Z1201,(R Z5271 u96 96),Z1201,Z1201⟩,⟨(R u45 Z2332 45),(R Z6764 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3455,(R Z7456 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z406,(R (R (R Z4911 u76 76) u78 78) u96 96),Z406,Z406⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5459,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2552 113),(R Z6928 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3762,Z7669,Z3762,Z3762⟩⟩,⟨⟨(R Z748 u16 16),(R Z5029 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1892 45),(R Z5715 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2834 u120 120),(R (R Z7144 u30 30) u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4600,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,(R Z5170 u78 78),Z1125,Z1125⟩,⟨(R u43 Z2221 43),Z6302,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3234 u64 64),(R Z7339 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z318,Z4808,Z318,Z318⟩,⟨Z1279,(R (R Z5314 u84 84) u90 90),Z1279,Z1279⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6801,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3517,Z7507,Z3517,Z3517⟩⟩,⟨⟨Z478,(R Z4931 u76 76),Z478,Z478⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5486,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2626 u123 123),Z6959,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3866,Z7714,Z3866,Z3866⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1976,(R Z5755 u96 96),Z1976,Z1976⟩,⟨Z2952,Z7198,Z2952,Z2952⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z4735 u76 76) u84 84),Z164,Z164⟩,⟨Z1141,(R Z5200 u84 84),Z1141,Z1141⟩,⟨(R u43 Z2249 43),(R Z6446 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3319,(R Z7374 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u87 Z343 87),Z4858,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u92 (R u91 Z1394 91) 92),(R (R Z5351 u84 84) u90 90),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨(R u49 Z2490 49),(R Z6848 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3606,Z7574,Z3606,Z3606⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4959 u76 76),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1774,(R Z5607 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2719 113),Z6987,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z3979 u78 78),(R (R Z7793 u30 30) u64 64),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z5080 u78 78) u84 84),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R Z2043 u104 104),(R Z5781 u96 96),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u43 Z3016 43),(R Z7237 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4431 u90 90) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5121 u78 78) u90 90),Z1042,Z1042⟩,⟨(R u56 (R u40 Z2065 40) 56),Z5856,(R u56 (R u40 Z2065 40) 56),(R u56 (R u40 Z2065 40) 56)⟩,⟨(R u109 Z3150 109),(R Z7296 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z244,(R Z4761 u78 78),Z244,Z244⟩,⟨(R u87 Z1189 87),(R Z5246 u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z2320 109),(R Z6722 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z7423,Z3385,Z3385⟩⟩,⟨⟨Z385,Z4888,Z385,Z385⟩,⟨Z1518,(R Z5403 u84 84),Z1518,Z1518⟩,⟨(R u49 Z2524 49),Z6905,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3696,Z7638,Z3696,Z3696⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z5012 u76 76) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1873,(R Z5637 u90 90),Z1873,Z1873⟩,⟨(R Z2784 u120 120),(R Z7056 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4103 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,(R (R Z5152 u78 78) u96 96),Z1098,Z1098⟩,⟨Z2199,Z6218,Z2199,Z2199⟩,⟨Z3200,(R (R Z7323 u16 16) u30 30),Z3200,Z3200⟩⟩,⟨⟨Z283,(R Z4784 u84 84),Z283,Z283⟩,⟨(R u56 Z1216 56),Z5280,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2336 45),(R Z6774 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R (R Z7460 u30 30) u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4915 u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1613 87),(R Z5466 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2556 113),Z6933,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3773,Z7679,Z3773,Z3773⟩⟩,⟨⟨Z772,(R Z5035 u76 76),Z772,Z772⟩,⟨(R u109 Z1925 109),Z5726,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 (R u40 Z2846 40) 56),(R Z7175 u16 16),(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩,(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R Z5176 u78 78),Z1129,Z1129⟩,⟨(R u107 Z2228 107),Z6350,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3241,(R (R Z7344 u16 16) u30 30),Z3241,Z3241⟩⟩,⟨⟨Z328,(R (R Z4828 u90 90) u96 96),Z328,Z328⟩,⟨Z1299,(R Z5319 u84 84),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6806,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3524,(R Z7532 u30 30),Z3524,Z3524⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4937 u76 76) u84 84),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5492,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2662 124),Z6966,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3875,(R Z7771 u30 30),Z3875,Z3875⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1988,(R Z5761 u96 96),Z1988,Z1988⟩,⟨Z2964,(R Z7214 u64 64),Z2964,Z2964⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4741 u76 76) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1145,(R Z5207 u84 84),Z1145,Z1145⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6474,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3325,(R Z7388 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z348,(R Z4862 u96 96),Z348,Z348⟩,⟨Z1477,(R Z5371 u84 84),Z1477,Z1477⟩,⟨(R u113 Z2506 113),(R Z6853 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,(R Z7598 u30 30),Z3614,Z3614⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4980 u76 76) u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1780,(R (R Z5611 u90 90) u96 96),Z1780,Z1780⟩,⟨Z2734,(R Z7004 u30 30),Z2734,Z2734⟩,⟨Z3984,(R Z7829 u64 64),Z3984,Z3984⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5086 u78 78) u84 84),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2048,Z5790,Z2048,Z2048⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7257 u30 30),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31111 ok31111)
