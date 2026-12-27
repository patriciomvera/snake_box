import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s15256 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8264979114614571089974) (lf 155655) (lf 155655)) (node (lf 34638576082975) (lf 9445615772429915291704) (lf 34638576082975) (lf 34638576082975)) (lf 1941613) (lf 3383707)) (node (node (lf 1171471) (lf 828737102253850632) (lf 1171471) (lf 1171471)) (lf 15772278987) (lf 16712130791) (lf 112160387203096)) (node (node (lf 6509813785) (lf 104457765879820) (lf 6509813785) (lf 6509813785)) (lf 1728711) (lf 70927023841377) (lf 138551887888456)) (node (node (lf 12416606373) (lf 6567806593440074252326) (lf 12416606373) (lf 12416606373)) (lf 9445746397716005191888) (lf 3260741) (lf 1008893184392413214))) (node (node (node (lf 4630585349) (lf 950373879711924232) (lf 4630585349) (lf 4630585349)) (node (lf 1144019321196298398) (lf 1044949469739221052) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 13503584176538450182222) (lf 13826023502)) (node (node (lf 1243039678253408260) (lf 8707745983091911983112) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 1062970472298815690) (lf 136905641238745) (lf 138549069316126)) (node (node (lf 100066766635142) (lf 6272631653468280750094) (lf 100066766635142) (lf 100066766635142)) (lf 16711885013) (lf 2105593) (lf 136354475212896)) (node (node (lf 34638441930791) (lf 1153012772662378534) (lf 34638441930791) (lf 34638441930791)) (lf 8929278100447367282850) (lf 3359063) (lf 136347495284776))) (node (node (node (lf 4765048839) (lf 140746079068220) (lf 4765048839) (lf 4765048839)) (node (lf 8412634141899923931268) (lf 8707908145663846449220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941713) (lf 819744752982736926)) (node (node (lf 3825410057) (lf 1062927584632881164) (lf 3825410057) (lf 3825410057)) (lf 53331750412361) (lf 17114816699) (lf 13422362668)) (node (node (lf 90068884478223274941366282) (lf 9445831922122285285390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728667) (lf 3178773) (lf 900803493190008856)) (node (node (lf 1405189058262908968) (lf 855777391849996330) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 16443547845) (lf 3309923) (lf 1144052852273938472))) (node (node (node (lf 109961364447364) (lf 7674485120582419595272) (lf 109961364447364) (lf 109961364447364)) (lf 128106595147913) (lf 13724936101522781798484) (lf 1135019269370642508)) (node (node (lf 12550660251) (lf 1044926379994693644) (lf 12550660251) (lf 12550660251)) (lf 102762974726248130400632900) (lf 1153060609606910172) (lf 17046683694)) (node (node (lf 59927477723149) (lf 828752495416639524) (lf 59927477723149) (lf 59927477723149)) (lf 16980353237) (lf 3227943) (lf 8265060162915189489688)) (node (node (lf 105015911276715) (lf 828760191998033970) (lf 105015911276715) (lf 105015911276715)) (lf 13282196222757368004680) (lf 3195253) (lf 837769590141796398)))) (node (node (node (node (lf 1204357) (lf 8265042167208377647162) (lf 1204357) (lf 1204357)) (node (lf 69823216672815) (lf 9445777902016500924472) (lf 69823216672815) (lf 69823216672815)) (lf 13429788191944845590604) (lf 3506559)) (node (node (lf 113810124955783) (lf 9445561702846107680776) (lf 113810124955783) (lf 113810124955783)) (lf 59928551710789) (lf 17114783927) (lf 136349643374616)) (node (node (lf 417827) (lf 129749620326412) (lf 417827) (lf 417827)) (lf 2023575) (lf 17249067261) (lf 123158993305676)) (node (node (lf 16443138197) (lf 8707628905994274553894) (lf 16443138197) (lf 16443138197)) (lf 942187) (lf 3375433) (lf 7379535385880762466334))) (node (node (node (lf 2483200005) (lf 14965768204) (lf 2483200005) (lf 2483200005)) (node (lf 17181425848) (lf 1071984262045827132) (lf 17181425848) (lf 17181425848)) (lf 17114718439) (lf 15033720928)) (node (node (lf 1237015) (lf 8781587002582412951560) (lf 1237015) (lf 1237015)) (lf 61028331806735) (lf 9445854497302006923448) (lf 12482723880)) (node (node (lf 31338833174565) (lf 6789167509130851991566) (lf 31338833174565) (lf 31338833174565)) (lf 16711885001) (lf 3187075) (lf 139654620758136)) (node (node (lf 105015777091751) (lf 8707908129171172032550) (lf 105015777091751) (lf 105015777091751)) (lf 7047258181) (lf 3359067) (lf 954863182198259752))) (node (node (node (lf 13355786375) (lf 747672307484426248) (lf 13355786375) (lf 13355786375)) (node (lf 98531217785703672605851654) (lf 9445795929609149972560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1153052362330144976) (lf 123156241842220)) (node (node (lf 828746454143238280) (lf 828752495148040204) (lf 828746454143238280) (lf 828746454143238280)) (lf 14027448521) (lf 2072701) (lf 15033172012)) (node (node (lf 128654337392778) (lf 6272640672762163413028) (lf 128654337392778) (lf 128654337392778)) (lf 9224371956932425629850) (lf 3408153) (lf 1116976278525018136)) (node (node (lf 16711622839) (lf 1071950177185005610) (lf 16711622839) (lf 16711622839)) (lf 7449944167) (lf 3309929) (lf 927841584031383596))) (node (node (node (lf 2885787659) (lf 738665109706276872) (lf 2885787659) (lf 2885787659)) (lf 128106595131529) (lf 139104933028053) (lf 1135030259721961507)) (node (node (lf 1802394) (lf 855777391849848844) (lf 1802394) (lf 1802394)) (lf 9003002018649834406084) (lf 70927023792239) (lf 138550679928886)) (node (node (lf 34637770743823) (lf 936838887815741476) (lf 34637770743823) (lf 34637770743823)) (lf 2072797) (lf 3162419) (lf 9298167903037351002136)) (node (node (lf 1126004372998078634) (lf 8707718984583891894322) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16712016103) (lf 3375481) (lf 1116994970222805038)))) (node (node (node (node (lf 1597575) (lf 9298167921729048674362) (lf 1597575) (lf 1597575)) (node (lf 12819325087) (lf 1062953972912341052) (lf 12819325087) (lf 12819325087)) (lf 16980484331) (lf 1597480)) (node (node (lf 113260302033030) (lf 1044909887320457224) (lf 113260302033030) (lf 113260302033030)) (lf 59928820162573) (lf 70926621122665) (lf 10603560990)) (node (node (lf 1466531) (lf 1071961172301299724) (lf 1466531) (lf 1466531)) (lf 5973385289) (lf 2105599) (lf 123159127523406)) (node (node (lf 16443023509) (lf 8707691956389057855526) (lf 16443023509) (lf 16443023509)) (lf 1990885) (lf 3391821) (lf 9297996769550045495326))) (node (node (node (lf 13221568645) (lf 1062965521542905892) (lf 13221568645) (lf 13221568645)) (node (lf 1663171) (lf 1099008059235991612) (lf 1663171) (lf 1663171)) (lf 1958125) (lf 16913031292)) (node (node (lf 10671562903) (lf 8781713103371979554824) (lf 10671562903) (lf 10671562903)) (lf 8781650092566125297862) (lf 8389615675) (lf 14227767336)) (node (node (lf 57728185999399) (lf 7231952417295469838350) (lf 57728185999399) (lf 57728185999399)) (lf 1007643) (lf 3350935) (lf 7526983234382605828120)) (node (node (lf 9076653869361651925142) (lf 8560090984400371990570) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852564549) (lf 3318163) (lf 1117004865827602472))) (node (node (node (lf 11208417415) (lf 855758700151930888) (lf 11208417415) (lf 11208417415)) (lf 1646665) (lf 16443662515) (lf 138551552344108)) (node (node (lf 3959676955) (lf 1044925280483049484) (lf 3959676955) (lf 3959676955)) (lf 15101206729) (lf 68727329366077) (lf 12214255662)) (node (node (lf 24741897609229) (lf 8707610890496253411364) (lf 24741897609229) (lf 24741897609229)) (lf 6241820749) (lf 3440927) (lf 1008889885857529880)) (node (node (lf 16711622809) (lf 8707718980185845383210) (lf 16711622809) (lf 16711622809)) (lf 7449927719) (lf 3244397) (lf 1008908577555300396))) (node (node (node (lf 13624270987) (lf 747672308961034248) (lf 13624270987) (lf 13624270987)) (lf 8560226109437932765320) (lf 16980549861) (lf 1144052856904466556)) (node (node (lf 2080563215) (lf 1071950177184858124) (lf 2080563215) (lf 2080563215)) (lf 729159) (lf 115457138711704186097745982) (lf 116560715481146)) (node (node (lf 61027123585063) (lf 1153011673150750756) (lf 61027123585063) (lf 61027123585063)) (lf 778271) (lf 3178813) (lf 837756396002148382)) (node (node (lf 68723570860077) (lf 1044936275599523896) (lf 68723570860077) (lf 68723570860077)) (lf 7449976939) (lf 3506553) (lf 1144026463994478638)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298077857433082495048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 17114325151) (lf 936856480001851452) (lf 17114325151) (lf 17114325151)) (lf 16980484301) (lf 13087719478)) (node (node (lf 12013707411) (lf 1152996279987961864) (lf 12013707411) (lf 12013707411)) (lf 121510062301381) (lf 113643749955258445950943320) (lf 113260301500446)) (node (node (lf 125355399856260) (lf 1062977062656868364) (lf 125355399856260) (lf 125355399856260)) (lf 6510288921) (lf 17249050849) (lf 123159530176596)) (node (node (lf 134152767963284) (lf 1044926379994873894) (lf 134152767963284) (lf 134152767963284)) (lf 1990891) (lf 3375445) (lf 9371954882630858309662))) (node (node (node (lf 1105927) (lf 129756532932668) (lf 1105927) (lf 1105927)) (node (lf 97926681115941660810297348) (lf 8707908142365311565886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906709713) (lf 1008913529116033048)) (node (node (lf 10671546503) (lf 738668406630367244) (lf 10671546503) (lf 10671546503)) (lf 8781650092016033906830) (lf 16980599019) (lf 17046683688)) (node (node (lf 57727112224777) (lf 1062927584633257998) (lf 57727112224777) (lf 57727112224777)) (lf 2056413) (lf 3244301) (lf 927825091356852248)) (node (node (lf 31339772715033) (lf 8707691958588081111082) (lf 31339772715033) (lf 31339772715033)) (lf 15638241445) (lf 3490145) (lf 1135030259721961512))) (node (node (node (lf 83572078723204) (lf 1071931485486940168) (lf 83572078723204) (lf 83572078723204)) (lf 57729259970569) (lf 68727597867093) (lf 1144021519950659638)) (node (node (lf 1269899) (lf 828753594659684364) (lf 1269899) (lf 1269899)) (lf 1728707) (lf 139104664527069) (lf 14227767342)) (node (node (lf 59926403964941) (lf 8560054952304818077732) (lf 59926403964941) (lf 59926403964941)) (lf 15101305037) (lf 3309861) (lf 9371783742546483036184)) (node (node (lf 34638710399019) (lf 9003056036550084984874) (lf 34638710399019) (lf 34638710399019)) (lf 16577781927) (lf 3285391) (lf 1135019264605519916))) (node (node (node (lf 1207006482449645572) (lf 765686707470549000) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 1663051) (lf 8121147447) (lf 10200924184)) (node (node (lf 999886538786652302) (lf 936849882931986444) (lf 999886538786652302) (lf 999886538786652302)) (lf 1827033) (lf 9445881521099197104318) (lf 113263120072776)) (node (node (lf 11289920813158002606098) (lf 9445777891021384646692) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1826975) (lf 3350935) (lf 927828389891768350)) (node (node (lf 173731159187500) (lf 1153022668267028536) (lf 173731159187500) (lf 173731159187500)) (lf 15906726059) (lf 3416479) (lf 1144037459110920238))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265060179407863906358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 69823216705583) (lf 8560226100085774745656) (lf 69823216705583) (lf 69823216705583)) (lf 68726792478797) (lf 3408255)) (node (node (lf 43433863667727) (lf 7674674271766769500168) (lf 43433863667727) (lf 43433863667727)) (lf 1679437) (lf 16712130743) (lf 113259898847256)) (node (node (lf 303139) (lf 107756703416332) (lf 303139) (lf 303139)) (lf 2023635) (lf 70927023808609) (lf 139651399532616)) (node (node (lf 12416606357) (lf 6789167522324991524902) (lf 12416606357) (lf 12416606357)) (lf 1013431976714764496) (lf 3293509) (lf 1134993975837835294))) (node (node (node (lf 1409392645) (lf 1004417075240370184) (lf 1409392645) (lf 1409392645)) (node (lf 1564857) (lf 1062963868517138492) (lf 1564857) (lf 1564857)) (lf 13503516619794991923246) (lf 14228414548)) (node (node (lf 1253525) (lf 9445615746041636225032) (lf 1253525) (lf 1253525)) (lf 1062970472097464516) (lf 9445854497302812360920) (lf 139648580960286)) (node (node (lf 126456052375714) (lf 738668408241160206) (lf 126456052375714) (lf 126456052375714)) (lf 15101272265) (lf 17249018081) (lf 138553498501216)) (node (node (lf 34638307680295) (lf 8707718977986822127654) (lf 34638307680295) (lf 34638307680295)) (lf 1876069) (lf 3408215) (lf 138546786975784))) (node (node (node (lf 9597689991) (lf 140752454680636) (lf 9597689991) (lf 9597689991)) (node (lf 8412670170696942895236) (lf 9445777908613570691140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2105577) (lf 878301993499017246)) (node (node (lf 84628054252196339615170568) (lf 1152999578522468364) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 53331750395977) (lf 16846315707) (lf 13690830892)) (node (node (lf 90068884532266470469812234) (lf 828743699323617300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 2056395) (lf 3195157) (lf 918817891967926296)) (node (node (lf 1515703) (lf 936842186350624810) (lf 1515703) (lf 1515703)) (lf 16443547813) (lf 3178857) (lf 112155286683692))) (node (node (node (lf 1138699) (lf 7674512142180183867400) (lf 1138699) (lf 1138699)) (lf 128107132035269) (lf 13724936103172250566740) (lf 1144026468625399884)) (node (node (lf 1261716) (lf 1062940778772611084) (lf 1261716) (lf 1261716)) (lf 102762089264516544363790356) (lf 1139548161054703836) (lf 109963377180726)) (node (node (lf 34637770743847) (lf 8707691955289546227748) (lf 34637770743847) (lf 34637770743847)) (lf 1810645) (lf 3326247) (lf 8265069170114444247064)) (node (node (lf 105015911211163) (lf 1044932977064640562) (lf 105015911211163) (lf 105015911211163)) (lf 13282196222757368004648) (lf 3228021) (lf 1008906378532012078)))) (node (node (node (node (lf 1597573) (lf 8265060181606887161914) (lf 1597573) (lf 1597573)) (node (lf 69823216672799) (lf 8781713129760258621496) (lf 69823216672799) (lf 69823216672799)) (lf 13429788191944845590572) (lf 13087473688)) (node (node (lf 86871016292486) (lf 855758700152324104) (lf 86871016292486) (lf 86871016292486)) (lf 59928551710733) (lf 2039929) (lf 138548666662936)) (node (node (lf 1351843) (lf 130849266171916) (lf 1351843) (lf 1351843)) (lf 9076798002143725928598) (lf 17249067257) (lf 136353133035596)) (node (node (lf 12416491669) (lf 9002776811174164250662) (lf 12416491669) (lf 12416491669)) (lf 106994141370981130044981282) (lf 3408201) (lf 7527109338470707314718))) (node (node (node (lf 4630683653) (lf 129756532932620) (lf 4630683653) (lf 4630683653)) (node (lf 565315) (lf 1099005860212703292) (lf 565315) (lf 565315)) (lf 16040911055) (lf 15033172035)) (node (node (lf 2080579607) (lf 9002947931467330224136) (lf 2080579607) (lf 2080579607)) (lf 100949364644900102929465414) (lf 9445854496202495295672) (lf 13422362664)) (node (node (lf 22542605918217) (lf 765690006005432334) (lf 22542605918217) (lf 22542605918217)) (lf 14564270233) (lf 3219847) (lf 139654889193596)) (node (node (lf 105015642841255) (lf 8781713119864653971494) (lf 105015642841255) (lf 105015642841255)) (lf 7047258149) (lf 3391835) (lf 1144014369366392872))) (node (node (node (lf 10134610055) (lf 765686706262343688) (lf 10134610055) (lf 10134610055)) (node (lf 13893181639) (lf 9445795942803289505896) (lf 13893181639) (lf 13893181639)) (lf 1990771) (lf 123158389325868)) (node (node (lf 972878684850667668) (lf 90163980304396) (lf 972878684850667668) (lf 972878684850667668)) (lf 15101206735) (lf 70926889558125) (lf 16643981356)) (node (node (lf 1053944578863022218) (lf 6789149506826970382372) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 6510321749) (lf 3424537) (lf 1134990677302935576)) (node (node (lf 136901614297241) (lf 1098971775351881770) (lf 136901614297241) (lf 136901614297241)) (lf 7047274567) (lf 3342697) (lf 954863182198259756))) (node (node (node (lf 2885804043) (lf 8707601867903835865096) (lf 2885804043) (lf 2885804043)) (lf 119311039013001) (lf 16980582645) (lf 1135030259721961539)) (node (node (lf 14765211796) (lf 936842186350477324) (lf 14765211796) (lf 14765211796)) (lf 8117540287063797563540) (lf 70927023726655) (lf 139650191573046)) (node (node (lf 61027123585067) (lf 1044925280483246116) (lf 61027123585067) (lf 61027123585067)) (lf 794719) (lf 3227955) (lf 9371954879332323426328)) (node (node (lf 1126004372998078618) (lf 855785088431390776) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 136904835915977) (lf 3408249) (lf 1008918473160097838)))) (node (node (node (node (lf 1204363) (lf 9371954898024021098554) (lf 1204363) (lf 1204363)) (node (lf 17114325179) (lf 1071961172301299772) (lf 17114325179) (lf 17114325179)) (lf 15906726093) (lf 1335340)) (node (node (lf 3422724115) (lf 1062924286098374664) (lf 3422724115) (lf 3422724115)) (lf 59928551661581) (lf 70926621122617) (lf 10603577374)) (node (node (lf 1351717) (lf 1153029265336860684) (lf 1351717) (lf 1351717)) (lf 8120901717) (lf 17249067233) (lf 136353267253326)) (node (node (lf 101167016476820) (lf 855775192826740774) (lf 101167016476820) (lf 101167016476820)) (lf 1876163) (lf 3359055) (lf 9371846796239801221150))) (node (node (node (lf 11074183301) (lf 1062972118612672548) (lf 11074183301) (lf 11074183301)) (node (lf 1613893) (lf 1153051255569743932) (lf 1613893) (lf 1613893)) (lf 1958121) (lf 17047249022)) (node (node (lf 10268893319) (lf 9003074032256896827400) (lf 10268893319) (lf 10268893319)) (lf 8191291231262545068174) (lf 8523833403) (lf 15033172008)) (node (node (lf 57727112241161) (lf 9445561706144642564110) (lf 57727112241161) (lf 57727112241161)) (lf 104576584825608356753915930) (lf 3293449) (lf 7822131139562495524888)) (node (node (lf 9076626847213796245654) (lf 8707664936990316838954) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6778560549) (lf 3375457) (lf 1135019264605519912))) (node (node (node (lf 1122313) (lf 936823494652559368) (lf 1122313) (lf 1122313)) (lf 57729259986953) (lf 2007157) (lf 918841538581725238)) (node (node (lf 10404224882845061103626) (lf 1062939679260966924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1008921229322191048) (lf 114852675792889672658419804) (lf 12482723886)) (node (node (lf 59926403964965) (lf 6789167521225479897124) (lf 59926403964965) (lf 59926403964965)) (lf 8389369941) (lf 3490079) (lf 7822239225953552613400)) (node (node (lf 16711622809) (lf 9002866885365735079978) (lf 16711622809) (lf 16711622809)) (lf 16577798375) (lf 3309933) (lf 954873077803057196))) (node (node (node (lf 11476885643) (lf 7674593206973476683784) (lf 11476885643) (lf 11476885643)) (lf 8560262138234951729288) (lf 16443547861) (lf 86871619387416)) (node (node (lf 4228112399) (lf 1153014971685486604) (lf 4228112399) (lf 4228112399)) (lf 581655) (lf 115457101795695841518534718) (lf 123157785346106)) (node (node (lf 61026049777679) (lf 8707718976887310499876) (lf 61026049777679) (lf 61026049777679)) (lf 1843423) (lf 3195197) (lf 1144001175226744862)) (node (node (lf 173726931304492) (lf 1062950674377441336) (lf 173726931304492) (lf 173726931304492)) (lf 7315742763) (lf 3187075) (lf 1008922871206674478)))) (node (node (node (node (lf 1089541) (lf 9371864833728054919240) (lf 1089541) (lf 1089541)) (node (lf 105015911309471) (lf 1044942872669356092) (lf 105015911309471) (lf 105015911309471)) (lf 1135037413930598604) (lf 13087752250)) (node (node (lf 1220629) (lf 7674701293364533772296) (lf 1220629) (lf 1220629)) (lf 8707854109071898132676) (lf 113643749955258445950812216) (lf 116558836432926)) (node (node (lf 30239724216359) (lf 1071986461069115404) (lf 30239724216359) (lf 30239724216359)) (lf 8120901705) (lf 2105597) (lf 136353669906516)) (node (node (lf 1499191) (lf 1062940778772791334) (lf 1499191) (lf 1499191)) (lf 1925315) (lf 3391829) (lf 112155286667304))) (node (node (node (lf 1006706695) (lf 129757338239036) (lf 1006706695) (lf 1006706695)) (node (lf 97926681115943859833552900) (lf 9003074061943710777406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1941737) (lf 1144021517937393688)) (node (node (lf 12282224791) (lf 765690004797243404) (lf 12282224791) (lf 12282224791)) (lf 1712209) (lf 16980598971) (lf 376876)) (node (node (lf 57728185999369) (lf 1152999578522845198) (lf 57728185999369) (lf 57728185999369)) (lf 1810587) (lf 3293453) (lf 954846689523728408)) (node (node (lf 66524279136297) (lf 8781478934883053535274) (lf 66524279136297) (lf 66524279136297)) (lf 16443613413) (lf 3514795) (lf 1144037459110920232))) (node (node (node (lf 109960357789828) (lf 6272532570977943535624) (lf 109960357789828) (lf 109960357789828)) (lf 57729796874249) (lf 66528306045013) (lf 918844280247222307)) (node (node (lf 1532059) (lf 91263491948556) (lf 1532059) (lf 1532059)) (lf 1990867) (lf 9445872513900345131228) (lf 15033172014)) (node (node (lf 33538124849165) (lf 8707628904894762926116) (lf 33538124849165) (lf 33538124849165)) (lf 16980386013) (lf 3326245) (lf 7822320290746845429784)) (node (node (lf 34638710399003) (lf 9003074050948594499626) (lf 34638710399003) (lf 34638710399003)) (lf 15503777959) (lf 3342703) (lf 1144026463994478636))) (node (node (node (lf 9887797121270128132100) (lf 7674611221371986198536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 5302231115) (lf 8523800631) (lf 100065759117336)) (node (node (lf 999903581552459926) (lf 1062950674377408524) (lf 999903581552459926) (lf 999903581552459926)) (lf 1777863) (lf 9445881518900173848766) (lf 116561655005256)) (node (node (lf 11289920815357025861650) (lf 8781713118765142343716) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1843297) (lf 3178821) (lf 954849988058644510)) (node (node (lf 1564735) (lf 8707718987882426777656) (lf 1564735) (lf 1564735)) (lf 16040943787) (lf 3441021) (lf 1135043453861691438))))) (node (node (node (node (node (lf 1106053) (lf 9298077847537477845046) (lf 1106053) (lf 1106053)) (node (lf 69823216705567) (lf 8707800052675719594040) (lf 69823216705567) (lf 69823216705567)) (lf 68726792429645) (lf 3441023)) (node (node (lf 9961593105863866925062) (lf 8707691939896383438856) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 44535388921925) (lf 17114783987) (lf 116558433779736)) (node (node (lf 319523) (lf 114354578489356) (lf 319523) (lf 319523)) (lf 2023623) (lf 70926889590881) (lf 113263388508236)) (node (node (lf 12013838485) (lf 765703200144965670) (lf 12013838485) (lf 12013838485)) (lf 1153045214564942040) (lf 3342661) (lf 9297978755151535980574))) (node (node (node (lf 2483134469) (lf 116009482878988) (lf 2483134469) (lf 2483134469)) (node (lf 2105535) (lf 1153035862406725692) (lf 2105535) (lf 2105535)) (lf 17114718443) (lf 14228676692)) (node (node (lf 1220741) (lf 8560226073697495678984) (lf 1220741) (lf 1220741)) (lf 1062970472298815684) (lf 9445854497302812360888) (lf 360488)) (node (node (lf 126455045701766) (lf 8707601871202370748430) (lf 126455045701766) (lf 126455045701766)) (lf 16711950553) (lf 2105569) (lf 139653010145376)) (node (node (lf 93696104730989123407757334) (lf 8560226090190170095654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315726437) (lf 3424599) (lf 139646432821288))) (node (node (node (lf 10134560903) (lf 1153025966802100286) (lf 10134560903) (lf 10134560903)) (node (lf 8412670172895966150788) (lf 9445795923012080205892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908945) (lf 123156241842216)) (node (node (lf 84122774184073) (lf 747687700647411724) (lf 84122774184073) (lf 84122774184073)) (lf 114912858317001) (lf 16846250171) (lf 13825065004)) (node (node (lf 102266058326154) (lf 1044916484390223892) (lf 102266058326154) (lf 102266058326154)) (lf 1663131) (lf 3277077) (lf 927825091356885016)) (node (node (lf 12416639129) (lf 1044928579018129450) (lf 12416639129) (lf 12416639129)) (lf 15369543845) (lf 3211625) (lf 900819985864507436))) (node (node (node (lf 1006739467) (lf 6272631650169745866760) (lf 1006739467) (lf 1006739467)) (lf 114912455598217) (lf 16712114419) (lf 1008922877850550356)) (node (node (lf 14765211796) (lf 828755793682972684) (lf 14765211796) (lf 14765211796)) (lf 102762974726248130400632852) (lf 1153060609204256988) (lf 116560447045686)) (node (node (lf 25841409253391) (lf 9445561718239270469668) (lf 25841409253391) (lf 25841409253391)) (lf 16980353229) (lf 3162411) (lf 8265096191712208519192)) (node (node (lf 138001528610987) (lf 1062947375842558002) (lf 138001528610987) (lf 138001528610987)) (lf 13282128667113555558440) (lf 3309941) (lf 1116992771199516718)))) (node (node (node (node (lf 1138823) (lf 8265096210403906191418) (lf 1138823) (lf 1138823)) (node (lf 69823216607263) (lf 9445795916415010439224) (lf 69823216607263) (lf 69823216607263)) (lf 13429720636300764741676) (lf 10940039198)) (node (node (lf 113259295359110) (lf 882780298319200264) (lf 113259295359110) (lf 113259295359110)) (lf 59928820162629) (lf 70926621139061) (lf 139648178307096)) (node (node (lf 1368227) (lf 140746078781452) (lf 1368227) (lf 1368227)) (lf 1777753) (lf 17249067257) (lf 138552156323916)) (node (node (lf 16443187365) (lf 828753594928267302) (lf 16443187365) (lf 16443187365)) (lf 1892581) (lf 3457353) (lf 7822257243650597011486))) (node (node (node (lf 4630814725) (lf 129757338238988) (lf 4630814725) (lf 4630814725)) (node (lf 1614019) (lf 1153049056546455612) (lf 1614019) (lf 1614019)) (lf 17114718415) (lf 15033983072)) (node (node (lf 3691192343) (lf 9445669789237164769288) (lf 3691192343) (lf 3691192343)) (lf 100948774286038799349235726) (lf 2056315) (lf 13690830888)) (node (node (lf 57727112241189) (lf 8560054940210190172174) (lf 57727112241189) (lf 57727112241189)) (lf 16711884953) (lf 3252619) (lf 711652306961285144)) (node (node (lf 7010591510958326464662) (lf 9003074048749571244070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315693637) (lf 3440987) (lf 1008908577555300392))) (node (node (node (lf 11208351879) (lf 828737101985054728) (lf 11208351879) (lf 11208351879)) (node (lf 15503843527) (lf 9445831971600308535400) (lf 15503843527) (lf 15503843527)) (lf 7852679219) (lf 136350381572140)) (node (node (lf 972878684850667656) (lf 855774093314916364) (lf 972878684850667656) (lf 972878684850667656)) (lf 14027432137) (lf 70926889558077) (lf 16912449580)) (node (node (lf 1053944578863022218) (lf 747687702123823140) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 6510321741) (lf 3293467) (lf 1143997876691894296)) (node (node (lf 1515673) (lf 1153014971685634090) (lf 1515673) (lf 1515673)) (lf 7047274535) (lf 3178861) (lf 1008906378532012076))) (node (node (node (lf 10403045515) (lf 9445471630853560107016) (lf 10403045515) (lf 10403045515)) (lf 128107132035209) (lf 16712114405) (lf 1135030264486920288)) (node (node (lf 1802388) (lf 1044928579017981964) (lf 1802388) (lf 1802388)) (lf 9003002018649834406036) (lf 115457138711704186634747998) (lf 109963645616186)) (node (node (lf 61026049810447) (lf 1062939679261163556) (lf 61026049810447) (lf 61026049810447)) (lf 778319) (lf 3424567) (lf 86864505929758)) (node (node (lf 1126004372998013082) (lf 882806686598266936) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16712016101) (lf 3424633) (lf 1117004865827602478)))) (node (node (node (node (lf 1335435) (lf 8265060189303468556360) (lf 1335435) (lf 1335435)) (node (lf 12819292319) (lf 1098982770468175932) (lf 12819292319) (lf 12819292319)) (lf 16980484325) (lf 1597484)) (node (node (lf 1812127763) (lf 1071931485487333384) (lf 1812127763) (lf 1812127763)) (lf 100344827939109294114947140) (lf 66528306077753) (lf 100066161770526)) (node (node (lf 88255274378863047984037892) (lf 1062963868517138444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6510288969) (lf 17249050873) (lf 138552290541646)) (node (node (lf 134152768077988) (lf 882796790993616934) (lf 134152768077988) (lf 134152768077988)) (lf 1925351) (lf 3408207) (lf 9371864810638310735902))) (node (node (node (lf 13221666949) (lf 127550328823868) (lf 13221666949) (lf 13221666949)) (node (lf 46734412161093) (lf 1153052355081388092) (lf 46734412161093) (lf 46734412161093)) (lf 2105583) (lf 918841536568459288)) (node (node (lf 12282175639) (lf 9445795890026731372552) (lf 12282175639) (lf 12282175639)) (lf 8781650092566125297806) (lf 17114833147) (lf 16643981352)) (node (node (lf 31338833158153) (lf 936826793187835918) (lf 31338833158153) (lf 31338833158153)) (lf 1827037) (lf 3326217) (lf 8264852997332330070040)) (node (node (lf 9076653869361651826838) (lf 828755793951522858) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906709733) (lf 3408225) (lf 1008922871206674472))) (node (node (node (lf 40134926082057) (lf 1044909887320064008) (lf 40134926082057) (lf 40134926082057)) (lf 57729796874309) (lf 68727597867123) (lf 1008913531129298998)) (node (node (lf 1302683) (lf 1071946878649925644) (lf 1302683) (lf 1302683)) (lf 696403) (lf 114852675792889672658288700) (lf 13690830894)) (node (node (lf 33538124898317) (lf 765702100633337892) (lf 33538124898317) (lf 33538124898317)) (lf 8389369933) (lf 3178789) (lf 8264961083723387158552)) (node (node (lf 1531963) (lf 8707908131370195288106) (lf 1531963) (lf 1531963)) (lf 15638257831) (lf 3342701) (lf 927853678659469356))) (node (node (node (lf 13624500363) (lf 8707610875103090622472) (lf 13624500363) (lf 13624500363)) (lf 8560262142083443769480) (lf 9298276040563618513108) (lf 10200875032)) (node (node (lf 86441664369572064459407374) (lf 101159096745996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 103367511432038938879508502) (lf 9445881521099734106334) (lf 138550948364346)) (node (node (lf 61027123585039) (lf 8707800041680603316260) (lf 61027123585039) (lf 61027123585039)) (lf 1827023) (lf 3244349) (lf 900806791724892190)) (node (node (lf 1423205656064114732) (lf 1071957873766400056) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 7449960491) (lf 3219847) (lf 1117015860944044078)))) (node (node (node (node (lf 872488965) (lf 9298167929425630068808) (lf 872488965) (lf 872488965)) (node (lf 140200551866551) (lf 1062957271447273532) (lf 140200551866551) (lf 140200551866551)) (lf 1957999) (lf 13423370312)) (node (node (lf 10182981044251920580612) (lf 8707718961494147710984) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 990906280989769924) (lf 113643749955258445145505848) (lf 123155906297886)) (node (node (lf 88859811084653856798556166) (lf 1153051255569743884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8120901657) (lf 17249050849) (lf 138552693194836)) (node (node (lf 34638441930803) (lf 1071947978161750054) (lf 34638441930803) (lf 34638441930803)) (lf 1925283) (lf 3424597) (lf 100059182383144))) (node (node (node (lf 2617319431) (lf 140746078969916) (lf 2617319431) (lf 2617319431)) (node (lf 8412670172896167502018) (lf 9445795919713545322558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17248919761) (lf 89620801224734)) (node (node (lf 6715326495144419672198) (lf 78069352218636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 44535523156041) (lf 17114816755) (lf 12214255660)) (node (node (lf 32438747504683) (lf 9445615749340171108366) (lf 32438747504683) (lf 32438747504683)) (lf 1826971) (lf 3326221) (lf 1143997876691861528)) (node (node (lf 66524279136281) (lf 9002839863767970807850) (lf 66524279136281) (lf 66524279136281)) (lf 15906676933) (lf 3162467) (lf 1135043453861691432))) (node (node (node (lf 900803497552822404) (lf 6789041405042750504968) (lf 900803497552822404) (lf 900803497552822404)) (lf 99135754527527676485877828) (lf 13724936103172250681444) (lf 954875284275494988)) (node (node (lf 10671579283) (lf 855775192826560524) (lf 10671579283) (lf 10671579283)) (lf 1744981) (lf 1153060609606975724) (lf 16643981358)) (node (node (lf 59927477723173) (lf 8781415881189735350308) (lf 59927477723173) (lf 59927477723173)) (lf 1843421) (lf 3162407) (lf 8265042148516679974936)) (node (node (lf 33539064487979) (lf 9445795908718429044778) (lf 33539064487979) (lf 33539064487979)) (lf 1908841) (lf 3482023) (lf 1117009263874179116))) (node (node (node (lf 9887797121270128132100) (lf 8707628889501600137224) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 7181279307) (lf 16712130803) (lf 102264782405656)) (node (node (lf 999903581552459918) (lf 1098979471933243404) (lf 999903581552459918) (lf 999903581552459918)) (lf 2023641) (lf 2105473) (lf 123158724870216)) (node (node (lf 12550856883) (lf 9445795905419894161444) (lf 12550856883) (lf 12550856883)) (lf 8657838161) (lf 3195205) (lf 1116979577059901470)) (node (node (lf 34638576148511) (lf 9445588750832151019576) (lf 34638576148511) (lf 34638576148511)) (lf 16846250155) (lf 3506557) (lf 1144050653250650158))))) (node (node (node (node (node (lf 1138821) (lf 9298167919530025418806) (lf 1138821) (lf 1138821)) (node (lf 34638307647519) (lf 9445669815625443835960) (lf 34638307647519) (lf 34638307647519)) (lf 68726792233005) (lf 3473791)) (node (node (lf 113810124955787) (lf 8781478916191355863048) (lf 113810124955787) (lf 113810124955787)) (lf 59928820162635) (lf 17114783975) (lf 123155503644696)) (node (node (lf 352291) (lf 127550328635404) (lf 352291) (lf 352291)) (lf 1630359) (lf 17249067261) (lf 116561923440716)) (node (node (lf 16443138213) (lf 7010528451209908797478) (lf 16443138213) (lf 16443138213)) (lf 1153045214564942032) (lf 3293511) (lf 9371765731446508404766))) (node (node (node (lf 4630618117) (lf 122606552645644) (lf 4630618117) (lf 4630618117)) (node (lf 2105529) (lf 1062977062656868412) (lf 2105529) (lf 2105529)) (lf 16040943823) (lf 15033172003)) (node (node (lf 1745045) (lf 8707800026287440527368) (lf 1745045) (lf 1745045)) (lf 1695823) (lf 9445854497302812229816) (lf 376872)) (node (node (lf 1035927981061849222) (lf 6272640660667535507470) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15101272217) (lf 3162371) (lf 138555109113976)) (node (node (lf 101717107957927) (lf 8707800042780114944038) (lf 101717107957927) (lf 101717107957927)) (lf 7852597349) (lf 3473751) (lf 837769590141796392))) (node (node (node (lf 11208302727) (lf 738665108095467528) (lf 11208302727) (lf 11208302727)) (node (lf 5302198343) (lf 9445831951809099235396) (lf 5302198343) (lf 5302198343)) (lf 2105553) (lf 112161125400620)) (node (node (lf 101715094446217) (lf 765702099425329164) (lf 101715094446217) (lf 101715094446217)) (lf 14027448525) (lf 9372081034555501134010) (lf 14227767340)) (node (node (lf 128655344099490) (lf 1153002877057728532) (lf 128655344099490) (lf 128655344099490)) (lf 2056347) (lf 3293461) (lf 1008889885857513496)) (node (node (lf 12416639129) (lf 1062942977796046890) (lf 12416639129) (lf 12416639129)) (lf 1892455) (lf 3228009) (lf 918834384642424876))) (node (node (node (lf 1812045835) (lf 6789140484234552836104) (lf 1812045835) (lf 1812045835)) (lf 119310502109321) (lf 16980549875) (lf 1144030866671910996)) (node (node (lf 14765211796) (lf 93462515236876) (lf 14765211796) (lf 14765211796)) (lf 134704470204565) (lf 2089087) (lf 123157516910646)) (node (node (lf 61026049810471) (lf 855774093315112996) (lf 61026049810471) (lf 61026049810471)) (lf 1810637) (lf 3244331) (lf 9371900836136794882072)) (node (node (lf 855786745484361882) (lf 1153019369732145202) (lf 855786745484361882) (lf 855786745484361882)) (lf 108807751456828358694338600) (lf 3252619) (lf 1008908577555300398)))) (node (node (node (node (lf 1335431) (lf 9150593969139103825978) (lf 1335431) (lf 1335431)) (node (lf 12819325111) (lf 1044939574134423612) (lf 12819325111) (lf 12819325111)) (lf 110016824868412175078228012) (lf 13087522846)) (node (node (lf 113260302033034) (lf 936823494652952584) (lf 113260302033034) (lf 113260302033034)) (lf 44535388872717) (lf 70926621139049) (lf 10603528222)) (node (node (lf 1400995) (lf 1062953972912341004) (lf 1400995) (lf 1400995)) (lf 6510288981) (lf 17249067233) (lf 116562057658446)) (node (node (lf 16443187349) (lf 7674674288259443916838) (lf 16443187349) (lf 16443187349)) (lf 1925349) (lf 3375437) (lf 8264979101420431556638))) (node (node (node (lf 11074084997) (lf 122606552842276) (lf 11074084997) (lf 11074084997)) (node (lf 1630403) (lf 1071986461069115452) (lf 1630403) (lf 1630403)) (lf 16040960209) (lf 16644595832)) (node (node (lf 3691241495) (lf 9445777875628221857800) (lf 3691241495) (lf 3691241495)) (lf 100949364644899552838074382) (lf 8523849851) (lf 13825065000)) (node (node (lf 31338833174537) (lf 828740400788733966) (lf 31338833174537) (lf 31338833174537)) (lf 1007699) (lf 3318163) (lf 7379409281792660979736)) (node (node (lf 9076653869361651925158) (lf 9445831935316424818726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315693605) (lf 3490139) (lf 1008918473160097832))) (node (node (node (lf 13355835527) (lf 74770817318920) (lf 13355835527) (lf 13355835527)) (node (lf 13893165191) (lf 9445831973799331790956) (lf 13893165191) (lf 13893165191)) (lf 16846332147) (lf 136352529055788)) (node (node (lf 972878684850651272) (lf 936838887815544844) (lf 972878684850651272) (lf 972878684850651272)) (lf 15101206733) (lf 70926889492541) (lf 17046683692)) (node (node (lf 33538124898341) (lf 7674593222366639472676) (lf 33538124898341) (lf 33538124898341)) (lf 8389402717) (lf 3408159) (lf 837753097467314200)) (node (node (lf 2039993) (lf 8560145027595900534826) (lf 2039993) (lf 2039993)) (lf 7449927751) (lf 3195245) (lf 1135007169977434156))) (node (node (node (lf 11476787339) (lf 6789149491433807593480) (lf 11476787339) (lf 11476787339)) (lf 8560262142083443769540) (lf 16712114389) (lf 1144037463741677664)) (node (node (lf 1302559) (lf 1062942977795899404) (lf 1302559) (lf 1302559)) (lf 9003002017000365523092) (lf 115457138711704186634616894) (lf 112162668904506)) (node (node (lf 34637770711055) (lf 1071946878650122276) (lf 34637770711055) (lf 34637770711055)) (lf 1040479) (lf 3178809) (lf 819741997224230942)) (node (node (lf 1126002723126591642) (lf 936849882932019256) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16712016073) (lf 3449251) (lf 1135019264605519918)))) (node (node (node (node (lf 1597579) (lf 9150503904843137646664) (lf 1597579) (lf 1597579)) (node (lf 17114325175) (lf 1153025966801928252) (lf 17114325175) (lf 17114325175)) (lf 15906676941) (lf 1597486)) (node (node (lf 10134659219) (lf 1098953083654209544) (lf 10134659219) (lf 10134659219)) (lf 114912724082885) (lf 70926621024313) (lf 102265185058846)) (node (node (lf 10773348923200854310916) (lf 1153035862406725644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8120967257) (lf 17249050873) (lf 139651802185806)) (node (node (lf 134152768077972) (lf 936839987327369254) (lf 134152768077972) (lf 134152768077972)) (lf 1892547) (lf 3457359) (lf 9371900839435329765406))) (node (node (node (lf 13221798021) (lf 129749620514876) (lf 13221798021) (lf 13221798021)) (node (lf 97926681079912863791333380) (lf 1153055653616320572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958097) (lf 1008895936929988632)) (node (node (lf 10671546515) (lf 9445831918823750402056) (lf 10671546515) (lf 10671546515)) (lf 8781650092566125265038) (lf 16980599027) (lf 16912449576)) (node (node (lf 57728185999397) (lf 1044913185855340558) (lf 57728185999397) (lf 57728185999397)) (lf 1810635) (lf 3178765) (lf 837753097467265048)) (node (node (lf 1515577) (lf 7010591503803715354666) (lf 1515577) (lf 1515577)) (lf 15638241477) (lf 3440993) (lf 1117015860944044072))) (node (node (node (lf 9740205152082650513412) (lf 1062924286097981448) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 44535120437257) (lf 66528306159701) (lf 1135014320695902262)) (node (node (lf 1269907) (lf 1153011673150554124) (lf 1269907) (lf 1269907)) (lf 1745107) (lf 114852565098911132447113276) (lf 13825065006)) (node (node (lf 59927477723179) (lf 7674611236765148987428) (lf 59927477723179) (lf 59927477723179)) (lf 15101305045) (lf 3227941) (lf 8264979098121896673304)) (node (node (lf 34638710399027) (lf 8781695107665167712298) (lf 34638710399027) (lf 34638710399027)) (lf 16040911015) (lf 3162479) (lf 954875276826345516))) (node (node (node (lf 1206988890263601156) (lf 6789167505832317108232) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 8560262142083443753096) (lf 8523817079) (lf 10200907800)) (node (node (lf 105014032031887) (lf 882806686598234124) (lf 105014032031887) (lf 105014032031887)) (lf 1777875) (lf 9445881521099733975230) (lf 112163608428616)) (node (node (lf 11289668611578869858322) (lf 8707908128071660404772) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 2089183) (lf 3326269) (lf 918821190502809630)) (node (node (lf 173731159187514) (lf 1098979471933276216) (lf 173731159187514) (lf 173731159187514)) (lf 16040960235) (lf 3391869) (lf 1135030259721961518)))) (node (node (node (node (lf 2483101701) (lf 9298276029010826690656) (lf 2483101701) (lf 2483101701)) (node (lf 140200551866527) (lf 1153029265336860732) (lf 140200551866527) (lf 140200551866527)) (lf 69826438094895) (lf 13691805772)) (node (node (lf 1243039678052057092) (lf 7674728314962298044424) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1062963875027697860) (lf 136905775554793) (lf 136350046027806)) (node (node (lf 88859811120682653817520134) (lf 1153055653616320524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15101272277) (lf 17249018081) (lf 139652204838996)) (node (node (lf 31339772796967) (lf 1098969576328626214) (lf 31339772796967) (lf 31339772796967)) (lf 1990851) (lf 3490133) (lf 123151745138728))) (node (node (node (lf 2617368583) (lf 140751649374268) (lf 2617368583) (lf 2617368583)) (node (lf 7822338331541218279556) (lf 9445669822222513602628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2105581) (lf 107212987269150)) (node (node (lf 3825410069) (lf 855761998686830604) (lf 3825410069) (lf 3825410069)) (lf 53331750412365) (lf 17114816747) (lf 12482723884)) (node (node (lf 90067113590792198824411146) (lf 9445795893325266255886) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 2056403) (lf 3326223) (lf 819738698689380376)) (node (node (lf 66524279021593) (lf 9445561721537805353002) (lf 66524279021593) (lf 66524279021593)) (lf 15906676901) (lf 3195235) (lf 1144050653250650152))) (node (node (node (lf 109961364447366) (lf 639585917903945736) (lf 109961364447366) (lf 109961364447366)) (lf 99135754527527676485877768) (lf 13724918087124272316500) (lf 1117004870861127756)) (node (node (lf 10671579275) (lf 936839987327189004) (lf 10671579275) (lf 10671579275)) (lf 64327135043605) (lf 1153060609606975708) (lf 16912449582)) (node (node (lf 59926403915789) (lf 9445498667844487168036) (lf 59926403915789) (lf 59926403915789)) (lf 14832804045) (lf 3211559) (lf 9371846792941266337816)) (node (node (lf 34638576115755) (lf 9003083058147849257002) (lf 34638576115755) (lf 34638576115755)) (lf 66527500509225) (lf 3178869) (lf 1135030259721961516))) (node (node (node (lf 1207006484530044932) (lf 7674647250169005228040) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 13893214411) (lf 17114800375) (lf 109961363914776)) (node (node (lf 999903581552427150) (lf 1153022668266995724) (lf 999903581552427150) (lf 999903581552427150)) (lf 1777815) (lf 70927023841401) (lf 136352864600136)) (node (node (lf 8929061901273685835922) (lf 9445831934216913190948) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 106390194929471084095537232) (lf 3227973) (lf 900806791724908574)) (node (node (lf 69823216705591) (lf 8707746009480191049784) (lf 69823216705591) (lf 69823216705591)) (lf 15772246187) (lf 3359103) (lf 1144052852273938478))))))
set_option maxRecDepth 524288 in
private def p15256 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17e42a44527898211fc1bb850d042613da26ec47f06ee0fa41d084bf084a13d226cc0b5019512ae2dd8552894b16e42dd85f088c712bc26a445f81be03ea08ac02d022911761ed83d90615112e260848909ed0e761ce8395008e0492207c07306910f9e1fc8146874f0d9c14e406b87ea05b4035814087130f543bb41ab822206ac09142a580de0522122c36909bd08ee2d88582822f040c08b423980d201f20fac22b05be08e20cfc06500ed0676012819b82060eac08b4187806a298a0bcc4a505fa12aa0bbc5e70b8d053611583b105be08ea0a1c343054104fe26e833909c90426116824480730fcc0838069052600e2049c121024600341ca814c807315440a0401b8a621752009c5f30ab9000e29685608003042c000821f10f6006c44d80030232001409081ab10fe004c0ee888e8027000410f887b0036226c08580030232001409283d711520fd409081ab10fe214c034819b021207d443180130ad6223c29681550ace050a00dc0010212067c09f400383ea218c1e188ab00021f0c1dc827102f2006c44188a5092a0e8c1c6821f10f6042444f802b0456042c091812500720134430806b030e067444d81ab10fe024c226800308be05dc2934187833607d443183c3115600043e183b904e205e400d8883114a12541d18109027e226c0d58186843f042c0fb8119071a0e3c15241098216041c084887b10fe07dc08c838d071e048c0be814683ef00140038125072a05220cfc10b03aa067443d8147028a0e3c0cf419d83b2223a0c3c87f089a004c22f856902ef17cc2ef413f83ea218c3e1889f027e22ac16f83b10036220c44787d714ee07dc2ba852d0bc6118c24a843b114904fe0fa88630036220c08583c30232001c0c3885310fe223c04981d7033a05dc2b485290ae207cc0b08155114e21ec011c3f902910006000888e8027024c0bb40018026008c43d8001115604fc00088ab07860706085819f800e046209fc10b028a29940c380db03d5008e009889b10e604140b181d910a601a40aa81f3027e15942b84013800222ac009888f114e008c43d815707e621cc08281f510c6006c441818710fe024c0cf81dd02ee15ac29685670c8e050a011c0011156004c44783c310e6042c08c88a70216001c01b814910a6227c14f83fb0526058410f88a88027223c00088ab078621cc00d888302162084411843b087e22944568131092e004c43d83f9028e05240f181e500ea0d2426c83670835004e00088ab10e604140fa88630036220c0c3887f0126067c0ee8177038215a42f9856e800321cc0fa886308a600044478013114a1f0c44f82df08761f5a009c88f00261344266879b114d004e00d8883092a0e9c0fa886302620f3400983e704a205e423185e50a5e151c01141f9845a00dc1e282408047006c0fa886310a6008c52980a082f30b7416f889f023f08b401b83c50485004e00d8883092a0e9c0bc887f03ea218c08585c50a5615cc2e785e108c6117416e82df0712112c44f822d006e0f141228283111e004c453840f02c2214a009c88f0336214c0fb81f903aa05540bf887b00260fe40a5400190e607d4431801b11061f0c44f83b100560b7c53c88a5092a0f340988001013b157429485c307c500064418131079a0414431811f00020f8c2e2852b0a86294c04e4a7983ea218c3e1889f05be29e23ebc853113e2084453829f052605843eb836305dd15962f9856494f3223c429889f08a610ec22188a7053e134414981610fb21f5c1b184e482f304140fa88630036220c049844d033e05e42b485290bbe1f0c44f83b105be117c24a8493114a110c45641f5821600cc0fa88a7077e046253bc4cd0f3710fc45641f590a607d443d8033111e05843e184010216227c14f82930232006c441810b071a0e3c1dc88a50f3604c443982a5824a00340a441f580d205640fa888e836b0bfc0da429f854a0cdc14f457f81ae03aa2a0c5d30a7716c429d446186c60bb20fac3f3020e06140c8887f1156077426881430aca14a42b881f482f714e404fc5e70afd006e08587c3113e1184003801b0066218c0c0818d10fe22ac44781090126113416f809f0a8214a42b4817b03aa07740a2887a88c31f0c44f810b0232062c0c0818d071e0e8c1df886310fe22ac44788a701260b7c084844d09a211842ef85290ad205ec0ea81dd028e21ea3e1c10b006e0f1408c464780d2214a10fc7c30c8e059c0b9887b10c2087c0378144843f0fec45487c3043e21cc0b8889b14ee083c3e34a7782361e6a3eac5d10aaf179c2ab421f87f60ffc3e1821f072a191c3bbc04d0249087e454882310c20ad40ba87d51136107c04187db043e1dda014c3af0052045a53ac3ff00ea052a2a8c40d0aca17cc2e6409185ea15442f785a4811f023c006809094e700f41e6811c94e30be417b80d914df01d41a44a6d88560e822c6c5dd0b1929ae192851f070929a606a80f894bb0dd452e4a6783c205fc1cc814c94cb0ff40a444c3898a130c1d0427781be006208fc3cd023d09c613b82fb04e1298e11682e70782091206bc0d701b20062530c5b514bf17e42cd4a5d84960ada52dc4c109f1296613f829a83d3072c19680cc819f05140a480db07fa0ffc1a440c9819e0bfc06441e783d20d1c0f34a5781c203ea52ac31d037a126a529c863017e220a528c1030229) (q (ReplayFast.packedGroup 6 0xac2566c459093517960e485e4959711ac0bc4ac9871615ea563c4b304060dba430c13f087605e22c1c4e50b0613d2243c03102110fde55f83690a1212d427083bb06ee036c1098a5b03da21841fb810f0606121c1188348958b14842b34ac3885a0ac2560c235143106c617f82fd041e06c22c5c20f01b612ec2c54abf8a1212d41224abd81b62af22d5c5ab047608da2bfc0070afd2af60be84c103d52aee2c2855a95730c9c55bc35d07092ad612582b089cb10542724ab3868a0a822edc2470bb529661638a589563142c23f84a8955f11fc27a4a6d88f629b2556c0b114d1033605880cc955722ac17240e5814e0392175c0a705d5167e2cf84d295530c2407d408181020ace16482b2954f0d0c1514aa5898213da2c6c30509510bd6018829e84bf0bd42c6825e95470a0421382b09543131415245518aa221fc52a45318a620b8253fc1bd14fd0ace12582b294ef29dc25c84de953f00c411f4a9d895e134a530ca6105c115fe1b3857e8bbb177415545a78b4e182254dc0a708e914be12e852f05292a6605b801894e711dc536c4af06dd29ae13f82b087070c941ae838294cf036c07346018696141422c837f14c20b922fcc5a10b3117d6259836e849309242d545f3891213da2f7c45914a917b625a84f48bb709ec15545d982fa06b2185c5590a7601fa024c0490615175e1dd83bd09460c1413745cf852a0aac2c9858e8b970fdc53644db8a2a136a067c10f019d170623d8a6a89bb142c26e403982b200e22dfc11114cd04561d9811487cf04341f34093821e024a2ddc10f07cd13be0998a7283ef043c0fb4029820600a208ec105023905060838140846f08ac11b42ad86da0ab2172c2d505c90b8616a82e086ff0dac1bf436f86de13ba07ac37101e913c61b784f089db0dbc27644f386de13ca157c36d055d0aae1b682aa8b4f16ec2d345a98bea16a22bec5f50af916f62fa85ce8b0f17bc2c345b18bde17b22d1c5f90b45169630085a48af315e42ed45af8af2172a2c2c5790b0909262d8824881a716c406945338b6214ca2a2c5d90a890e2e2f9838a8b5b17cc2eb438b8b7a0e2a2d5c5c1071516a62df838a866716b419945a78b5e0cca2d2c5a90665168e2d5833285eb169c17a45878b4a0bd22a6c5a305e909262c3824881a715340694a97816203ea52ac47914a92a061968a8088bf0de422f482386e6208a0a6c02b029901ae083806a854b043c1524777821a1dda534c37914d1296e1bb8a5a847b08b411e4243845a090a08cc10b0231049e0868126828b043c0a2438786e60e1a1c1c373070504960868124824704340914121821a0482177c2d705dd0bae16b82ea847f08b411f4241845a0902159c3750565051e08781468297043c0a54149821e052215ac37505690ac61ba82b0856f0dd415b42b986ea0ae227ac37709e913e61bb84f882ff04440bf41e9816a07a207fc37901fd03e61bc80f881f70de407d44f786ee13da27dc37709f5298e10b8a62871304341c44a75821e29d254ac35d0701151e27e854685a30d741b9832305a20e0a549c03100b1136e1b4846b09b605e2176c32106c60b5c05382ec95230ce4073446f86ce15a2176c46f05d92a3e06a80e481fb0de407e4a8d90fe126a2f1c0d50bc52a2e23884e509c117f623385828bc70d8c07444e58822121a238c41508e21392130c2610615167e2cf85fc8b230dcc2f1452f8a5e1642544c11b134112e625c84b707412a1e02a86c0950b12742f485ff8c020dbc2ff84ee90430dcc4104a8389660dbc0ff847b09dd2a0624181cb095129fe23c849c85c70b54171438586e60e1253ec10b0329065e0ca8a7d032d112e1bb844a90db04ec4364a7d806604622cfc5bb0b3d29ee1b983270709164e30085928047043c0114a6b841229aa53cc2ff0612129a53bc48107d2128a52bc37914ad29ae08d81a494bb0b2452e45f7893606be0d785f6915722ac24d41af8bf217aa0d6c1ad061206ba532c5110451298e244886186ee14244304a5386720cec0f548ad85aa1164172421b86f2086a225c21d0895179e05a81c50bcd22ae52f85ea91530b5411a82e0914f0d7407448a5895e154244fc369014603b244dc3690ad121fe2b085e88b4318042d082f4890f121424383a090f70d742b4446185ae11821c0c37305a20c8c1c048738146218e1b480e68bbb181c2cbc5dd0b2d218625a84f690a7073406448238a3a20861ad83848faf03542b742db85b60d223cdc0d701d1191e1b480e88bcf028c06544db87d2136c25b84de8a8f0dcc19285468bcb120c25345e386b20b3c1c044db87da0e8420884b909b517861bc821114ad15b62f7856c8a9717bc2a5447d890211f41d045df86d212ec26f45d586ee086427b834701f512fe25f84bd074116e616b82ec85d30b5c17440618b7616e202fc05f000a018226ec3ed09b9171e232846d0741170e0be81e68b3b073c114459b86d213822c5c17d03d5160e2128429074115ce19680ca8adf0de410a80bb01f515ae0e4832d09b115a606a80e88acf0ca41f784a88a5714ac2cd45618c0217fa0d8c17d036115761b2841909c1154e05180e68aa30dbc23d820b09dd15261b9835d14d5151e1ae83848a8717e42fb44d58b3a13542f785fa8a63166c297c5f90b1514b62f7859c8437086c05d8a568a5717e430145298b36) (ReplayFast.packedGroup 6 0x2034178852b115929965328205041a1f9a532c81304021fe22fec5fd09e929861b18348947b06fc51e49fd8fa206fc53187b8937f04f44da47d1842e144424489fd09f627e457e8431137e28340ec81570fa128f610b8511091213ec3cf87ad0d4a10c4100840714790bbe1b182ee94870b0c33f45f18426296a2c1c5e90be215840308afb057e19f4306860f0d421a64541851b06d2160c3514a078ac219f454188289403298c34540bf817e0b924f4c1c30f0a1a8a4f2c2030bfd06d617e81b493b71444109822893a323fc4ea479186de0bc425987908cf708a428d86910cf61a822fac317069a0dfc2d9856113a219f410285f493a320a43c2c21714c919ee22c84071539190e080867a8c83084c5524583885a12d454584f488cf144432086430f0a0da455f84b508e2119c2c184e08bbf146c2ef49b385fa2a922f3c32b0bcd214e05188528513150c52f83550626116417082890a61134e161823514c20dfa144c28909a5064e08581928ea726cc11f45b988a611642dc8752938f0014003808a835f06bc26949b3814a038a0eec9b313a227a40ee8a109367276c4e381d71365276e0ef81d913c923fe4dc849513b5164e11a83df1485162650088ff051e281a298c2d506a2168a12ec53104b90b9e18982e688a306640c9845102fd154e06d855281cb0d8c06d80e481e30dc413d824704ba16242c985a101e20ab22dcc35d063e029c2dc409786a22b7200cc0b9012e00622cbc15f0b2d177623b85dc81bb0c5c06e41438a32050a2ebc3b50bad167e18e8a7e84870d2c2cf40bd8782090a022c0450179087618e8af28363070c0d84115843a2af2081c10302292d5605885e096a70c9c411436f88ee0dba455c45911560b822fbc4770bee118a2e7c27b0b9d0bae116836305d52d464f988f5052627b228bc51708d604fa26ac36910fd0b96187835308b2141426a82e4969f2d1431f4b4d8c06150c2694b4b91de12925a4c1d308fe14340624b47898e0d22173c45905cd2d1628d889f16892d0e5a1862c968b0da45a18b3906d213843168441070d2d0e080860a96830d1c270495796721382475c95711d52cee28b8b3a8227044c252815d11dd2cfe0f18348967b0da411882d901b612ec1a4429b858e08b4118829a95830af45604ac3846208bc5614b3b88d60da426f8b39868e03a259bc50b155d167e187837e85cf0d4c2cf82e484870b9c1214b358d8a020c35d4601862e1802599c06f16630fec0a4482f820219da2e5c31d0b9629fa416c1f115fd20a6080868c824b0f541dc8119000a0492413c145028e001c59547c1905e20a4413815d10591dce3b987c0965f044408781ee89df04142774b2d872a0522595c38f02312c761ea812290770ee4419c02f023120be417815f02b620ea417c82f02c220ca08bcb1d022d00e61d6803896530fcc0a043d787ae048a593c04d02412c961f8840c964713fc3fa4b21808e049258fc04702411ef602387b787aa04923b9c7730a0213fc3db47738f7a140c3dc476f8ede1dcc10387aa8edf0834104876e8f7f1edc28087be963b2bb403b4b1b87ae049258cc25b07c92c5e1e483e4962b00fc0b98b1387a20472588c11d07ca16bc2b14b0f8d1e2c3635981010ce90cf605180e2866b0cf419a80e8818b0cb425440bd818a02f257cc027046e05ec03c4a73803e2942303c3f90549165e1d7842b0faa1032278c3c907562be4215c02514a10ede20f84f085d30c841b0846905d10936215824d05610bc627f8a7285570c541a7837e84d3181c304859700c20aac178837e848300c41db826904812c261de83c1027d255e4ab896902a224124abc155029e233a475c9c311d6056c4ab495b833202640bf44a592b612944738153119512960ac84a492b724244b68151138d23be477815502b6256a477c8ef029e234a2cdc509096a2c242cd4b0b82361a92487cb0b161a27440aa890e961b055c0b088e8961728444e0815912012c2628484b5086213e2583c9c102a22402582c8f5092e2432581cb0303be075c4e24b03941e07744e74b01921a05444e64aff8de619f633e81010d2d12960af8954893b129424e4afd87f6051a1abc357063e0e12550c0e103d6079c55080fc8beb11dc2fa4afb869a0dfa044c089010e006243fc0db01d107b619c833b03d9177627f84af093621fc2764277841203b620f824704f6177427940b7816e03fc07e80b904ed038e071833b01d92be61f28af78b5e156a572c0e101f9037623b8ae4816f037405b80fa95772aec11b4af5816e1782547c369151d14ce1f280570a66172254cc0b915312bce189831b0eb52bc62898aa9070a175617e82ff0ba92aa619d833904322aa4577c21909ed2b461ac8ad084bf0db4123825e8aa312bc2a84aed8aae14e205ec09701792ba618b8ae895d700d40844ae986260c743b24ae786a20b92572c50315c117fe2ff837e95c711dc23c86ea95c30d2c5554adf86a22aaa56ec23505c52a362578a8d06dd2b6e24d84a5894a0dfa56cc6890d3e04043904ad785960e1a56ac36701d12b4e189845906a62aaa568c2cf070d2a461a38a908b9721fc541448787de073c5628179060a11b413a848704dd006e00d840c82870d6c16784190286157225bc4df027e0d0c25b85ca959f07242418ac48bff17fc2d9429b86ca106414d45cb8b96))) (q (q (ReplayFast.packedGroup 6 0x2b5a1b7ca6f019d0bce25a83690a0e1384122c4e5048903be05380ee848b12d41b4850708e217f412240ef88e61182073c39f073608c45a34041867a0102040c0430115010604080dd00820dfc34582830a3a208c19180ef06ba0e1c1868ad70882111409f84e108a612b41a384b50976039c179809b08ee063c11481fb079e0dbc301860514be16c4573849907be1d6a1bfc38510461474191805f050603bc1ae8387063a2b5c220813f09c2114c1a384b50976039c1e3809b08ee0f2c0df8adf06fd0e161ae852505a20e1c02f84450d6e0e1438043cf86e21cec39b87390e7a0b541a883ce87ef10bc27a43cf81a212cc13d85a706dd0dfe378837f0df50f2e05586b105aa0dc435586af0d5209ec12380d1096614c42a643c78d721c7c381823500aa228a1c2c3df00aa22ba1bfc3df06fd03be584823c808303bc020437f88ee12cc1028a8486d7063c071433392b60652028c1210246014422e42e781b2052a171c3f902950abe28484e084f3144c10989b3070906c60c181ee830f0d7443f40818102038a06ec0a701c50206077808106ba14941c282fd05a2029c02f80dd0c82061c22c868504f20b9a0c3c0ef010214941ae838505fa037432082d1014e06c40db818701360a0c51b87530386291c13c8ad3046a11e437140dd81de02041ae852505a2029c0d881b701360b8c0e1887f08b2017c15780dd0b710abe15782e78df61ac402a889885c706dc04d81c315c62b4c342871f0aa21b92157cae315a609e636381f10de106c60c380ef01020d742928ad7070e110422282e70362125451684d1149506c6077808f149e0b8c4a0418781de02040c381a58a260d741c282fd070e10dc59c84f4830f122c26480a7031e06441258283030e114c077808106ba026c1aa852505a22b5c1c383850452110422281fb055e07540d882e704f20bcc0d284070d4a06ec39f42f38ece1cf42c9875e84f306f40df87a904f21eaa173c0ef011e283449982e3880e2cd2157c0ef011e0a0c0c38147055e2cd449f88c3052624f2157c40716950a2622784c6850b010c02c41a5895e069213ec513042e17ca125c38f073211d2124c1ed14cd076e24484fa834b2d34178411583e21d5a06ec27d08f2087424d85e90ac22294346408181c6010434e86730102026c08a81bd034a1a842ef83f708a61a8c06e81da834b0c5c23c834d0d2e1a84306860f0a360da42c18a5508a62afc09f84df0d4610542568343097207fc2ff82bb057e093434c4115822a1a842c58694822b04543508695014e0a0c1b4851b08e22bac04d81c30a3611dc18b834d045207ec0d2837f0bfe16d425684b314be137c3c6845315cd069615d868f037e162208ac9e908ce1e1a040c0810ce611e404d81bd15a6076a040c081022a1a5418b834d0136083c05381c30d3622b429685fb0cf5045635181150d2902060408697095e132418b834d06d6026c0d281db814e1a6a0d2c8ad05ca092c2cc81db0ac21e42040c6a30d2a070c3c2404181c6020402081010492069426a868a834b038c04080410492026c0808317069a0dc4053868b0d0a0b540d28a07105216642d982e315f619f414280d10966169c54141a582020c5c23c8abf08a606945704287857e2bea13ec4590d09092604d810108f2029c3428ad3034b06ec33a40418d0e038c0408287008213543914041810206f418e80e3050e02bc23c83710136029c173872504160a2416a835115560abc22b845b15fe2d0c229851b06d211c4313862b0c5203442598a83048a180c30284b914be14c42b68587078e2b7413d827d034a010412442e7837a0c7423c87230e322afc1a8845315550abe23c81bd06a20c74555845b08ae0b5410580af06e219ac334881101a212cc54186030c0a297c29885b10ada161c56e827b04fa167c0d2804107960922144c20b037a0c740578479101a2a0c30285b10a9615b43da859f018604cc0d242878d0e11e404d81bd15a6029c38c408181020a1c321424b862e0d34125428781c60204143820f01b605f452980e8850f040414381c31402026c41480a708ee0c5c1a683710cfa19e434280d109662b1c2fa860314be14c414282e2850f070c080809b014e1e1414384af0cfa1a1417281f10ced0a1e18b834d06e21d643b380d10962092e16a8601115a0b9c143852d066502061b880e301021d54125876b0a22045410b848914c61d5c27d84f70ed203443a8841d085a12b41aa82010ec6211413d80830b46153c2ca80f505e60aba125c09b04961d5c06d820f014e05f42c5876503d61da425682e7080e1d1a125c6370c720dc404d80d1040a12cc1b7860314be029c574876506a20a242988ae715ba1da413d84530eba146c1b484710ec60b2412584b68103038c04083cf022a1b9a1e7c0e301020f3c373858b0e450f3e07180a70102075404d87250e3209e6257847706aa02ac18e837105aa11644568ad305ce166452f852d037e101420384030ac216842f585fb05e213b41e7849908c608340f985750ae205dc2d683e5048e108a040c52b01021b9c0e189fc8103026c0538aff14ca0344055831d06e21c94259836f0e32180c304835114be14c42558add04f209ec07a86fd01021c42295c52b0dce070c51e87d08a57029c04d8a6506aa0c741b8852b01a212c439282f10c060a2438c452b9026) (ReplayFast.packedGroup 6 0x1b3c28086cc868f02b41ba423d8d9213f405781e909821b3c28186ca83d30d1c0f484c7047a12fe4178690868f227c0f4c3470d99008601081e8847b0d1c11e87de88d3086411443478d920d1c28286ca868f13f41a38469097e08642198518897f18f431f832288d311fc05784fd095217543484347868e0cf44174347815e13f41a381790c961924191434788d213f42148aaf068e0ce407444bd910e21dc0b6885c88d3192c32484fd08da12fc55784250b8d0d8613b88708223028c08842f388fe12f4062423f86ee0f5c028833f155d00d601a823e81e30ba42348361161229da057c1cf015e1b2436585030d9e02bc0788529098e2d3a078c0f10446166a078c0f10a0a1b32078c4fd01e21934179452d8ad20882078c4db0efa02bc08081cd01e114a632586510a0a193a07fc0ff01fa0c241a38aee872f048c5938121072e001405b438185922ad2078c7470e9614143a440af838613f41ae838705762adc186838115720d5c26f84c90ad21af435280f10fba1f4c3bd8479015d03c635282d50d9611e40788741015e1cb2078c4790d4a02b454380f10d8211e435280af87be02ba078c7750ef20f7c12f40af8d4a02bc06882d50a521d0c07887448a530b5402a825f0d89030e29480c284fb0ce413e452386ba0e1a11ec64b0c920bca07bc251047a2b02036c0f700da07d6127808e810b0f441548085084615e429f402b805607d2050c14d00560b7c0504517825a0f3401f8b1089e714d42d783e4813b0f3404e44dd851e1bda25bc3990835028625b80a089af116423b8a8c84d30d3415f8268897308944e644b58406107c25984f284eb0ca413a448786ce118415140f586d203d2235c1ed10fd112e35c8203041a08243b887d70f4d10e60b884eb0f4907a61d481e8823b04a409b8135124e24b43de885a813b027408e43d3946a27340b389a083bf1ca4280872082f705ec03e40b384b22be2024c0b30091045e032815f075e045a0d1c1df02c6068c3f043c788960cc457e84f4876f27e44b8812913410c8e21984bc855f05540a788d082ff00240bf42ad855a125c2498a2a855b28dc24a8a2c84ef04d4097894c81f721a443c8151109d03861d7815f0855034619e80e10e32061c06840e181a21a14312862302021a6c10880e30033038407d83fd014a0064074806f03d90926107859c840b08441144143814a0922068c3b70e32034438e8823076e1c64068871d06b611ac27e86f106461bec102869b098e121c1c3871f0dca0aec25983c702861c3c38382770db108161db871901a21c741ad846b09fa0e1c15682050e0d0ab6068852d0e3908161db871906460bf4311862501a21c741e9871b16a60d6c378820505961c3a102c68501561bec18e81930e3e11dc10280910db1064e25a8193055d034623584fd0d8e0edc38c86f1096207c425c871b09fe1c7c578869b06e203441ae82d115a22b5c1c386fb0e0e1c3c15d840706aa09ec15685950a86168c26b8837092210e441a42ad84f6091c15680830db112e61db84b888d70edc38c84dd0a921c6a1e9c3250a46073c1ad851708d60ed41e944dd876e1c6426e869b00821c1c26fc52515a113761db887b0e310ede1db871f0a220cf434281010d36136e5548568876f189431183b70a02140c38e871b039e136a1dbc6d90de20edc3728a830c0a15b419e8685015a0dd435843b7867a1a1408087d70d3509a620f827b04d20eda048c371048e020c04880ec897b137425e8b368973152438c41d18162028c0e8857287a7137c0bc84a707a612e2296c4190a5a14c628d813e8a5b10641b480e906860d142708447054114ae1b48956876b11b41da81788a3b08ac2d5451988fe13ea289c6850d62015437d45098a0a0f3a27bc00d000e016a276c4ed0a06141439544ed8e4a13fc39144e3801a001c02c44d9818e038a252c4a511de05840ab88c68993149456b44c78432166a262c89904b2287a140c2810571127618b849c80af01bc0a2403b8076007402b44c3874a0f3458c44c188d62182243c215038608a2238c51306ad093e15882b5049e022a21ec32d094d0ff606a80fc86630ff40a3432f86d212ec27040f595221382048c331065e024407a4427898213d21ffc01d074a0a4c0f4c259046d06ce0e980c48313074c19680b503d215ac2418a810bca06243de81b287830ffc0a443018652175a04bc311012d0bee194848681db0af4076427788f609da16dc2fb0b1909fe13f84bb165e1064163830105b6138c1e0847087d70fac254437583721702180c4c5084e0dd413f82c7060229aa1fbc20d05e1064e21e83f6822304440c944b78a8a1602255c27f058e0a8216dc37504fe0b1c1268a59082e104c16d449b81061c5224cc57d0b890b1613f82c5156911c61ba824d05b50d0e1a182a1059a0d1c1a1847101d50b6e1d084c305b511ce244821709f504261de810888e30a8c05ec0350179119e2bc856281e308d407844638222043c0f34461868a03a222dcab315a9115e1898acc889f1c7438082350e1910362a0840c885f0d9c2a941c5838a136220ec04d011510561bf842d080b0b2c19b833905620c1427a4349857a176a180c3010691100e06d8ad4879f0d3c1e5c31715b50b8611a831306a20b8211ec3bd0479000e0018538878f146456b438594320a4c482437f8a1e)) (q (ReplayFast.packedGroup 6 0x14941ab413d827a200408d87ac88c70e94592407b80ca01ea0f4c31303d110b609984c28853007c23d44258526124a00ac00d00290e862148425085a01841d040f7850603da00cc46300310bce28582f2872f04341cb44c18756145a1bcc515098101b61a2806c86370aa40b98378848b0914220831a845f08bc118850c8a8b27d44da816d125d150e3f7880502361eca29fc1130069147e3f5880302361eba253c483064a147c2534535944225a409689968a671e2411a878a8a1f1b7434f850f0326023c3898083127507060e08148802308c4008452986462d2228cc331155d10f629081888397072c241843c8a1b0ae403044dd80be2222066c2cd0199135e26b84dd12d6058446844dd82ba057c48344d7923225dc0ad8a2689a704b44c644c9913225c409c8a2c893b24345198159139905964da8165125d07be19d81ee88f311e424e403d807a0f3429944c7845e08c41588060896b1d943b0876304ba1d72259c1cf15950c461a88310895b16ec19884e0894b1294532878104061e62252ca650f1d03e60a2805700e603e206fc043011e023406f8a9709c5126e19e8b0e880b1dbc202879c819b2b141f780cc863b116418e407b82be01ea249c3ad004e08da244c06f011911ee1d5813914a111a60c880e288cf0cf41424415912e226426588928817102c4384011845e0184008842d0571102e2058998881b2c0c4f1440b82722532202c7a504161db21eac40d00fd0f3e2c2853d00fd04260188108878f0eac09683c1879a0f921d8c44509510dfe24a86b486f30f4458a846708450dd60c8811285af0b5c5304371935e293409988b68023004400b808a86230c44454435b86b6244c51f829114890d9612b84dc86b70d6c524828f12390d6e1468293122d0d6647c88fb051a23da0f2c1e5167d021601f808485670acc03a82b50702010c037805700be2d5404542b396662cc403a82b309ed02160b9806501090d0e485896f02be28ba193c49b0dbd045e0128116860b1454430427f86ca09fa081c353060900b6016810281e31454078425d86a2097207fc21901fd0c8624483c6863b0d3418e4015802e0052015c3b1005501d603a83c086372b0c030429b8eee0e54152427f853609fa18bc33906850c1618988aa85f7148417d4015802a15fa177c48107aa0312081c3b31576040a175c047163501ee03d8aed01c101ee012829100f50ba60b38171136d02de0878007002e01bc05b40fd80ae051406f80fc85b3290c34342bf875e29ca13ac6b90d66140435b40cd860a09d2056c1d3065a0332030c0ad0636061c03040ad815a183a139c335167909a623f850b084d07fe194827283ab2d1430740ad80c2005c0088211011a2b92030c61b00c202b431740e788ee0c5c259850313c901860ea806106ba14941c3800b0736005c1c98441029604640898614814f062c0714061867a2d0c30780ad03aa188416c801700220de406a87d7067a21ec44d808d14d20ff417f81d104320bac073836705d207fc030866f0a0a0afa030c47709fe12d410186050c1216c403080a70caa09a432940a795d2029c14386390bde1992053c635014e29520ffc2e90cae19b4330867103fe140c13442bf8cb219bc31d86630cce11e40de82bf08b20f3a053c453045a197c22c865d014e0bba18ec30f09a502b605686330a920cf4305801700220c743078219011a0ff218ec1010c5902b630b831d015a183a18ec54906370cf45a140ad8fae0cf430586210c3202b423d84b50c0a15b41ba86108227044c25242f18a1a1462174c4b3096219c2170c23511450b3e286846884fb0fc41d7840b0faa29ca061c33b168102161f88084812f0c44061809683f70d7426441d190f60cf40e8889b04fa19e410c86e1043209e436f86dd042a07ec17884770c0a1b442d881bd08ae178c068427d842a08640fd87e30ff21fd43a8827d0fed074636d81d116761b7a0e8c5210422085410c86d10dc21b4c353850103a219e40dc81cf13f207c435d40f181e208b4174427d863a06f427f84d70bc61fca078c32101e109e613c85030a0a1ffa13cc7fd0a021fea0cbca7d032d04460e6811083d313fc26b41938a1e1052076c3270a4a2ada057c35d04f1024602086ca806b13f40f48193006a07a427e835d15ae1b1201ac4c7006a07a405784fd15720d7404882cf0e9a13fc23b874b06b608a422081fb0d76138425680ec812307a41ae84c7063602bc27e82e108ee09f42b482290d2207ec35d80ab01210b8601a86ce859f07a4170874306b20b3c1ad42e183d20c9c263803509fa29ec41083590fb613fc3ec427d8d8607a427e8ad0806b09f41bf803484fb07a427e8193952a1b0201ac1e915e21a44128827d03d22bc405784fd03260c9c1ab859101a21b0c01a8235011e2cd449841938d8a0dc412384c70636064c0f484fd06ae137c366867701a21b0c05582d506a2116412e82e1091e17e21bfc42d080900d601a8a9f019109f60c981e909fa1a941ab8a9509be131c24b8493037609f4239837f0f9e1f2c3e287c70a521f2213ec6a5098e06ec0f484fd086e0e1c13e86bc898f131c365440583d213f41bfc40506fd14a61aa825c86b707a427e8386832707a41ad84fd156e0bf40c98386898f151c0f4425d862208d415e824704b908f636182c30d8107a60f4823d0d92) (ReplayFast.packedGroup 6 0x1f0c222829e805b004c014ca3312e200860af890c803f22640168a1e802728d451980110506007c51684630b9a17442b2809f0052004c44c8021134220cc1e183c50d4a28dc50f8131029a27e40c58946804300bc41f8843043e011c4e6806b12761ddc142805b163e02d4195845c802700a451a80110506118c2e9853b0ba2027c0bb85cd002620fc4218021143e019c4d08133085a13bc58a8a2507a605c449d82970532285c0f2805680cf0044141821f139a2434034801d00f900a60148a348067009411c402980220a0c23185d10aae25c40ce890c803f28cc00f802910762262014c90d146a0044141801d00520ee41f8821f1342046435287c3020a0f44019812f143e251c4fc822b075a06340c08a370077279c0a6844d1591007e5198a3500220a0c4b8890d004a007c014c9cd00d201f429b856500d62ca449d838907a5007e4b88011146a28cc00f8899121a009414187bd134200ec49d8065010a01f4512853904da155c02f80e1076e031c01489468077010c24482c500b6111417a403783a6017a00fc971075e243400f80371341007e00f8011050604ac1858a72806f25c41c480d2800724ec0328b15000601e2016c4c50042126458b40278352285a008c027143e00b41de80371066009c50f8037048228b4008802d02120d8c01883bd045a0944486883f108625c401d81510862273451a83f90c0e106c49d8067134205cc2604067821e011c1f380d709760dba01dc027143e00dc1208a2d005a04241b18031045a0eac4868025027a01dc29c855714a204b44d0810d008e1e6a01bc027143e00ec01b802d077a046201dc02d0022243444c825100ce25c444c81510862273451a8607087624ec51684c907560f24279803a80cf243409e8971003a01dc29c8557085210ec516402d804e287c0088251121a28cc016826704ca00c4120818300ce0f144194067945a28cc512890d12e201ec4d0883f1086019c49d8777164e0a1405a845c80f704b41e38af701c1019e0af8025074a01ec033812d0a8e28d2016ca330022009c50f890d0f8600b203fc06f019d00b64b8815f04a200b45128263145a132421b84f1146900b64b8815f075e226400e829100ce01fc51a85390aae294421984c8804f05ec0168027146602ce1df8832804f05ec016801104a224340c18027144a09b41358a2d0166056441989cd078603bc10f8a3701a2268416f8947031627e40bc8131055a1ec2059c4250476174c23184371469009e0138159106620ec4e6838f145a0a9449d80650165009e212823b0ba60eb40138b2500d2019451a89cd166624ea0bdc90d002200b40fc8a33027a10ec51680b3030d009e013817b046d07e64b8802704a2060c212815f079d00b6008802d088208cc21d8270805b00b444c890d004e00441288a33075a0a4c212823b0b0a172429e807f02b2273410f89a1033e28b409983c0833f0ee40c9c119031300cc071402d921a00441288971076600b4519813d022f045c0c3c4411449045e1478af8805b25c444c8027052610940af802d0b0a1324095853d1342067c1c4893a81a7045c49d401181a60042073c33708c102ce12a80b281a70cf402f406780fe15045924011921a00440338a3281670a3c1d48af880cf22642208a25087628b412d86f7051e287c0fc84c90d55004644c801106f6061c5128445086e28d403382a705a502561d282930165019e1f88a2d07920e9444c8011107a21040c48a1f03f225c4264815f057e165c13e84f10aaa15642ad834d05160aac18a82530b5a16bc2d985b70842108c1f1856108ee12bc07383f70b0e169404a806701a506261f883c9074a0074149825907fe196c2bd823b0a3a16b42e985c9084210241f283e108ee0d3c09d84550795061e14886f70522007412d8257145a287c21981f9146a25c41f8815f075e0f5209ec06900ca04f44e6418385220a4c5128265143d02e64e6815912190046008818701720044108820501062a8205cc0b9002104f6303893a8183297c18840b98d3a02e4107854b031102e636d869d0172030449d40b9907e210c0798a170d66154c3738223023627e44d081b900a20cb434340838306038a008c01101aa229c00887d70106015c59389cd13421b6c09e8b0b0f99020e53483fd0172020c0e840c18dce2c9c54486b281071b9c3598121151100460088083018215242528a1704422b3c21e823e818315242528a1704422b3c21e80c10e69020e008856306ba2a5455b8ad7063e1d4c50f8193011e24ec0688083046a15420c9ca95156e0c7c3a98a1f06ba0e1c55c854d0a66287c28a80c1088a017c50b8a2d098a080c3bf4189867a145a008c1930a92064c34e8011031211fc57f82010dce07f450b823f0446159a11fcb0d00be226434380550df906260c4832d03a614a411f810b076e19120c9c56308e2064c047893b0106010428740838daa020c382447186ba2ae454a8ab708e21d4c17e8387143e145421b84fb0183088c02f89f9018222622b1c33d0a2e1a72100c217142e080436d45538e42010438445338a661e322a8c0410dfd153e0a8890c8a9b1e543cb82350f25152e0e482288a8f0bac4d045178e12010456c45158e621ccc11a872e8a1b23d4285c96102be27ca25bc22503110e461c884b689870824536449392de242c0a889c888f7)))) (q (q (ReplayFast.packedGroup 6 0x5d436b408b90660e34590408195020bbc093407d8dba1b6c28186e080df1dcc3df850500dd01e635986b50a0a1ada037c4ff0f75007624f84a104c20072034c13b02662632031c4a90652017a027c2eb08e62c7a01fc3b902f100ee43c889302b2213a00ac0270446019a008c01106c22632008c011025609dc4b0401190d204a44404001800200fc008800106ce000c29f807b006a01d419087c105420a8c00a8445059a02f401d8025039205e200ac36701d600541a080ce80230044000803f8f86121a008c00106ce12ac001853f0ad200d403a808f00f20a840708437088a0b3401f804f09ae00ec06980630022022c2f880f50289018e245809d00de00dc016404f809e21fc02b405d86ce116a016c07d005a27c4094896a804f0204514893702ea283a000c003004e10dc21980d7006a1f0c02e8a211446241450c815913862ccc04a893500c6000202ec437086614ac05387c300d2017441980b9012a0f0c19e817905d610cc01a81090a56009407f86d5020a125c56c4109944e27140ac890680bb1f0c138805d00d70424035405d8216017440a881902f214041e1881b08ca0e82035ca1b04b62232034c069143a01a4035410984aa095c448410582ca263206bc003004e14fc1fd8149001a2c6c29580350a7e2ccc07083fb02922bf421984d700f203d413a85270426022c0b780d681eb01bc01684d909c503be1be86b281a70e941d5896c818f0df436d40c390d2224c0a98878805b00b403e40b582ea05a44e4406780ce25ac434813b12c1019e0338135026e2242033c9f102722202032ca29138a05b449b40278a56009a016c131025a2582013c065033e019405387c300061124013882700ea08140168095016a0b6c03340b58be2009204ac833071e0cf42718148805b0a944e38b2a804f01940018027005900e648588e702da22f2016c0a7000602d4012402788e6001401382f1044600b2002c12302420e340028118804f11cc3e18035018600e4013883307860cf426d80c7044602541568ad8818f1f0c48784f91522062c04a81a1055a1f92061c5f100a2088c10c80e303220cf456c8aff055a26fa013c0390116009c3f7851f0a0a1fb205cc02f08cd02d6234817880d70a3c484402780d6009c0998a270526241a01cc9851336236c01c8994812b26d447a89f3007227b2045c7a10f3e14143d1406580ca000a040c0810272225442f8175111502064b7892302ea259a03fc27500df01fc205406580ca14fc2248075018601bc14d807b004a072456782db05720b4a037c0350686135c29f807500f201bc070804f0022031c06b822303a21b6c16d82b905a602d41288095017101be01a80790a7e015c037808b02e2035c11182110101022e29f806f00f2135c06380d704460744040c0810116126a063c43909d604b43ff87f9012a25b2061c53f064217c406180c701a6051c1118485071e038c54d833281c324e445e815f1245035e4b38a1102be240203dc12102460034596404f809e01ec0af8a2f02e624e2069c4f5084e0cc2063ca5b066213e2061c2690a3101e603c899a8173289c4b684c1133501fe03f812d026621a205ac3270f05027e38085010df9025620385010fe1022e03e807f026204cc440408590f222540b6885e80ff25ac448812b133101ae50d888d02662652028c05100d626740b189c880a327045098167132500ce019837703b613ec17e805080fb26644a68137131901ae0b8816b1309019e15c81ff05a5019629f844500ea012c15a8065127228bc51182a90e0a1c4438a82c30a0a1be438982ed05f50196222804b006a019c58e847300ca0092033c06b00ce1b5403c804f02be01ee4b78173124501e646d815f1299019658e87b7001a09240a2404f921605cc45e404b80ea015c03780650096013c15885e1011d01de511806b92d2057c482406780d20a44120890b1196213c45e88db07e2019a034c38505220a34481406782560c6a032c48901160ac418385e080c7019404a405d902a205c2828818800f0034003805c80931b8436f85010db500f6346868b0a021a1a01dc367027e03d427080bd154d00ce181833f09e900b65578a91032205e2014c6b50d72140c3594027909e224c149888c804b13b40ef8726803f2ae454a805e803b016c02f832d0091004e061813f0322218a008c2790ff22c8c3fb4003800610c40098011000610dc3e1829e8027004c516800312e20074264812d0a8d00760088a33121a00940af828306160382009c4330007004c5168003003a02cc3e1890d143e131409e83a9022d00764b8801d1602000c008802300e62b5200ec97100220a0c0098a2d075600744e6801f134204b4486803315da10aa00fc003146a0fd400882830d4a04dc4fc890d027a00cc29b856500d6050449d816b004e2c9a00ec013000625c451680110506008c4868063004a01f429c85570335004e21d8003946a00445198013000602e451983f1050600a441d8833043e1f0c516838f07460f0c4d08a1f07920a9451b8105045624ec01f8173003a04c44fc818b030200ec4a3401d820a0f241f88b13013a157c2de85a908aa1022001c013146a28cc01680b9113228cc0088283043e26840338a2d074a04cc00f890d003a00f40348002807b0074099835f023e094401e4069907e210c03f40678022) (q (ReplayFast.packedGroup 6 0x1d82006c56906c6038c04d81d104460b3c2a4808b044a00542dd8057028a2bf40a380f9004200341ca82ff01520c1c1848a79024e0a04254845307ba00b41be8445009a09d408d805a805b00540108001002a2b1425a80a303e2200440587ad101220340dc802c8147201c3dc80931039022611280890029022e0458065841e12dc10a8217044a088c241806507060c941d84065802a000457f81f10e46019401e409792ba056c478408b841e089400a80210b7602260448087810e053c2a7408792e2055446b4021804225c446b816112f9008604380211465021e0ae80868113089400a88f312be056c25c408782b62472030c97502b6245201ac4bb066100a60ad8958802f0ccc0cb817f0231002e06e806100160b2c291800b00c20b2c21a84c6801718b40438035002a0e7c00b8393005211d4030800b04620e6c05183810592022420d808b0cbe034421a84590232025a051c0890c3a028c00b862e8147034418e861e811708b4263843506b50226030822d04620b1c1d34087805218c201ac0290c5a18c400b85050c5d00a644d81d4802f2cec116800b04620e6c1c98119002e106c1b384410539005e1cd8017029200660898015802a0cf405e80b30d9d00560518015006a006401481010115006604385e70031021e33b80b5006b00643eb86908033021c2d985610d7a02ec06d8029006a006408088a5016219da00cc6910176022436682730031022635e8035010e16cc2b084c30d75021e05d8403005200d405f810104860aec05d830f0c26185434886c30bc22bd410883fd050e0c1c3628aa3010e02240a48142817f02ec33b8b550d22005436086bd041619dc05d842f0cee00d4014824305761af405d82dd0d4a02fc17d86ca817f036c0dd81e9016102ee35f86bd006a2a0c302856d0d760cf433b83470d49022e19e8740802b00a400a80bb017d005619e8677011603542b786bd002a0f7c3524015805200d40de8251069611e42e582c1047a1afc00a86c504fe1b32045c33d04a200d43658521017a03542b780bf0d4a1af40e7808a817f0cf433b40bd897e00a205dc1010d2102d60808029816a1b242a4835d006a15a401440b589be1b22059c51109b500661088019151d02c643986cc814703740684099813222e40b08924813305740ad88c0812f25fc527815f123d006e00d8096812706e402a811b00be21bc04983d7164e12f2045c1b900aa1372021c98f140604cc441400981462ab405880430011006e04586930412006a04bc6eb0d46081c3704091833202640ca408f89020ca41f5408d92f2282409a88ae8117082c00d40818d160194391407f80ca1a2a03ec67f0d0609743404079899e22ca038c87f0106294a032c1010d41006e368820d0d29005623b8319069e005422c8063020607cc2ee850907e20a341d6801b0aed018e23b84af09fe11640d7845680130024064405b8dd21404375400981960cac02d8009005e114202cc2ad13f100e617c8038809f141c05e4033857a00ca000c4fd000100562578501017e0052026c94f134e057c46f404788b2034201cc2f7019e0cc45384033846a0d44019403784f6091c15e85a10b1e0a52019c2470b9d00b602a809680531b0c048869080471bfc02a8688802b0d4c22c83130bed000e0018001805a008c00a8b2107b62c7c00082eb088200a410a80df049a0d142b74029811e107403882b080470054000802d009a008c21884410eee2c9c1c6839507b6106c535808f011a02ec10a845e8047008c00a80010c0e00b41c4810d086211041228b27006a03ec05c849311d6096c01b803300ce00a201bc1c9159e019c3554023818e000200ac015005a2c7c1ce80010166011c02780370882008c07581f701160162011c0470f6e0bac011403796420f6402387b7163e07240408062804700d424988eb004600ce111805109d60df43924023806a00a4032807c802b000400a8023005a10ec01b8025006601e42398223000a019a011c02d000200dc00a8023000200cc21d8b4908e6088c10c800500ce2c3a013c38d01dd008e13a8049087600d4011807f004e01ea011c065007207240024015800200b40868245086210ec01a8023005201f400a821f01c20192011c001006a00b408680f10822106421d84310882091406980f50446008c0e48051016a0e5c20240f581a208bc03382db010a1ab435582b701ee1aba05ac0b911d603ec02884930272096c27589230e060aa452e87168117071c1144085876a11f42b34039817200e4045806502a204e44958085016a2c7c0d4805080470f9c03d8023097606a40d3807303d503be1ca841a81c3070c002408b81c225ba032c0650a8a04ec09b80850116124c070c92302da2552069c125096500de21880008063017c1428329006209ba016c001086200dc000802d07f217c40a34037800200b401b807f877e0fe40e04037805a000401b8419082e034c1fc810f00fe00940778022806f000401683f901c2106c2208025076a0c0401b807f81a601fa077c01709c611f40d940e18002038401640eb841e051a070c3f901af191c26a82e681a710ec000402d800200b4063c3bf032502f627285ec817325ac4838151138901465838966805b00b40008441006a03bc475402d800210ec220802d0a6a088c02880c6804f019c0d48026813b) (ReplayFast.packedGroup 6 0x6c11282270a4a10fc21a8443088e0304011804b07fa126a011c01509ae00340268131026e008c15980df00560264017895112e601e403d80f302ea02dc349402b92de248c0158966805f02640b088d5119a00ae154809c8047003426b81370276211c033816110d5006e11282270a4a144421f84350886111c28d85210036034c01780150f860a7c487805304e211ac06e80e310a6144c04d8185004600ec3eb8005008601a401586f5080e1bba01dc081094a2bfc0f884b105c900be00a890f0d4e11ac225402b81c20d944ff813b1481006e08580150056087c4138085007601ac017807701ee006c0c480ac80ef087c00a8161012a21540988848805f00544138085043e042c03b816100fe0acc01780df015a101435388dd122205cc45f407f90a2212407f885880ef087c03b889d116203fc43a4077904e042c01780ad093501ae10f87c3012a09c403580770d5500ee3e1829f043e01fc01d89eb131a27d45a881710da900ee3e18161007621341e1883280ff0a7c505899113f628144ff88fb02e20a3c36a403b853e058446c835911fa13442a1402b802a00ec419838d07460f0c590807f014600ac4dc89b5130626ec4de82e9020100ae3e18107014227c44f989eb131a27bc4f689f707e60f34115828d04aa02cc0158943030a06b40d189e0816715ec11d838b0ba61724204845507c102860ab8a0b13f605ac0ec86d280ff20cc1c68b21078603f4051807f014226144e5813106fd02860508993133a267c0b584950db9028609886b50d4e058c066407f802a1f0c0598a21143601fc5158a27138a06840b1828d0d4e1b743e18a1b037e02d458189e3030a02844a240fd802a20cc1c68b21078603f408180b300fe07640d081630d4e04140df80a3016b1f8405a874e820b1fa404287e4820700540ab8103002a055c4d189ad1356076424a816b01461fa2081c1310d6a1a9c24a8163147503f6419838d16420f0c07e89d5131223fc09886b481fb0054419838d16420f0c07e80b300fe275c4ec81710203134436f40fd81fa262c4e989df026203fe0b886a681fb12542688726807700ec07e887d02c2212a07ec15702aa215a07dc9f302b223d2066ca15019a27aa069c0d3104d03de4fd8a390262268a078c35d01e2229a05bc21b01f902b652b80b7015903d61b38ad501e321fc06c814481df04c44a8407791222204098887080c3252c0ad88d880b7016c030815b02aa02bc098894880c3024c030807681c3246447d813111c5034e06d80e901c6061452940a383da028c53340b990ca055c435400d801a1432014c0b9055e00a2057c95311ca056c4da407d91a604a44714079923628bc0ad897a80c720e4415815b1061016645d88b9029e22f201cc0e903c600e2020c525008200541ae8ab70a461114220887f01c6018c01c819100b1018e07780e080b30164069816102aa2742020c5250a46110400a84df0a4a0b4423d836b10f607ec076821d0a460aec06880f1003e1d4c09f804100c601e4345844f00aa228203cc3df08b201e402a807c80c7005426f852505a20dac43d81fb01da11ec00f821d0a460aec06880f1008204fc0db870108b2018c518870303e202bc3764041827e010438084070ded010609f80410d021c3402a807880830f7c16a84070d161c54350805504ba02ac020848d04bd03c616a86750d561abc356868f046a0d44055804101e21004203813f0d6d03c6123827b0a5e123c01b40ef8042135c24b800d801a23ec0ad896281c3008426b8b05092e142a069c0d311ca055c47d40d381a6055c48c84971239034e476849711e5024e472814f1191023604388f280b3016415689f1092227da03ac0750662103c0a2401181160042014c02911d9022e045808d012500d61b4803509c1033e494811d1241033624a8a0e8087014c021406386a6018a01bc36d006d032e19c81ee818310fc00c4079882a030403c88b68183133426888b480670d24019859509960302064c0011399031603980e8817f207c0f8880e817b05f40ca40bb80461ad2034c0bb00d2103205dc1dd02ae02ec0eb89b10266260205dc0b30266261a021c043025e04ec4d240b5835a06d40c281c4816728e44e78157141d02c607180a5032204641df8530810b083c0e185c3043e1762005c00b0109013e005804e815b002c54c40a9810e2734479815b12bd01ae035888e814706140f3409382c2258c4a8812f10d502360ae808d110a04a443a408d826a04ac4c8408b8116057442b813511f5022e42388c5025e2322044c8671102056c426407f933226a40b088e080ef04c44624061826e04b446c405b80b604dc269405b929a04c44b0404d80ee01840ae8161119d00b6046802d026e04e4444402d90da2592006c15d02c22322004c379001614840458009044211fc00680c502220c8a006c00d0012152400a805b005a07c403f400d81160024110854915fe11fc290804d08660312004c08b001211bc0064009801202b2026c00b02220bca016c6db0116088c00a805b009a00b41f783291562088202dc225000500b636d808b044a088c0068015005a01360268031822a1da2016c3ef019a159c16d8309059a00c4534400d83a215240458223002a15a41b1800d00320224000844111d60df417d802d009b028c0f888010f5a024c404402d85b2))) (q (q (ReplayFast.packedGroup 5 0x1d4c38586ff0e52034405d805f00660b8202bc147007f0cc40a2824b00e60b5a00bc119031600fa008c0190022051403988a70032004402b814707320e3c00d8021027e000403387d707fa088c00b403b80c605740b08824802300643e0801101d200ec5298223032900ee0f0803a803f006c00f4047808e2b6458784ed06e1004619d834101b601d2003c17907de0fa41f68043088a01642538193009a110c18281cb004200041be8019032a02f40d581450096001c0084059888a010c1f783ed00b220cc00c809109ee16fc0cb405987de0fa41f681230706017402c819300210166356805903260132029c05313ba0584479405382aa055c48e403d82960a2453a840e803f0054020803d003e014a033c33d0055011e040804715b1019656a802680c3106401340598d560b0c359405580021272029c0c3017205740a7887c80a312a40c784a280930124028815902c226d2028c8e502ae03ea024c9b911f605544f9403d95722a5405d403b8106010a019c033039e00141bc8032800b00cc2a484e7067a00f4002809f159e00ec13a81b900020fbc00a84fd0092046c0e7808f02f2048c236819300c1001601981cf00661524273833d007a09d402a825100be00540248051007606e408d886f000a0222028c4fd04520194019404f8fae00aa01bc02b000100ce19e801509fa139c0278025152a2adc26f835d10f62b5c020830d063e1c2c34f87130d121bfc39380d106aa101c11a80ab00660b542748036809f13f4027855d08320c5c09f404f89fa009c295403b8dce14043744027804e0fe401d805100a6035c1c8841b0776013a029c01b0452014601385bb044601c2027c0eb00ed00ee01383f9077e02c420d4027818e014400a80e701c6006c218843b088200a429188eb00ce01ac1be804f004e00ec074833900a61ddc00a86b30e46016c0f881b10de5014e4758069056a1c44154805902b6248201dc01511d601a406c80d501b607d4127805300961c44154803a809f01a4073889b0c8e036412787110c521b6c20f804f0e49014600a801b010e0144218844100d2148c475806706fa053c0aa86db02ce05b446280590eee01b4323802680a3005403f805102aa01e203fc46b003600540438431088201a429188eb02d6019c1be81d90fcd01e602888e9029e233203bc19503c20cca034c493012e0554034406b810e02344af815b019101a60a788d480cf006c0014053802a0734015404b8f7207c43d64043803608a2011c02900ce008c09b814f015d008e0218155004604ec4234043815e04ec432403b819e055402c402f90521a8a015c82d0101008e04988f48037) (ReplayFast.packedGroup 4 0x8400c824900f6000401d800d066a038c0408b0f014a133c045807d008a00740ad80ef09ad002600b80e3030a00240198002802f03c400d80b10006021403d80a7040a276c0c4819301c6039419e838f07860ee400b814909c6011a009c1a50426000a003c1790876001a004c0cb10fd000e00180c70006009c1b38009018a0b8a004c01b001202a400a40098006009c0208009004a000c00481cf00860004009802706ce14b2009c003004e010419e804f0029002619e801b0006009c02084db000200ac00a40038006073c00d8335014e00d2001c04300260cf40048003002a038c0188025000213f4003819106ea0df4015804d01f2111417f830900a100c60098001067a002400a82190055004e00a801b00a6209c0104009803614aa001c01b000600c400a8009006e209c00d801300ae012c0dd8015014e0122018c009002a209c00d8013006e00fc02b80bf0096073c024833d037200c201fc015104e0152004c01b066a00240e78034801300fc004804280af201c0f88800807f0cd401ac019002a004401a8a7500ad00de02c8037007e070c004403f866a006c00a8011003229d401a803f01d500de00d87d70026209c00a8053067a00da02cc1c30085014e029849c808302c420c80188067137c29281a50a92010454a80ed08f6)) (q (ReplayFast.packedGroup 3 0x1c001800181b60004004801500ca0dac0084007800a0d5c55b82f706ba15240d283730012005426f802701d2004406d824b00790016002802709be100c001400180860024003800b001a000400a8013004a0082006c00700160cbc001400b800e00240058ab7064a007a005cab706ba00e40214007804e137c00184d50006010c10780130002009c00480150876001c03780f50052008c58f805a800f009c004801501ea02a2002c0090031000619e8001004e148420984410876001c00180610a4e00241028b0f005a00140178724800f0b6c02f8329001609bc0078a9280031484001833d040a0cbc00a80070012) (ReplayFast.packedGroup 0 0xd8005000600041b484ac8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15256 : (runProg 6 (evenMask 217) (s15256,get4 s15256 0) p15256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h88 h90 h94 h96 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u26 := (R u90 Z1307 90)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s15256 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5658,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1586,Z7753,Z1586,Z1586⟩,Z2734,Z3881⟩,⟨⟨Z300,(R Z6839 u94 94),Z300,Z300⟩,(R u109 Z1930 109),(R u107 Z3033 107),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R u16 Z784 16),(R (R Z7001 u70 70) u94 94),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u107 Z2232 107),Z3267,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R u90 Z1335 90),Z7490,(R u90 Z1335 90),(R u90 Z1335 90)⟩,Z2482,Z3637,(R Z5230 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1624 u87 87),(R Z7782 u94 94),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R Z2808 u56 56),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z6865,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,(R Z1993 u70 70),Z3092,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z7069,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u107 Z2271 107),(R u120 (R u96 Z3308 96) 120),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z1365,(R Z7538 u94 94),Z1365,Z1365⟩,(R u113 Z2521 113),Z3716,(R (R Z5337 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6599 u94 94),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1780,Z7823,Z1780,Z1780⟩,(R u120 (R u88 Z2882 88) 120),Z4206⟩,⟨⟨(R u16 Z582 16),(R Z6897 u70 70),(R u16 Z582 16),(R u16 Z582 16)⟩,Z2054,(R u109 Z3147 109),(R (R (R Z4804 u8 8) u72 72) u86 86)⟩,⟨⟨Z1065,Z7172,Z1065,Z1065⟩,(R u109 Z2324 109),Z3412,(R Z4957 u86 86)⟩,⟨⟨(R (R Z1435 u26 26) u32 32),(R Z7597 u94 94),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,(R u113 Z2556 113),Z3773,(R Z5417 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z6742,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1873,(R Z2971 u26 26),Z4644⟩,⟨⟨(R u109 Z660 109),(R Z6954 u70 70),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2176,(R Z3208 u94 94),(R (R (R Z4825 u8 8) u72 72) u87 87)⟩,⟨⟨Z1115,(R Z7444 u94 94),Z1115,Z1115⟩,(R u109 Z2361 109),Z3501,Z5031⟩,⟨⟨Z1503,(R Z7688 u94 94),Z1503,Z1503⟩,(R Z2649 u56 56),Z3843,(R Z5521 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5720,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1590,Z7762,Z1590,Z1590⟩,(R Z2755 u56 56),Z3885⟩,⟨⟨Z344,Z6847,Z344,Z344⟩,Z1949,(R u107 Z3044 107),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7005 u70 70) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z2240 107),(R u96 Z3294 96),(R (R Z4878 u8 8) u72 72)⟩,⟨⟨(R u90 Z1343 90),Z7497,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u49 Z2499 49),Z3652,Z5259⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6068 u70 70) u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 (R (R Z1674 u80 80) u94 94) 96),(R Z7788 u94 94),(R u96 (R (R Z1674 u80 80) u94 94) 96),(R u96 (R (R Z1674 u80 80) u94 94) 96)⟩,(R u120 Z2818 120),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z512,Z6871,Z512,Z512⟩,Z2006,Z3103,(R (R (R Z4788 u8 8) u72 72) u84 84)⟩,⟨⟨Z991,Z7097,Z991,Z991⟩,(R u107 Z2276 107),Z3318,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z1391,Z7557,Z1391,Z1391⟩,(R u49 Z2525 49),Z3733,(R Z5357 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6717 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1807,Z7839,Z1807,Z1807⟩,(R u120 Z2887 120),(R Z4350 u86 86)⟩,⟨⟨(R Z612 u80 80),(R Z6936 u70 70),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u120 Z2081 120),Z3158,(R (R (R Z4808 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z7398,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u109 Z2328 109),Z3433,(R Z4963 u86 86)⟩,⟨⟨(R u96 Z1446 96),(R Z7602 u94 94),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u49 Z2576 49),Z3799,(R Z5447 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6784 u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1879,Z2984,Z4701⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R Z6963 u70 70),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,Z2202,Z3216,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1162,(R Z7455 u94 94),Z1162,Z1162⟩,(R u109 (R u78 Z2365 78) 109),Z3553,Z5049⟩,⟨⟨(R Z1514 u94 94),Z7708,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u120 Z2659 120),Z3858,(R Z5539 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1601 96),(R Z7772 u94 94),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u120 Z2762 120),(R (R (R Z3988 u8 8) u72 72) u84 84)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z6851 u94 94),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z1959,Z3063,(R (R (R Z4769 u8 8) u72 72) u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7013 u70 70),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2244 43),(R u120 (R u96 Z3299 96) 120),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R u90 Z1353 90),Z7527,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2508 113),Z3672,Z5266⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7792 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u107 Z545 107),Z6878,(R u107 Z545 107),(R u107 Z545 107)⟩,Z2043,(R u45 Z3115 45),(R (R (R Z4793 u8 8) u72 72) u84 84)⟩,⟨⟨Z998,Z7130,Z998,Z998⟩,(R u45 Z2311 45),Z3328,Z4929⟩,⟨⟨Z1409,Z7583,Z1409,Z1409⟩,(R u49 Z2530 49),Z3756,(R Z5394 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6723 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1837,(R u113 Z2928 113),(R Z4364 u86 86)⟩,⟨⟨(R u45 Z634 45),(R Z6941 u70 70),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u120 Z2092 120),Z3176,(R (R (R Z4814 u8 8) u72 72) u87 87)⟩,⟨⟨Z1101,Z7407,Z1101,Z1101⟩,(R u45 Z2334 45),Z3463,(R Z4974 u87 87)⟩,⟨⟨(R u90 Z1455 90),Z7608,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2588 49),Z3813,(R Z5459 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6797 u94 94),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1886,(R u90 Z2990 90),Z4732⟩,⟨⟨(R u16 Z729 16),(R Z6968 u70 70),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u43 Z2212 43),Z3235,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z1166,(R Z7460 u94 94),Z1166,Z1166⟩,(R u45 (R u43 Z2395 43) 45),Z3598,(R Z5197 u84 84)⟩,⟨⟨Z1528,(R Z7736 u94 94),Z1528,Z1528⟩,(R u49 Z2682 49),Z3863,(R Z5565 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1608 96),(R Z7776 u94 94),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u120 Z2774 120),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u65 Z440 65),(R Z6855 u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1980,Z3073,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z7027 u70 70),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u43 Z2249 43),(R u120 Z3304 120),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1359 90) u94 94),(R Z7534 u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u113 Z2515 113),Z3707,Z5306⟩⟩,⟨⟨⟨Z88,(R Z6586 u94 94),Z88,Z88⟩,⟨Z1755,Z7808,Z1755,Z1755⟩,(R u120 Z2878 120),Z4104⟩,⟨⟨(R u107 Z556 107),(R Z6886 u70 70),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2048,(R u109 Z3139 109),(R (R (R Z4798 u8 8) u72 72) u84 84)⟩,⟨⟨Z1005,(R Z7141 u94 94),Z1005,Z1005⟩,(R u109 Z2316 109),Z3375,(R Z4945 u84 84)⟩,⟨⟨Z1421,Z7593,Z1421,Z1421⟩,(R u113 Z2552 113),Z3762,(R Z5410 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z6728 u70 70),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1853,Z2958,Z4512⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6949 u70 70),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u109 (R u107 Z2139 107) 109),Z3201,(R (R (R Z4820 u8 8) u72 72) u87 87)⟩,⟨⟨Z1105,Z7418,Z1105,Z1105⟩,(R u109 Z2357 109),Z3495,Z5011⟩,⟨⟨Z1468,Z7625,Z1468,Z1468⟩,(R u113 Z2616 113),Z3823,(R Z5486 u86 86)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z6809 u94 94),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,Z1890,(R u43 Z3009 43),(R (R (R Z4737 u8 8) u72 72) u87 87)⟩,⟨⟨(R Z772 u80 80),(R Z6995 u70 70),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u107 Z2227 107),Z3261,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R Z1278 u26 26),Z7482,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3613,(R Z5215 u86 86)⟩,⟨⟨(R (R (R Z1545 u14 14) u26 26) u32 32),(R Z7740 u94 94),(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,(R u113 Z2714 113),Z3875,(R Z5580 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1587,Z7754,Z1587,Z1587⟩,Z2742,Z3882⟩,⟨⟨Z320,Z6842,Z320,Z320⟩,Z1943,(R u107 Z3035 107),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7002 u70 70) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z2233 107),Z3270,(R (R Z4875 u8 8) u72 72)⟩,⟨⟨(R u90 Z1336 90),Z7491,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R Z2483 u80 80),Z3639,(R Z5233 u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6008,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 (R u88 Z1656 88) 96),(R Z7783 u94 94),(R u96 (R u88 Z1656 88) 96),(R u96 (R u88 Z1656 88) 96)⟩,(R Z2810 u56 56),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z6868,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R Z1994 u70 70),Z3099,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z7073 u94 94),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u107 Z2273 107),(R u96 Z3309 96),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z1371,Z7542,Z1371,Z1371⟩,Z2522,Z3718,(R (R Z5338 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6600 u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1781,Z7826,Z1781,Z1781⟩,(R u120 (R u88 Z2884 88) 120),Z4208⟩,⟨⟨Z589,(R Z6900 u70 70),Z589,Z589⟩,Z2060,(R u109 Z3150 109),(R (R (R Z4805 u8 8) u72 72) u86 86)⟩,⟨⟨Z1067,(R Z7248 u94 94),Z1067,Z1067⟩,(R u109 Z2325 109),Z3413,(R Z4958 u86 86)⟩,⟨⟨(R u96 (R u90 Z1440 90) 96),(R Z7599 u94 94),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,(R u113 Z2557 113),Z3793,(R (R Z5423 u86 86) u87 87)⟩⟩,⟨⟨⟨Z194,Z6758,Z194,Z194⟩,Z1875,(R Z2972 u26 26),Z4648⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R Z6955 u70 70),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,Z2177,(R Z3209 u94 94),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z1159,Z7449,Z1159,Z1159⟩,(R u109 (R u78 Z2362 78) 109),Z3506,Z5037⟩,⟨⟨Z1506,(R Z7700 u94 94),Z1506,Z1506⟩,(R Z2650 u56 56),Z3845,(R Z5527 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1591,Z7763,Z1591,Z1591⟩,(R Z2756 u56 56),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z6848 u94 94),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1953,Z3052,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7006 u70 70) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2241 107),(R u120 Z3295 120),(R (R Z4880 u8 8) u72 72)⟩,⟨⟨(R u90 Z1347 90),Z7499,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u49 Z2505 49),Z3653,Z5260⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6086 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7789 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2819 120),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R u43 Z519 43),Z6872,(R u43 Z519 43),(R u43 Z519 43)⟩,Z2017,Z3104,(R (R (R Z4790 u8 8) u72 72) u84 84)⟩,⟨⟨Z992,(R Z7098 u94 94),Z992,Z992⟩,(R u107 Z2277 107),Z3320,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z1397,Z7561,Z1397,Z1397⟩,(R u49 Z2526 49),Z3735,(R Z5362 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6718 u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u107 Z1815 107),Z7845,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2893,(R Z4352 u86 86)⟩,⟨⟨(R Z614 u80 80),(R (R Z6937 u70 70) u94 94),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u120 Z2083 120),Z3169,(R (R (R Z4810 u8 8) u72 72) u86 86)⟩,⟨⟨(R Z1093 u86 86),Z7401,(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u45 Z2330 45),Z3434,(R Z4964 u86 86)⟩,⟨⟨Z1449,(R Z7603 u94 94),Z1449,Z1449⟩,(R u49 Z2578 49),Z3800,(R Z5448 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6789,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1881,(R u90 Z2985 90),Z4703⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z6965 u70 70),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,Z2203,Z3220,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z1163,(R Z7456 u94 94),Z1163,Z1163⟩,(R u45 (R u43 Z2383 43) 45),Z3557,Z5050⟩,⟨⟨(R Z1515 u94 94),(R Z7733 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,Z2662,Z3859,(R Z5561 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1602 96),(R Z7773 u94 94),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u120 Z2763 120),(R (R (R Z3990 u8 8) u72 72) u86 86)⟩,⟨⟨(R u1 Z414 1),(R Z6852 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1962,Z3065,(R (R (R Z4770 u8 8) u72 72) u87 87)⟩,⟨⟨Z883,(R Z7021 u70 70),Z883,Z883⟩,(R u43 Z2245 43),(R u96 Z3300 96),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1354 90) u94 94),(R Z7531 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u113 Z2509 113),Z3680,Z5284⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6336,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1731,(R Z7793 u94 94),Z1731,Z1731⟩,(R u120 (R u88 Z2873 88) 120),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u107 Z547 107),Z6879,(R u107 Z547 107),(R u107 Z547 107)⟩,Z2044,(R u45 Z3121 45),(R (R (R Z4794 u8 8) u72 72) u84 84)⟩,⟨⟨Z999,Z7136,Z999,Z999⟩,(R u45 Z2312 45),Z3357,Z4931⟩,⟨⟨Z1410,Z7584,Z1410,Z1410⟩,(R u49 Z2532 49),Z3758,(R Z5395 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z6725 u70 70),Z141,Z141⟩,Z1847,Z2946,Z4484⟩,⟨⟨(R Z639 u14 14),(R Z6942 u70 70),(R Z639 u14 14),(R Z639 u14 14)⟩,(R Z2097 u72 72),Z3179,(R (R (R Z4815 u8 8) u72 72) u87 87)⟩,⟨⟨Z1102,Z7413,Z1102,Z1102⟩,(R u45 Z2335 45),Z3465,Z4996⟩,⟨⟨(R u96 Z1458 96),Z7610,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2603 113),Z3816,(R Z5475 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6800,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1887,(R u90 Z2992 90),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u16 Z732 16),(R Z6970 u70 70),(R u16 Z732 16),(R u16 Z732 16)⟩,(R u43 Z2223 43),Z3237,(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z1167,Z7464,Z1167,Z1167⟩,(R u109 (R u107 Z2409 107) 109),Z3599,(R Z5207 u84 84)⟩,⟨⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(R Z7737 u94 94),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,(R u49 Z2688 49),Z3866,(R Z5572 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5795,Z35,Z35⟩,⟨Z1610,(R Z7777 u94 94),Z1610,Z1610⟩,(R Z2785 u86 86),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z459,Z6857,Z459,Z459⟩,Z1990,Z3075,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z941,(R Z7031 u70 70),Z941,Z941⟩,(R u43 Z2250 43),(R u120 (R u96 Z3305 96) 120),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z1360,(R Z7535 u94 94),Z1360,Z1360⟩,(R u113 Z2516 113),Z3708,(R (R Z5319 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6588 u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1756,Z7813,Z1756,Z1756⟩,(R u120 (R u88 Z2879 88) 120),Z4120⟩,⟨⟨(R u107 Z557 107),(R Z6888 u70 70),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2049,(R u109 Z3141 109),(R (R (R (R Z4799 u8 8) u72 72) u86 86) u87 87)⟩,⟨⟨Z1009,(R Z7144 u94 94),Z1009,Z1009⟩,(R u109 Z2317 109),Z3378,(R Z4946 u84 84)⟩,⟨⟨Z1422,Z7594,Z1422,Z1422⟩,(R u113 Z2553 113),Z3763,(R Z5411 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6735,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1856,Z2960,Z4589⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z6950 u70 70) u94 94),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u109 (R u107 Z2140 107) 109),Z3205,(R (R (R Z4821 u8 8) u72 72) u87 87)⟩,⟨⟨Z1112,Z7419,Z1112,Z1112⟩,(R u109 Z2358 109),Z3496,Z5023⟩,⟨⟨Z1469,Z7628,Z1469,Z1469⟩,(R u113 Z2617 113),Z3825,(R Z5487 u86 86)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z6812,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u45 Z1892 45),(R u43 Z3018 43),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R Z773 u80 80),(R Z6997 u70 70),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u107 Z2228 107),Z3262,(R (R Z4870 u8 8) u72 72)⟩,⟨⟨(R Z1279 u26 26),Z7483,(R Z1279 u26 26),(R Z1279 u26 26)⟩,Z2435,Z3632,(R Z5216 u86 86)⟩,⟨⟨Z1572,Z7744,Z1572,Z1572⟩,(R u113 Z2720 113),Z3876,(R Z5584 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5685,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1588,Z7755,Z1588,Z1588⟩,Z2751,Z3883⟩,⟨⟨(R Z323 u8 8),Z6844,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1944,(R u107 Z3037 107),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7003 u70 70) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z2238 107),Z3276,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R u90 Z1341 90),(R Z7492 u94 94),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R Z2484 u80 80),Z3641,Z5256⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6042 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 (R u88 Z1660 88) 96),(R Z7786 u94 94),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,(R u120 Z2815 120),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z6869,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,(R Z1995 u70 70),Z3100,(R (R (R (R Z4784 u8 8) u72 72) u84 84) u86 86)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z7078,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u107 Z2274 107),(R u120 (R u96 Z3310 96) 120),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨Z1385,Z7552,Z1385,Z1385⟩,(R u49 Z2523 49),Z3719,(R (R Z5339 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6625,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1782,Z7829,Z1782,Z1782⟩,(R u120 (R u88 Z2885 88) 120),(R Z4294 u84 84)⟩,⟨⟨Z593,(R Z6932 u70 70),Z593,Z593⟩,Z2076,(R u109 Z3151 109),(R (R (R Z4806 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R Z7260 u94 94),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,(R u109 Z2326 109),Z3417,(R Z4959 u86 86)⟩,⟨⟨(R u90 Z1442 90),(R Z7600 u94 94),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u113 Z2558 113),Z3794,(R Z5445 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6780,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1876,(R u90 Z2976 90),Z4676⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z6961 u70 70),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,Z2178,(R Z3210 u94 94),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨Z1160,Z7452,Z1160,Z1160⟩,(R u109 Z2363 109),Z3517,Z5042⟩,⟨⟨Z1507,(R Z7701 u94 94),Z1507,Z1507⟩,(R Z2651 u56 56),Z3848,(R Z5529 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1592,Z7765,Z1592,Z1592⟩,(R Z2757 u56 56),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z6849 u94 94),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1955,Z3053,(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7008 u70 70) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2242,(R u96 Z3297 96),(R (R Z4881 u8 8) u72 72)⟩,⟨⟨(R u90 Z1348 90),(R Z7522 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u113 Z2506 113),Z3656,Z5262⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6088 u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7790 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2821 120),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u43 Z522 43),Z6873,(R u43 Z522 43),(R u43 Z522 43)⟩,Z2018,Z3105,(R (R (R Z4791 u8 8) u72 72) u84 84)⟩,⟨⟨Z993,Z7102,Z993,Z993⟩,(R u107 Z2278 107),Z3322,(R Z4922 u86 86)⟩,⟨⟨Z1407,Z7562,Z1407,Z1407⟩,(R u49 Z2528 49),Z3737,(R Z5368 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6721 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u107 Z1827 107),Z7848,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2902 49),(R Z4358 u86 86)⟩,⟨⟨(R Z616 u80 80),(R Z6938 u70 70),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u120 Z2087 120),Z3171,(R (R (R Z4811 u8 8) u72 72) u86 86)⟩,⟨⟨(R Z1094 u87 87),(R Z7402 u94 94),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u45 Z2331 45),Z3447,(R Z4965 u86 86)⟩,⟨⟨(R u96 (R u90 Z1451 90) 96),(R Z7604 u94 94),(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,(R u49 Z2579 49),Z3810,(R Z5449 u86 86)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6792,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1882,(R u90 Z2987 90),Z4704⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z6966 u70 70),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,Z2204,Z3232,(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1164,(R Z7457 u94 94),Z1164,Z1164⟩,(R u45 (R u43 Z2393 43) 45),Z3575,(R (R Z5194 u84 84) u87 87)⟩,⟨⟨(R Z1516 u94 94),(R Z7734 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u120 Z2665 120),Z3860,(R Z5563 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5791,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1604 96),(R Z7774 u94 94),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u120 Z2771 120),(R (R (R Z3992 u8 8) u72 72) u86 86)⟩,⟨⟨(R u1 Z417 1),(R Z6853 u94 94),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1964,Z3067,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z906,(R Z7023 u70 70),Z906,Z906⟩,(R u43 Z2247 43),(R u120 Z3301 120),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R Z7532 u94 94),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u113 Z2511 113),Z3682,Z5291⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6581 u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1742,(R Z7795 u94 94),Z1742,Z1742⟩,(R u120 (R u88 Z2875 88) 120),Z4092⟩,⟨⟨(R u107 Z548 107),Z6880,(R u107 Z548 107),(R u107 Z548 107)⟩,Z2046,(R u109 Z3134 109),(R (R (R Z4796 u8 8) u72 72) u84 84)⟩,⟨⟨Z1003,(R Z7139 u94 94),Z1003,Z1003⟩,(R u109 Z2313 109),Z3359,Z4932⟩,⟨⟨Z1411,(R Z7588 u94 94),Z1411,Z1411⟩,(R u113 Z2549 113),Z3759,(R Z5403 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z6726 u70 70),Z161,Z161⟩,Z1849,Z2947,Z4496⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z6943 u70 70),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R u45 (R u43 Z2103 43) 45),Z3181,(R (R (R Z4818 u8 8) u72 72) u87 87)⟩,⟨⟨Z1103,(R Z7414 u94 94),Z1103,Z1103⟩,(R u45 Z2337 45),Z3488,Z4997⟩,⟨⟨Z1466,Z7623,Z1466,Z1466⟩,(R u113 Z2605 113),Z3817,(R Z5481 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6802,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1888,Z2993,(R (R (R Z4735 u8 8) u72 72) u84 84)⟩,⟨⟨Z750,(R (R Z6992 u70 70) u94 94),Z750,Z750⟩,(R u43 Z2225 43),Z3258,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z1168,Z7475,Z1168,Z1168⟩,(R u109 (R u107 Z2419 107) 109),Z3601,(R Z5213 u86 86)⟩,⟨⟨(R (R Z1541 u26 26) u32 32),(R Z7738 u94 94),(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,(R u49 Z2694 49),Z3868,(R Z5578 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1611,(R Z7778 u94 94),Z1611,Z1611⟩,Z2787,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R Z483 u26 26),Z6859,(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1991 u70 70),Z3077,(R (R Z4779 u8 8) u72 72)⟩,⟨⟨Z959,(R Z7033 u70 70),Z959,Z959⟩,(R u43 Z2252 43),(R u96 Z3306 96),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z1361,(R Z7536 u94 94),Z1361,Z1361⟩,(R u113 Z2517 113),Z3710,(R (R Z5328 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6597 u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1778,Z7814,Z1778,Z1778⟩,(R u120 Z2880 120),(R Z4194 u86 86)⟩,⟨⟨Z559,(R (R Z6892 u70 70) u94 94),Z559,Z559⟩,Z2050,(R u109 Z3143 109),(R (R (R Z4801 u8 8) u72 72) u86 86)⟩,⟨⟨Z1044,Z7157,Z1044,Z1044⟩,(R u109 Z2321 109),Z3380,(R Z4951 u84 84)⟩,⟨⟨Z1423,Z7595,Z1423,Z1423⟩,(R u113 Z2554 113),Z3765,(R Z5415 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6738,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1858,(R Z2968 u26 26),Z4628⟩,⟨⟨(R u109 Z657 109),(R Z6951 u70 70),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2155,(R Z3206 u94 94),(R (R (R Z4823 u8 8) u72 72) u87 87)⟩,⟨⟨Z1113,Z7420,Z1113,Z1113⟩,(R u109 (R u78 Z2359 78) 109),Z3498,Z5024⟩,⟨⟨Z1471,Z7629,Z1471,Z1471⟩,Z2628,Z3830,(R Z5496 u86 86)⟩⟩,⟨⟨⟨(R Z272 u14 14),Z6814,(R Z272 u14 14),(R Z272 u14 14)⟩,(R u45 Z1898 45),(R u107 Z3028 107),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),(R Z6999 u70 70),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u107 Z2229 107),Z3264,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨(R u90 Z1281 90),Z7485,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u16 Z2455 16),Z3633,(R Z5219 u86 86)⟩,⟨⟨Z1584,Z7747,Z1584,Z1584⟩,(R u113 Z2725 113),Z3878,(R Z5585 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5700,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1589,Z7758,Z1589,Z1589⟩,Z2754,Z3884⟩,⟨⟨Z341,Z6845,Z341,Z341⟩,Z1946,(R u107 Z3042 107),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7004 u70 70) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z2239 107),(R u120 Z3292 120),(R (R Z4877 u8 8) u72 72)⟩,⟨⟨(R u90 Z1342 90),Z7493,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R Z2485 u80 80),Z3649,Z5257⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6044 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 (R u88 Z1669 88) 96),(R Z7787 u94 94),(R u96 (R u88 Z1669 88) 96),(R u96 (R u88 Z1669 88) 96)⟩,(R u120 Z2816 120),(R (R Z4029 u8 8) u72 72)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z6870,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z1996,Z3101,(R (R (R (R Z4785 u8 8) u72 72) u84 84) u87 87)⟩,⟨⟨(R Z988 u87 87),Z7082,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 Z2275 107),Z3317,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z1388,Z7553,Z1388,Z1388⟩,(R u49 Z2524 49),Z3721,(R Z5352 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6716 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u43 Z1789 43),Z7832,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 (R u88 Z2886 88) 120),(R Z4338 u86 86)⟩,⟨⟨Z605,(R Z6933 u70 70),Z605,Z605⟩,(R u120 Z2078 120),Z3153,(R (R (R Z4807 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R Z7264 u94 94),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,(R u109 Z2327 109),Z3418,(R Z4961 u86 86)⟩,⟨⟨(R u96 Z1445 96),(R Z7601 u94 94),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2575,Z3795,(R Z5446 u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6783,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1878,(R u90 Z2979 90),Z4692⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z6962 u70 70) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,Z2201,Z3211,(R (R Z4844 u8 8) u72 72)⟩,⟨⟨Z1161,(R Z7453 u94 94),Z1161,Z1161⟩,(R u109 (R u78 Z2364 78) 109),Z3521,Z5046⟩,⟨⟨(R Z1513 u94 94),(R Z7704 u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,Z2652,Z3854,(R Z5537 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5744,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1599 96),(R Z7771 u94 94),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2759,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z6850 u94 94),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z1956,Z3057,(R (R (R Z4768 u8 8) u72 72) u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7012 u70 70),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2243 43),(R u120 Z3298 120),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R u90 Z1349 90),Z7525,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u113 Z2507 113),Z3671,Z5263⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6316 u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7791 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2869 120),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u43 Z531 43),Z6877,(R u43 Z531 43),(R u43 Z531 43)⟩,Z2022,(R u45 Z3108 45),(R (R (R Z4792 u8 8) u72 72) u84 84)⟩,⟨⟨Z997,(R Z7128 u94 94),Z997,Z997⟩,(R u45 Z2307 45),Z3326,Z4928⟩,⟨⟨Z1408,Z7566,Z1408,Z1408⟩,(R u49 Z2529 49),Z3739,(R Z5392 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6722 u70 70) u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u107 Z1828 107),Z7851,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2924 113),(R Z4360 u86 86)⟩,⟨⟨(R Z617 u80 80),(R Z6940 u70 70),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u120 Z2089 120),Z3173,(R (R (R Z4812 u8 8) u72 72) u86 86)⟩,⟨⟨Z1100,Z7405,Z1100,Z1100⟩,(R u45 Z2332 45),Z3462,(R Z4968 u87 87)⟩,⟨⟨(R u96 (R u90 Z1452 90) 96),Z7607,(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,(R u49 Z2587 49),Z3811,(R Z5452 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6796,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1884,(R u90 Z2988 90),Z4708⟩,⟨⟨Z724,(R Z6967 u70 70),Z724,Z724⟩,Z2206,Z3234,(R (R Z4851 u8 8) u72 72)⟩,⟨⟨Z1165,(R Z7458 u94 94),Z1165,Z1165⟩,(R u45 (R u43 Z2394 43) 45),Z3581,(R Z5196 u84 84)⟩,⟨⟨(R Z1517 u94 94),(R Z7735 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u120 Z2671 120),Z3861,(R Z5564 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1605 96),(R Z7775 u94 94),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u120 Z2772 120),(R (R (R Z3996 u8 8) u72 72) u87 87)⟩,⟨⟨(R u65 Z434 65),(R Z6854 u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1970,Z3070,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R Z908 u26 26),(R Z7026 u70 70),(R Z908 u26 26),(R Z908 u26 26)⟩,(R u43 Z2248 43),(R u96 Z3303 96),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1356 90) u94 94),(R Z7533 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u113 Z2513 113),Z3684,Z5302⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6585 u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1754,(R Z7796 u94 94),Z1754,Z1754⟩,(R u120 (R u88 Z2876 88) 120),Z4102⟩,⟨⟨(R u107 Z551 107),Z6883,(R u107 Z551 107),(R u107 Z551 107)⟩,Z2047,(R u109 Z3137 109),(R (R (R Z4797 u8 8) u72 72) u84 84)⟩,⟨⟨Z1004,(R Z7140 u94 94),Z1004,Z1004⟩,(R u109 Z2315 109),Z3372,(R Z4941 u84 84)⟩,⟨⟨Z1413,Z7589,Z1413,Z1413⟩,(R u113 Z2551 113),Z3760,(R Z5409 u84 84)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6727 u70 70),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1850,Z2949,Z4508⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z6945 u70 70),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R u109 (R u107 Z2129 107) 109),Z3183,(R (R (R Z4819 u8 8) u72 72) u87 87)⟩,⟨⟨Z1104,Z7417,Z1104,Z1104⟩,(R u109 Z2356 109),Z3491,Z5007⟩,⟨⟨Z1467,Z7624,Z1467,Z1467⟩,(R u113 Z2614 113),Z3818,(R Z5482 u86 86)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z6808,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,Z1889,(R u43 Z3005 43),(R (R (R Z4736 u8 8) u72 72) u86 86)⟩,⟨⟨Z764,(R Z6994 u70 70),Z764,Z764⟩,(R u107 Z2226 107),Z3260,(R (R Z4868 u8 8) u72 72)⟩,⟨⟨(R Z1275 u26 26),Z7479,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u109 (R u107 Z2420 107) 109),Z3604,(R Z5214 u86 86)⟩,⟨⟨(R (R (R Z1542 u14 14) u26 26) u32 32),(R Z7739 u94 94),(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,(R u113 Z2708 113),Z3874,(R Z5579 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1614,(R Z7781 u94 94),Z1614,Z1614⟩,Z2807,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6863,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R Z1992 u70 70),Z3080,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z960,(R Z7036 u70 70),Z960,Z960⟩,(R u107 Z2269 107),(R u120 Z3307 120),(R (R Z4893 u8 8) u72 72)⟩,⟨⟨Z1362,(R Z7537 u94 94),Z1362,Z1362⟩,(R u113 Z2518 113),Z3713,(R (R Z5335 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6598 u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1779,Z7822,Z1779,Z1779⟩,(R u120 (R u88 Z2881 88) 120),(R Z4196 u86 86)⟩,⟨⟨(R u16 Z577 16),(R Z6893 u70 70),(R u16 Z577 16),(R u16 Z577 16)⟩,Z2051,(R u109 Z3145 109),(R (R (R Z4802 u8 8) u72 72) u86 86)⟩,⟨⟨Z1063,Z7169,Z1063,Z1063⟩,(R u109 Z2323 109),Z3390,(R Z4954 u86 86)⟩,⟨⟨Z1433,Z7596,Z1433,Z1433⟩,(R u113 Z2555 113),Z3767,(R Z5416 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z6739 u94 94),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1862,(R Z2970 u26 26),Z4640⟩,⟨⟨(R u109 Z659 109),(R Z6953 u70 70),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2175,(R Z3207 u94 94),(R (R (R Z4824 u8 8) u72 72) u87 87)⟩,⟨⟨Z1114,Z7422,Z1114,Z1114⟩,(R u109 Z2360 109),Z3500,Z5028⟩,⟨⟨Z1477,Z7630,Z1477,Z1477⟩,Z2648,Z3842,(R Z5501 u86 86)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z6833,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,(R u109 Z1918 109),(R u107 Z3031 107),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R Z775 u80 80),(R Z7000 u70 70),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u107 Z2230 107),Z3265,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z1306,Z7488,Z1306,Z1306⟩,Z2456,Z3635,(R Z5226 u87 87)⟩,⟨⟨Z1585,Z7750,Z1585,Z1585⟩,(R u113 Z2726 113),Z3880,(R Z5586 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15256 ok15256)
