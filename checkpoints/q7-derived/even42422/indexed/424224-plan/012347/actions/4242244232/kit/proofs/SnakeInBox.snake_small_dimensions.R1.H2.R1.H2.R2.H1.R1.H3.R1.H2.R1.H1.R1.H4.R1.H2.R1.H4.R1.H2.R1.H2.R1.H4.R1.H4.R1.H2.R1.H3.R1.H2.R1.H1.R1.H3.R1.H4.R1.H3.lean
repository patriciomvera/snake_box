import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s37089 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 8989227831901374) (lf 12114506833940) (lf 3589)) (node (lf 25677346447) (lf 14182426123294) (lf 25677346447) (lf 25677346447)) (node (lf 16257413673) (lf 15414394371100) (lf 16257413673) (lf 16257413673)) (node (lf 111193) (lf 8739906291539008) (lf 111193) (lf 111193))) (node (node (lf 4758337233296296964) (lf 202021) (lf 27959271480) (lf 4758337233296296964)) (node (lf 7663276583) (lf 17480968371258) (lf 7663276583) (lf 7663276583)) (node (lf 17062723119) (lf 7470927861274654) (lf 17062723119) (lf 17062723119)) (node (lf 58983) (lf 16383600024618) (lf 58983) (lf 58983))) (node (node (lf 7258857692533894) (lf 216393) (lf 12941557526566) (lf 7258857692533894)) (node (lf 14645748269) (lf 7048438636105744) (lf 14645748269) (lf 14645748269)) (node (lf 60658375) (lf 8950047231737896) (lf 60658375) (lf 60658375)) (node (lf 33481411241) (lf 8175711867140104) (lf 33481411241) (lf 33481411241))) (node (node (lf 55915157) (lf 201607) (lf 31166877752) (lf 55915157)) (node (lf 46488233) (lf 6063277284020248) (lf 46488233) (lf 46488233)) (node (lf 13040393801) (lf 17067426214958) (lf 13040393801) (lf 13040393801)) (node (lf 127733) (lf 7328538956933134) (lf 127733) (lf 127733)))) (node (node (node (lf 75403) (lf 209815) (lf 22053679140) (lf 75403)) (node (lf 30249665169) (lf 17065021599784) (lf 30249665169) (lf 30249665169)) (node (lf 16525325875) (lf 13766999693340) (lf 16525325875) (lf 16525325875)) (node (lf 59093657) (lf 8951426721556558) (lf 59093657) (lf 59093657))) (node (node (lf 7048439728771718) (lf 208171) (lf 15970877886544) (lf 7048439728771718)) (node (lf 5335924988247821320) (lf 15420862808142) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 34276212383) (lf 8949358694788126) (lf 34276212383) (lf 34276212383)) (node (lf 117349) (lf 6694669693491208) (lf 117349) (lf 117349))) (node (node (lf 9573450028423176) (lf 221527) (lf 12117473255466) (lf 9573450028423176)) (node (lf 23801973389) (lf 14587878464528) (lf 23801973389) (lf 23801973389)) (node (lf 5912387943877871624) (lf 17065547160620) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61707947) (lf 12116139466764) (lf 61707947) (lf 61707947))) (node (node (lf 48053911) (lf 12528860032016) (lf 48053911) (lf 48053911)) (node (lf 48064147) (lf 7470927055968280) (lf 48064147) (lf 48064147)) (node (lf 54891153) (lf 15421642156078) (lf 54891153) (lf 54891153)) (node (lf 66973427) (lf 11289081432078) (lf 66973427) (lf 66973427)))) (node (node (node (lf 18106885) (lf 206095) (lf 14315973287974) (lf 18106885)) (node (lf 10276865685341188) (lf 17065558470700) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 6697975103968410) (lf 13219120837660) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128735) (lf 14527762571272) (lf 128735) (lf 128735))) (node (node (lf 7118946179815563) (lf 214327) (lf 8174478674646052) (lf 7118946179815563)) (node (lf 87595) (lf 17488075881592) (lf 87595) (lf 87595)) (node (lf 17071665) (lf 8951420279105566) (lf 17071665) (lf 17071665)) (node (lf 60132005) (lf 12940772145160) (lf 60132005) (lf 60132005))) (node (node (lf 23794621065) (lf 207203) (lf 6626917657633840) (lf 23794621065)) (node (lf 8468585999) (lf 7261194137665552) (lf 8468585999) (lf 8468585999)) (node (lf 8177645701663880) (lf 7050091661656108) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770895) (lf 6696319497816076) (lf 62770895) (lf 62770895))) (node (node (lf 21649238665) (lf 12528862129176) (lf 21649238665) (lf 21649238665)) (node (lf 32798500004) (lf 8738251655375896) (lf 32798500004) (lf 32798500004)) (node (lf 15727897109) (lf 7895480012938294) (lf 15727897109) (lf 15727897109)) (node (lf 33484826856) (lf 14312731078670) (lf 33484826856) (lf 33484826856)))) (node (node (node (lf 37556871) (lf 218393) (lf 12942925920304) (lf 37556871)) (node (lf 5299825134215644166) (lf 15417633194038) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 49641133) (lf 17070915889180) (lf 49641133) (lf 49641133)) (node (lf 114383) (lf 15349719267364) (lf 114383) (lf 114383))) (node (node (lf 73231) (lf 211265) (lf 12941301676068) (lf 73231)) (node (lf 16105366963338) (lf 13763241588752) (lf 16105366963338) (lf 16105366963338)) (node (lf 102083) (lf 14178781256744) (lf 102083) (lf 102083)) (node (lf 8671741968485542) (lf 6626362533106696) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13383187) (lf 218023) (lf 8598067143015472) (lf 13383187)) (node (lf 8737021485) (lf 8953892301238288) (lf 8737021485) (lf 8737021485)) (node (lf 106063) (lf 8740315924047916) (lf 106063) (lf 106063)) (node (lf 65923827) (lf 6626912825795596) (lf 65923827) (lf 65923827))) (node (node (lf 12803069781130) (lf 26222821404) (lf 12803069781130) (lf 12803069781130)) (node (lf 25683650199) (lf 8739488605966360) (lf 25683650199) (lf 25683650199)) (node (lf 42567) (lf 7473268081597498) (lf 42567) (lf 42567)) (node (lf 65923773) (lf 13490531108884) (lf 65923773) (lf 65923773))))) (node (node (node (node (lf 9735) (lf 31769153) (lf 14313536385044) (lf 9735)) (node (lf 7824008820896910) (lf 17063668106782) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 10985779033828392) (lf 22560657436) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 25473609) (lf 8951424842508352) (lf 25473609) (lf 25473609))) (node (node (lf 22720877191) (lf 197927) (lf 13081975487548) (lf 22720877191)) (node (lf 14107824679) (lf 15418975371328) (lf 14107824679) (lf 14107824679)) (node (lf 17062196791) (lf 12528165346334) (lf 17062196791) (lf 17062196791)) (node (lf 118501) (lf 29976746032) (lf 118501) (lf 118501))) (node (node (lf 14177456166022) (lf 215375) (lf 6697972254930982) (lf 14177456166022)) (node (lf 14641547789) (lf 11839089432592) (lf 14641547789) (lf 14641547789)) (node (lf 102985) (lf 8740315387177000) (lf 102985) (lf 102985)) (node (lf 33481396905) (lf 7331836686534664) (lf 33481396905) (lf 33481396905))) (node (node (lf 6565395) (lf 213375) (lf 13494278719548) (lf 6565395)) (node (lf 25950507665) (lf 6766964731039768) (lf 25950507665) (lf 25950507665)) (node (lf 23102650358800) (lf 14594320924718) (lf 23102650358800) (lf 23102650358800)) (node (lf 125669) (lf 12116139991054) (lf 125669) (lf 125669)))) (node (node (node (lf 99987) (lf 198921) (lf 14315704852516) (lf 99987)) (node (lf 15418974878864) (lf 12530072972332) (lf 15418974878864) (lf 15418974878864)) (node (lf 5660817894048289818) (lf 17065547159580) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8741146621743256) (lf 8741145926484052) (lf 8741146621743256) (lf 8741146621743256))) (node (node (lf 7084555) (lf 198961) (lf 32791128172) (lf 7084555)) (node (lf 23800925833) (lf 15421659725908) (lf 23800925833) (lf 23800925833)) (node (lf 34275683999) (lf 8949633572697118) (lf 34275683999) (lf 34275683999)) (node (lf 27576869) (lf 7328125834763272) (lf 27576869) (lf 27576869))) (node (node (lf 9575653213214728) (lf 218459) (lf 22845354026) (lf 9575653213214728)) (node (lf 12942929384612) (lf 6556819495873552) (lf 12942929384612) (lf 12942929384612)) (node (lf 31327621829) (lf 7049404466883628) (lf 31327621829) (lf 31327621829)) (node (lf 25028547102764) (lf 13078212148236) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 7656975893) (lf 14590444349456) (lf 7656975893) (lf 7656975893)) (node (lf 8527424342803602) (lf 12527360039960) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 59089609) (lf 17484844941358) (lf 59089609) (lf 59089609)) (node (lf 64868023) (lf 8385307078052878) (lf 64868023) (lf 64868023)))) (node (node (node (lf 51712645) (lf 215313) (lf 12254925841450) (lf 51712645)) (node (lf 10280714512909316) (lf 26220194862) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8809037429298330) (lf 13769684058140) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128715) (lf 14522663851022) (lf 128715) (lf 128715))) (node (node (lf 9431338016052228) (lf 201017) (lf 6697147352768548) (lf 9431338016052228)) (node (lf 14373639691) (lf 6062176698642448) (lf 14373639691) (lf 14373639691)) (node (lf 17068593) (lf 11842310658088) (lf 17068593) (lf 17068593)) (node (lf 29150791) (lf 16789062871048) (lf 29150791) (lf 29150791))) (node (node (lf 28097979021) (lf 204137) (lf 13080339181616) (lf 28097979021)) (node (lf 6319525391) (lf 8950044010512400) (lf 6319525391) (lf 6319525391)) (node (lf 120523) (lf 8738941534502956) (lf 120523) (lf 120523)) (node (lf 62771889) (lf 6626088192068620) (lf 62771889) (lf 62771889))) (node (node (lf 14864921996436) (lf 15415080173592) (lf 14864921996436) (lf 14864921996436)) (node (lf 93751) (lf 7260782894543896) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 8741141899952182) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484296408) (lf 7331287736023054) (lf 33484296408) (lf 33484296408)))) (node (node (node (lf 43851399) (lf 215325) (lf 15966582919216) (lf 43851399)) (node (lf 31052354215) (lf 17479217511478) (lf 31052354215) (lf 31052354215)) (node (lf 99005) (lf 17488066179100) (lf 99005) (lf 99005)) (node (lf 12391577405141072) (lf 15349719791654) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 6316367371) (lf 219457) (lf 8388196248887332) (lf 6316367371)) (node (lf 6588487181) (lf 17061789054992) (lf 6588487181) (lf 6588487181)) (node (lf 5840189336398889988) (lf 17477328722984) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408839208) (lf 6626774849970184) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 7400970914441363) (lf 205173) (lf 8175717504284722) (lf 7400970914441363)) (node (lf 8737021457) (lf 13214557419544) (lf 8737021457) (lf 8737021457)) (node (lf 6020685853485732934) (lf 8953896059334700) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 125557) (lf 18818822156) (lf 125557) (lf 125557))) (node (node (lf 9998691925767188) (lf 28496930844) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 13081309170838) (lf 7895888303269912) (lf 13081309170838) (lf 13081309170838)) (node (lf 111315) (lf 8740317803096122) (lf 111315) (lf 111315)) (node (lf 65661116) (lf 16789066016788) (lf 65661116) (lf 65661116))))) (node (node (node (node (lf 71301) (lf 199939) (lf 8387369467676692) (lf 71301)) (node (lf 25946308249) (lf 17476666063902) (lf 25946308249) (lf 25946308249)) (node (lf 10985779033821208) (lf 14178781253660) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 23368217) (lf 8951013599386696) (lf 23368217) (lf 23368217))) (node (node (lf 22722974341) (lf 208167) (lf 25274931260) (lf 22722974341)) (node (lf 14105727525) (lf 17480559688768) (lf 14105727525) (lf 14105727525)) (node (lf 8470158879) (lf 15414394379294) (lf 8470158879) (lf 8470158879)) (node (lf 124647) (lf 29979891772) (lf 124647) (lf 124647))) (node (node (lf 10876100109) (lf 211285) (lf 12941570111526) (lf 10876100109)) (node (lf 5408123594653059084) (lf 7048713514014736) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 14114132549) (lf 8953895522463784) (lf 14114132549) (lf 14114132549)) (node (lf 28628523) (lf 8599298724896776) (lf 28628523) (lf 28628523))) (node (node (lf 14433815) (lf 221567) (lf 15968179900476) (lf 14433815)) (node (lf 13217941246096) (lf 8737289582694424) (lf 13217941246096) (lf 13217941246096)) (node (lf 54894225) (lf 14595394670638) (lf 54894225) (lf 54894225)) (node (lf 33354359) (lf 14315163262990) (lf 33354359) (lf 33354359)))) (node (node (node (lf 5509637) (lf 208137) (lf 16789606033444) (lf 5509637)) (node (lf 22051) (lf 13217267744812) (lf 22051) (lf 22051)) (node (lf 25416263339) (lf 27669322780) (lf 25416263339) (lf 25416263339)) (node (lf 63069) (lf 28364553770) (lf 63069) (lf 63069))) (node (node (lf 37558923) (lf 197939) (lf 8385310030842916) (lf 37558923)) (node (lf 31319216805) (lf 17483244043348) (lf 31319216805) (lf 31319216805)) (node (lf 17480567059614) (lf 7894514719031326) (lf 17480567059614) (lf 17480567059614)) (node (lf 30722629) (lf 7328538151626760) (lf 30722629) (lf 30722629))) (node (node (lf 28089589389) (lf 213345) (lf 8175716430542890) (lf 28089589389)) (node (lf 12942929381516) (lf 8738250581634064) (lf 12942929381516) (lf 12942929381516)) (node (lf 31325522569) (lf 8738254339730476) (lf 31325522569) (lf 31325522569)) (node (lf 122479) (lf 21511591948) (lf 122479) (lf 122479))) (node (node (lf 9855475836790792) (lf 17064345530384) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 47008405) (lf 14588952206360) (lf 47008405) (lf 47008405)) (node (lf 108115) (lf 7894105623393334) (lf 108115) (lf 108115)) (node (lf 16271594041) (lf 11701398295566) (lf 16271594041) (lf 16271594041)))) (node (node (node (lf 43330181) (lf 202005) (lf 13491876431914) (lf 43330181)) (node (lf 60117669) (lf 30115938350) (lf 60117669) (lf 60117669)) (node (lf 8740173341) (lf 17068231524380) (lf 8740173341) (lf 8740173341)) (node (lf 25475669) (lf 29973626916) (lf 25475669) (lf 25475669))) (node (node (lf 23257750155) (lf 212283) (lf 12941289091108) (lf 23257750155)) (node (lf 5372024290913567754) (lf 7891764060893200) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25954181793) (lf 7048716735240232) (lf 25954181793) (lf 25954181793)) (node (lf 64869095) (lf 8385168833792008) (lf 64869095) (lf 64869095))) (node (node (lf 28097987217) (lf 200045) (lf 6697973597108272) (lf 28097987217)) (node (lf 14910510607) (lf 7473262444452880) (lf 14910510607) (lf 14910510607)) (node (lf 54892173) (lf 7895066353897516) (lf 54892173) (lf 54892173)) (node (lf 62509232) (lf 11701116228620) (lf 62509232) (lf 62509232))) (node (node (lf 79387) (lf 17476664491032) (lf 79387) (lf 79387)) (node (lf 8470687271) (lf 8949632767390744) (lf 8470687271) (lf 8470687271)) (node (lf 16796599297220) (lf 7261199774810170) (lf 16796599297220) (lf 16796599297220)) (node (lf 32302651) (lf 11291507836948) (lf 32302651) (lf 32302651)))) (node (node (node (lf 70153) (lf 210207) (lf 12943194355762) (lf 70153)) (node (lf 15828072088710) (lf 14182433463354) (lf 15828072088710) (lf 15828072088710)) (node (lf 8740697655) (lf 8737290388000798) (lf 8740697655) (lf 8740697655)) (node (lf 30257295520) (lf 14525087119402) (lf 30257295520) (lf 30257295520))) (node (node (lf 4866634042318787590) (lf 200005) (lf 6626366559638566) (lf 4866634042318787590)) (node (lf 14641550885) (lf 6766276462525456) (lf 14641550885) (lf 14641550885)) (node (lf 52791941) (lf 8949360036965416) (lf 52791941) (lf 52791941)) (node (lf 12674634408300584) (lf 7330599735944200) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 3898878469) (lf 211321) (lf 13081949796408) (lf 3898878469)) (node (lf 8737018385) (lf 17475181230104) (lf 8737018385) (lf 8737018385)) (node (lf 6020685853350202382) (lf 14180660309038) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 13096848487663700) (lf 8175712404011020) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 10069194215795726) (lf 33337176092) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 16930540702870) (lf 8952244107526168) (lf 16930540702870) (lf 16930540702870)) (node (lf 111255) (lf 8953897938382906) (lf 111255) (lf 111255)) (node (lf 6885977045520137278) (lf 6626089265810452) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 71303) (lf 205711) (lf 11429486808100) (lf 71303)) (node (lf 30249665183) (lf 12529536101416) (lf 30249665183) (lf 30249665183)) (node (lf 8202774059) (lf 23097530396) (lf 8202774059) (lf 8202774059)) (node (lf 65385173) (lf 8952250549977160) (lf 65385173) (lf 65385173))) (node (node (lf 27022144137) (lf 199979) (lf 14319999819844) (lf 27022144137)) (node (lf 7663276553) (lf 15420057501768) (lf 7663276553) (lf 7663276553)) (node (lf 25954186935) (lf 6767927609027614) (lf 25954186935) (lf 25954186935)) (node (lf 120515) (lf 11013942417416) (lf 120515) (lf 120515))) (node (node (lf 6581131785) (lf 210263) (lf 15965227110438) (lf 6581131785)) (node (lf 25412589221) (lf 8737563386861584) (lf 25412589221) (lf 25412589221)) (node (lf 14114132489) (lf 13766999694380) (lf 14114132489) (lf 14114132489)) (node (lf 65920747) (lf 6624851241478156) (lf 65920747) (lf 65920747))) (node (node (lf 48050839) (lf 26210220048) (lf 16383181641808) (lf 48050839)) (node (lf 10774259678340642) (lf 6556133374842904) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 30253883025) (lf 14596199980078) (lf 30253883025) (lf 30253883025)) (node (lf 65400563) (lf 5851894829828110) (lf 65400563) (lf 65400563)))) (node (node (node (lf 9705989) (lf 204045) (lf 22322114598) (lf 9705989)) (node (lf 87715) (lf 14591657289772) (lf 87715) (lf 87715)) (node (lf 25684698795) (lf 12806265531420) (lf 25684698795) (lf 25684698795)) (node (lf 63051) (lf 18278543368) (lf 63051) (lf 63051))) (node (node (lf 44899979) (lf 207155) (lf 6626366291203108) (lf 44899979)) (node (lf 15966585310372) (lf 17484844941347) (lf 15966585310372) (lf 15966585310372)) (node (lf 8740698681) (lf 8739901728136222) (lf 8740698681) (lf 8740698681)) (node (lf 61196997) (lf 11703821554696) (lf 61196997) (lf 61196997))) (node (node (lf 23798817423) (lf 220075) (lf 14316496527402) (lf 23798817423)) (node (lf 14911036971) (lf 7894100523119632) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701663940) (lf 7471891813004332) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12885122300288046) (lf 6203738284902412) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 9857679021583368) (lf 21917349912) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 64322213) (lf 6556820569615384) (lf 64322213) (lf 64322213)) (node (lf 124627) (lf 8738942876680246) (lf 124627) (lf 124627)) (node (lf 31773241) (lf 6626913094231054) (lf 31773241) (lf 31773241)))) (node (node (node (lf 3936775) (lf 211225) (lf 16378094476330) (lf 3936775)) (node (lf 85543) (lf 13218609922102) (lf 85543) (lf 85543)) (node (lf 21723960603692) (lf 17481623703580) (lf 21723960603692) (lf 21723960603692)) (node (lf 48719) (lf 55394412) (lf 48719) (lf 48719))) (node (node (lf 38083205) (lf 199997) (lf 6697971986495524) (lf 38083205)) (node (lf 12804953031818) (lf 11839088900112) (lf 12804953031818) (lf 12804953031818)) (node (lf 25953919136) (lf 8737566608087080) (lf 25953919136) (lf 25953919136)) (node (lf 62770887) (lf 7329775102217224) (lf 62770887) (lf 62770887))) (node (node (lf 7330465535302792) (lf 209261) (lf 12942912288816) (lf 7330465535302792)) (node (lf 14914706959) (lf 8740312165951504) (lf 14914706959) (lf 14914706959)) (node (lf 27970341004) (lf 7895478670761004) (lf 27970341004) (lf 27970341004)) (node (lf 60924080) (lf 12113433092108) (lf 60924080) (lf 60924080))) (node (node (lf 41760403) (lf 26217568284) (lf 41760403) (lf 41760403)) (node (lf 5588619561984091158) (lf 7894513913724952) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16796195850388) (lf 8950049647657018) (lf 16796195850388) (lf 16796195850388)) (node (lf 128699) (lf 12253580518420) (lf 128699) (lf 128699)))) (node (node (node (lf 9808654857) (lf 218399) (lf 15966851354674) (lf 9808654857)) (node (lf 6587436581) (lf 15419384053818) (lf 6587436581) (lf 6587436581)) (node (lf 8740695599) (lf 6556134180149278) (lf 8740695599) (lf 8740695599)) (node (lf 54885) (lf 14527771484202) (lf 54885) (lf 54885))) (node (node (lf 27824824975) (lf 209221) (lf 6697147621204006) (lf 27824824975)) (node (lf 8200149541) (lf 8947707548285968) (lf 8200149541) (lf 8200149541)) (node (lf 101959) (lf 8949634914874408) (lf 101959) (lf 101959)) (node (lf 33481412265) (lf 16785836371976) (lf 33481412265) (lf 33481412265))) (node (node (lf 9716662359303172) (lf 217465) (lf 25261275192) (lf 9716662359303172)) (node (lf 10700453750265872) (lf 7469964983286808) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 8389164252632206) (lf 17479207775278) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64349909) (lf 15961737449484) (lf 64349909) (lf 64349909))) (node (node (lf 5155429569463331854) (lf 13423424854046) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7664849433) (lf 12528165338140) (lf 7664849433) (lf 7664849433)) (node (lf 126663) (lf 8739493974675520) (lf 126663) (lf 126663)) (node (lf 17557085609182) (lf 6907839122527252) (lf 17557085609182) (lf 17557085609182)))))) (node (node (node (node (node (lf 5637) (lf 33354337) (lf 6626776460582932) (lf 5637)) (node (lf 25677344399) (lf 14590448019486) (lf 25677344399) (lf 25677344399)) (node (lf 16257413657) (lf 17063668104220) (lf 16257413657) (lf 16257413657)) (node (lf 25473621) (lf 8951012525644864) (lf 25473621) (lf 25473621))) (node (node (lf 4758337233298133510) (lf 204069) (lf 31180509240) (lf 4758337233298133510)) (node (lf 6587436553) (lf 14182024780864) (lf 6587436553) (lf 6587436553)) (node (lf 17062723103) (lf 7893140329486366) (lf 17062723103) (lf 17062723103)) (node (lf 58987) (lf 16795916888106) (lf 58987) (lf 58987))) (node (node (lf 14175577117830) (lf 221513) (lf 13078997004326) (lf 14175577117830)) (node (lf 14642600461) (lf 7892863572529168) (lf 14642600461) (lf 14642600461)) (node (lf 60661447) (lf 7261747114709032) (lf 60661447) (lf 60661447)) (node (lf 65393353) (lf 12937543579656) (lf 65393353) (lf 65393353))) (node (node (lf 55913093) (lf 213919) (lf 8175856285416508) (lf 55913093)) (node (lf 25950509713) (lf 11565285265432) (lf 25950509713) (lf 25950509713)) (node (lf 10892382737) (lf 17479744648238) (lf 10892382737) (lf 10892382737)) (node (lf 33484557013) (lf 11291506264078) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 83595) (lf 213919) (lf 12941315307556) (lf 83595)) (node (lf 13215790084240) (lf 17065010300456) (lf 13215790084240) (lf 13215790084240)) (node (lf 5658706694147429402) (lf 14179318126620) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 65385161) (lf 8741145121177678) (lf 65385161) (lf 65385161))) (node (node (lf 7048439728771716) (lf 216365) (lf 16795511613520) (lf 7048439728771716)) (node (lf 23800925861) (lf 17070130262094) (lf 23800925861) (lf 23800925861)) (node (lf 25684700831) (lf 6768202486936606) (lf 25684700831) (lf 25684700831)) (node (lf 28627557) (lf 7327988395808776) (lf 28627557) (lf 28627557))) (node (node (lf 9575649051678728) (lf 210267) (lf 12254912209962) (lf 9575649051678728)) (node (lf 25413638797) (lf 15412515331088) (lf 25413638797) (lf 25413638797)) (node (lf 31325523653) (lf 17477865593900) (lf 31325523653) (lf 31325523653)) (node (lf 17211874710698) (lf 12253578421260) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 48049799) (lf 13425300239376) (lf 48049799) (lf 48049799)) (node (lf 63794867) (lf 7893139524179992) (lf 63794867) (lf 63794867)) (node (lf 115409) (lf 17070915889198) (lf 115409) (lf 115409)) (node (lf 64874167) (lf 8385169639098382) (lf 64874167) (lf 64874167)))) (node (node (node (lf 37032581) (lf 208143) (lf 15965240741926) (lf 37032581)) (node (lf 10280714513697314) (lf 17068647837740) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8809175004832938) (lf 15418152481820) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 108235) (lf 14311929716744) (lf 108235) (lf 108235))) (node (node (lf 72205) (lf 217399) (lf 11704351085604) (lf 72205)) (node (lf 7931189803) (lf 17488084270200) (lf 7931189803) (lf 7931189803)) (node (lf 8740172337) (lf 8741138678726686) (lf 8740172337) (lf 8740172337)) (node (lf 118375) (lf 13490527963144) (lf 118375) (lf 118375))) (node (node (lf 28089588361) (lf 199017) (lf 6697286402335792) (lf 28089588361)) (node (lf 14914708015) (lf 7472300371771408) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701662856) (lf 7261197895761964) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 66969295) (lf 8174063136557068) (lf 66969295) (lf 66969295))) (node (node (lf 29167530633) (lf 13425302336536) (lf 29167530633) (lf 29167530633)) (node (lf 32798499988) (lf 8949357889481752) (lf 32798499988) (lf 32798499988)) (node (lf 15725791765) (lf 7895892329801782) (lf 15725791765) (lf 15725791765)) (node (lf 33484826840) (lf 16374323245070) (lf 33484826840) (lf 33484826840)))) (node (node (node (lf 39654023) (lf 220441) (lf 13080364874800) (lf 39654023)) (node (lf 5299825683971458054) (lf 15419383005238) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 96955) (lf 17483234322460) (lf 96955) (lf 96955)) (node (lf 130783) (lf 29973600292) (lf 130783) (lf 130783))) (node (node (lf 6316368399) (lf 213313) (lf 8386821859342372) (lf 6316368399)) (node (lf 88621) (lf 14175560022032) (lf 88621) (lf 88621)) (node (lf 104131) (lf 14591099690024) (lf 104131) (lf 104131)) (node (lf 119401) (lf 6696731277808648) (lf 119401) (lf 119401))) (node (node (lf 39660179) (lf 199029) (lf 13492668106800) (lf 39660179)) (node (lf 6589012497) (lf 11565283686424) (lf 6589012497) (lf 6589012497)) (node (lf 10892381711) (lf 8951422158153772) (lf 10892381711) (lf 10892381711)) (node (lf 64349875) (lf 12250885678092) (lf 64349875) (lf 64349875))) (node (node (lf 8194894349) (lf 26886311964) (lf 8194894349) (lf 8194894349)) (node (lf 24608853655) (lf 7473263518194712) (lf 24608853655) (lf 24608853655)) (node (lf 36375) (lf 8739905486232634) (lf 36375) (lf 36375)) (node (lf 128244) (lf 14315164835860) (lf 128244) (lf 128244))))) (node (node (node (node (lf 9739) (lf 51572699200) (lf 6909076073117716) (lf 9739)) (node (lf 7824008820894862) (lf 17064349200414) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 10985779033828376) (lf 12529507520540) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 31769177) (lf 8741143242129472) (lf 31769177) (lf 31769177))) (node (node (lf 22722974343) (lf 200999) (lf 13494292351036) (lf 22722974343)) (node (lf 14103629321) (lf 15419385626688) (lf 14103629321) (lf 14103629321)) (node (lf 8471207455) (lf 12803044301854) (lf 8471207455) (lf 8471207455)) (node (lf 120549) (lf 28369254456) (lf 120549) (lf 120549))) (node (node (lf 74257) (lf 216399) (lf 6909078489036838) (lf 74257)) (node (lf 14645746189) (lf 6415394811697168) (lf 14645746189) (lf 14645746189)) (node (lf 14112034373) (lf 8951421621282856) (lf 14112034373) (lf 14112034373)) (node (lf 8741766846058664) (lf 8177086256685064) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 8139287) (lf 215423) (lf 8387374836385852) (lf 8139287)) (node (lf 50684585) (lf 7048439709847576) (lf 50684585) (lf 50684585)) (node (lf 54894281) (lf 15418957791278) (lf 54894281) (lf 54894281)) (node (lf 125653) (lf 21512089614) (lf 125653) (lf 125653)))) (node (node (node (lf 6836920372497540) (lf 200969) (lf 15964972306468) (lf 6836920372497540)) (node (lf 15418974875792) (lf 13424770706476) (lf 15418974875792) (lf 15418974875792)) (node (lf 5660817893911712794) (lf 17477865592860) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 48733) (lf 8952252160589908) (lf 48733) (lf 48733))) (node (node (lf 11278859) (lf 201009) (lf 5992772710976548) (lf 11278859)) (node (lf 31319216807) (lf 15421668114516) (lf 31319216807) (lf 31319216807)) (node (lf 13219823971486) (lf 7050089782607902) (lf 13219823971486) (lf 13219823971486)) (node (lf 30726757) (lf 11015016163336) (lf 30726757) (lf 30726757))) (node (node (lf 19499129481) (lf 221531) (lf 6697972791801898) (lf 19499129481)) (node (lf 12117892221068) (lf 6767925729979408) (lf 12117892221068) (lf 12117892221068)) (node (lf 28104297097) (lf 7260510700989484) (lf 28104297097) (lf 28104297097)) (node (lf 48883881004) (lf 13490529011724) (lf 48883881004) (lf 48883881004))) (node (node (lf 7656975881) (lf 14594739316752) (lf 7656975881) (lf 7656975881)) (node (lf 49637029) (lf 12802238995480) (lf 49637029) (lf 49637029)) (node (lf 30253879953) (lf 17488066179118) (lf 30253879953) (lf 30253879953)) (node (lf 8953906156129462) (lf 6626363338413070) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 39131781) (lf 216337) (lf 22858985514) (lf 39131781)) (node (lf 45437605) (lf 25812566062) (lf 45437605) (lf 45437605)) (node (lf 8809174868251802) (lf 14182002491420) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 104091) (lf 14522665423892) (lf 104091) (lf 104091))) (node (node (lf 9432437527680004) (lf 205113) (lf 12116667949092) (lf 9432437527680004)) (node (lf 5370334616419582986) (lf 6554757911556112) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 11263474171670576) (lf 6415398032922664) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 29150759) (lf 5992631513925640) (lf 29150759) (lf 29150759))) (node (node (lf 23798817417) (lf 207209) (lf 14317294481456) (lf 23798817417)) (node (lf 14910510631) (lf 7472850127589392) (lf 14910510631) (lf 14910510631)) (node (lf 104075) (lf 8950047768608812) (lf 104075) (lf 104075)) (node (lf 62759601) (lf 6696456936770572) (lf 62759601) (lf 62759601))) (node (node (lf 14863981684872) (lf 15419375140888) (lf 14863981684872) (lf 14863981684872)) (node (lf 8470687283) (lf 7471889128649752) (lf 8470687283) (lf 8470687283)) (node (lf 6128982939130169364) (lf 8952248134058038) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 128635) (lf 8175712672446478) (lf 128635) (lf 128635)))) (node (node (node (lf 43855495) (lf 217373) (lf 23664318512) (lf 43855495)) (node (lf 31052353159) (lf 13219146793018) (lf 31052353159) (lf 31052353159)) (node (lf 50690733) (lf 6063278089326622) (lf 50690733) (lf 50690733)) (node (lf 30255981217) (lf 14523476500522) (lf 30255981217) (lf 30255981217))) (node (node (lf 6316367367) (lf 220481) (lf 15964958674980) (lf 6316367367)) (node (lf 14642600491) (lf 17474107488272) (lf 14642600491) (lf 14642600491)) (node (lf 11406619796866052) (lf 6767928951204904) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 12673603213496360) (lf 7330462296989704) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 76309) (lf 207221) (lf 12943180724274) (lf 76309)) (node (lf 8737020457) (lf 13764315330584) (lf 8737020457) (lf 8737020457)) (node (lf 6020121941324106766) (lf 12806265531438) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16271074901) (lf 6697968765270028) (lf 16271074901) (lf 16271074901))) (node (node (lf 9998691925767180) (lf 30107549724) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 16930540709030) (lf 8740313239693336) (lf 16930540709030) (lf 16930540709030)) (node (lf 114393) (lf 8951424037201978) (lf 114393) (lf 114393)) (node (lf 125116) (lf 11289873106964) (lf 125116) (lf 125116))))) (node (node (node (node (lf 75397) (lf 201607) (lf 8388194101403668) (lf 75397)) (node (lf 30241275545) (lf 17480961031198) (lf 30241275545) (lf 30241275545)) (node (lf 95803) (lf 15415736553500) (lf 95803) (lf 95803)) (node (lf 31765017) (lf 7895894745720904) (lf 31765017) (lf 31765017))) (node (node (lf 22722978441) (lf 214313) (lf 16380510395452) (lf 22722978441)) (node (lf 7661177353) (lf 17480969944128) (lf 7661177353) (lf 7661177353)) (node (lf 17062194735) (lf 17063668112414) (lf 17062194735) (lf 17062194735)) (node (lf 118467) (lf 16383604743228) (lf 118467) (lf 118467))) (node (node (lf 6581132809) (lf 212309) (lf 8386822127777830) (lf 6581132809)) (node (lf 23801976485) (lf 7259819748120592) (lf 23801976485) (lf 23801976485)) (node (lf 10890807817) (lf 12530044394540) (lf 10890807817) (lf 10890807817)) (node (lf 29152843) (lf 11014211902476) (lf 29152843) (lf 29152843))) (node (node (lf 40185491) (lf 201089) (lf 8389848737566780) (lf 40185491)) (node (lf 91699) (lf 8948395816800280) (lf 91699) (lf 91699)) (node (lf 54894281) (lf 15420031537198) (lf 54894281) (lf 54894281)) (node (lf 31780407) (lf 21512116238) (lf 31780407) (lf 31780407)))) (node (node (node (lf 9703941) (lf 198925) (lf 11704633152550) (lf 9703941)) (node (lf 26147) (lf 13426112888876) (lf 26147) (lf 26147)) (node (lf 25416263323) (lf 30089960476) (lf 25416263323) (lf 25416263323)) (node (lf 47643) (lf 14522662278152) (lf 47643) (lf 47643))) (node (node (lf 40704651) (lf 199987) (lf 6204153822991396) (lf 40704651)) (node (lf 31317117577) (lf 17483252431956) (lf 31317117577) (lf 31317117577)) (node (lf 17480567057566) (lf 8738939655454750) (lf 17480567057566) (lf 17480567057566)) (node (lf 30722597) (lf 8384069322156040) (lf 30722597) (lf 30722597))) (node (node (lf 21647138441) (lf 215393) (lf 12942106982442) (lf 21647138441)) (node (lf 6589011495) (lf 8949356815739920) (lf 6589011495) (lf 6589011495)) (node (lf 29180138121) (lf 8949360573836332) (lf 29180138121) (lf 29180138121)) (node (lf 17074789935) (lf 16376747056140) (lf 17074789935) (lf 17074789935))) (node (node (lf 9857674860046344) (lf 17068640497680) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 64317093) (lf 15413589072920) (lf 64317093) (lf 64317093)) (node (lf 43603) (lf 8738530559816758) (lf 43603) (lf 43603)) (node (lf 31779433) (lf 12113701527566) (lf 31779433) (lf 31779433)))) (node (node (node (lf 51718789) (lf 205077) (lf 14316510158890) (lf 51718789)) (node (lf 45435525) (lf 33328787502) (lf 45435525) (lf 45435525)) (node (lf 8202770973) (lf 17480549957660) (lf 8202770973) (lf 8202770973)) (node (lf 25475613) (lf 28364587050) (lf 25475613) (lf 25475613))) (node (node (lf 38083211) (lf 217403) (lf 13078728568868) (lf 38083211)) (node (lf 5372024291182003210) (lf 8736188997316624) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25953657505) (lf 7259822969346088) (lf 25953657505) (lf 25953657505)) (node (lf 61198023) (lf 6203875186985992) (lf 61198023) (lf 61198023))) (node (node (lf 7329364009621640) (lf 203117) (lf 6909079831214128) (lf 7329364009621640)) (node (lf 8468057615) (lf 8739899849088016) (lf 8468057615) (lf 8468057615)) (node (lf 53316237) (lf 8739491290320940) (lf 53316237) (lf 53316237)) (node (lf 32004743344) (lf 6626363069977612) (lf 32004743344) (lf 32004743344))) (node (node (lf 8141339) (lf 17480959458328) (lf 8141339) (lf 8141339)) (node (lf 15988453943) (lf 7050088977301528) (lf 15988453943) (lf 15988453943)) (node (lf 14872050501780) (lf 7472306008916026) (lf 14872050501780) (lf 14872050501780)) (node (lf 130811) (lf 11428946791444) (lf 130811) (lf 130811)))) (node (node (node (lf 5509489161) (lf 213279) (lf 13080633310258) (lf 5509489161)) (node (lf 8104935117636742) (lf 14593536337978) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740697647) (lf 8948396622106654) (lf 8740697647) (lf 8740697647)) (node (lf 30257291424) (lf 15349720840234) (lf 30257291424) (lf 30257291424))) (node (node (lf 4866635141830415366) (lf 202053) (lf 6696735304340518) (lf 4866635141830415366)) (node (lf 8199099917) (lf 7469963909544976) (lf 8199099917) (lf 8199099917)) (node (lf 60140229) (lf 6768203829113896) (lf 60140229) (lf 60140229)) (node (lf 65393383) (lf 12937530994696) (lf 65393383) (lf 65393383))) (node (node (lf 11416121877) (lf 213369) (lf 13494268229688) (lf 11416121877)) (node (lf 5478632320136138768) (lf 6062590089247768) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 32132931215) (lf 14592978742318) (lf 32132931215) (lf 32132931215)) (node (lf 25579378755668) (lf 12938080450572) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 10069198377858070) (lf 34134096924) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8739122729) (lf 8953893374980120) (lf 8739122729) (lf 8739122729)) (node (lf 108231) (lf 7261750335934528) (lf 108231) (lf 108231)) (node (lf 34291445439) (lf 7329776712829972) (lf 34291445439) (lf 34291445439))))) (node (node (node (node (lf 75399) (lf 206083) (lf 11704364717092) (lf 75399)) (node (lf 25946305169) (lf 13216730873896) (lf 25946305169) (lf 25946305169)) (node (lf 8202769947) (lf 12530044393500) (lf 8202769947) (lf 8202769947)) (node (lf 56994457) (lf 8953899817431112) (lf 56994457) (lf 56994457))) (node (node (lf 5921439234722948) (lf 203051) (lf 15969267273796) (lf 5921439234722948)) (node (lf 14107828777) (lf 17069324955720) (lf 14107828777) (lf 14107828777)) (node (lf 25954186911) (lf 7471615056047134) (lf 25954186911) (lf 25954186911)) (node (lf 120483) (lf 5990982246471688) (lf 120483) (lf 120483))) (node (node (lf 10876099081) (lf 214359) (lf 6626779413372970) (lf 10876099081)) (node (lf 23264578189) (lf 8948669620967440) (lf 23264578189) (lf 23264578189)) (node (lf 5912387943877872708) (lf 14179318127660) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62772939) (lf 11291505739788) (lf 62772939) (lf 62772939))) (node (node (lf 41758355) (lf 13421542128656) (lf 16386402867304) (lf 41758355)) (node (lf 10774259140674578) (lf 6767239608948760) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 54894225) (lf 15420836846638) (lf 54894225) (lf 54894225)) (node (lf 66974455) (lf 5992632319232014) (lf 66974455) (lf 66974455)))) (node (node (node (lf 18094597) (lf 206093) (lf 12941583743014) (lf 18094597)) (node (lf 91811) (lf 14594746656812) (lf 91811) (lf 91811)) (node (lf 25684694683) (lf 13218583964700) (lf 25684694683) (lf 25684694683)) (node (lf 38427) (lf 14525078206472) (lf 38427) (lf 38427))) (node (node (lf 53288587) (lf 208179) (lf 6696735035905060) (lf 53288587)) (node (lf 15965644998792) (lf 17484854656096) (lf 15965644998792) (lf 15965644998792)) (node (lf 17071677) (lf 8951007962242078) (lf 17071677) (lf 17071677)) (node (lf 61196965) (lf 12116138418184) (lf 61196965) (lf 61196965))) (node (node (lf 28093784719) (lf 221537) (lf 8388197054193706) (lf 28093784719)) (node (lf 8468586023) (lf 8738525459543056) (lf 8468586023) (lf 8468586023)) (node (lf 7614145052117128) (lf 7894104281216044) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 66969323) (lf 6274107029604364) (lf 66969323) (lf 66969323))) (node (node (lf 9857679021582344) (lf 11222520970264) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 64322197) (lf 6767926803721240) (lf 64322197) (lf 64322197)) (node (lf 108179) (lf 8950049110786102) (lf 108179) (lf 108179)) (node (lf 6777679273082794040) (lf 8386131711779854) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 10228231) (lf 213273) (lf 16790411339818) (lf 10228231)) (node (lf 7394316839) (lf 14182432414774) (lf 7394316839) (lf 7394316839)) (node (lf 21723960596508) (lf 17070110579740) (lf 21723960596508) (lf 21723960596508)) (node (lf 65119) (lf 14522669618212) (lf 65119) (lf 65119))) (node (node (lf 45425293) (lf 203069) (lf 6909078220601380) (lf 45425293)) (node (lf 16105367230114) (lf 19339425808) (lf 16105367230114) (lf 16105367230114)) (node (lf 25953394848) (lf 8948672842192936) (lf 25953394848) (lf 25953394848)) (node (lf 62770855) (lf 8174200038640648) (lf 62770855) (lf 62770855))) (node (node (lf 7330465535301768) (lf 197999) (lf 8386823469955120) (lf 7330465535301768)) (node (lf 5444222897855681550) (lf 8951418400057360) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 54629516) (lf 8739903607184428) (lf 54629516) (lf 54629516)) (node (lf 124531) (lf 6626775386841100) (lf 124531) (lf 124531))) (node (node (lf 41760395) (lf 24445217820) (lf 41760395) (lf 41760395)) (node (lf 5588619149531696150) (lf 8738938850148376) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 48729) (lf 7472855764734010) (lf 48729) (lf 48729)) (node (lf 66975475) (lf 21513662484) (lf 66975475) (lf 66975475)))) (node (node (node (lf 4757210232804084740) (lf 220447) (lf 25274906680) (lf 4757210232804084740)) (node (lf 7661178405) (lf 17067437518906) (lf 7661178405) (lf 7661178405)) (node (lf 8740695583) (lf 6767240414255134) (lf 8740695583) (lf 8740695583)) (node (lf 58981) (lf 15971283161130) (lf 58981) (lf 58981))) (node (node (lf 27824823947) (lf 211273) (lf 8174891259944998) (lf 27824823947)) (node (lf 6588484109) (lf 6063276210278416) (lf 6588484109) (lf 6588484109)) (node (lf 20746823) (lf 7050091124785192) (lf 20746823) (lf 20746823)) (node (lf 65393381) (lf 6697968228399112) (lf 65393381) (lf 65393381))) (node (node (lf 40184467) (lf 219513) (lf 16380497262648) (lf 40184467)) (node (lf 10700453749739536) (lf 7892177451498520) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 8389164252630158) (lf 13219120837678) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 125683) (lf 11015017736206) (lf 125683) (lf 125683))) (node (node (lf 25677872795) (lf 12803741611038) (lf 25677872795) (lf 25677872795)) (node (lf 16255315497) (lf 13215362726940) (lf 16255315497) (lf 16255315497)) (node (lf 102039) (lf 8950600208781376) (lf 102039) (lf 102039)) (node (lf 17557085600958) (lf 7330051590738964) (lf 17557085600958) (lf 17557085600958)))))) (node (node (node (node (node (lf 9733) (lf 33354305) (lf 6697145205284884) (lf 9733)) (node (lf 7821947101064334) (lf 15415081746462) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 16255308313) (lf 17475986537500) (lf 16255308313) (lf 16255308313)) (node (lf 31765077) (lf 7895893671979072) (lf 31765077) (lf 31765077))) (node (node (lf 4758337233298133508) (lf 207141) (lf 41998392) (lf 4758337233298133508)) (node (lf 14105727527) (lf 14182435036224) (lf 14105727527) (lf 14105727527)) (node (lf 8471211567) (lf 8737565265909790) (lf 8471211567) (lf 8471211567)) (node (lf 58947) (lf 14525088692272) (lf 58947) (lf 58947))) (node (node (lf 14177456430730) (lf 210255) (lf 14315952304166) (lf 14177456430730)) (node (lf 8199096845) (lf 8737288508952592) (lf 8199096845) (lf 8199096845)) (node (lf 54365831) (lf 8739490753450024) (lf 54365831) (lf 54365831)) (node (lf 65393321) (lf 8386818101245960) (lf 65393321) (lf 65393321))) (node (node (lf 14588969297028) (lf 210303) (lf 13081961856060) (lf 14588969297028)) (node (lf 50684589) (lf 6415121007530008) (lf 50684589) (lf 50684589)) (node (lf 13040393745) (lf 13769684058158) (lf 13040393745) (lf 13040393745)) (node (lf 65399509) (lf 11428945218574) (lf 65399509) (lf 65399509)))) (node (node (node (lf 99979) (lf 222127) (lf 13078754262052) (lf 99979)) (node (lf 15414813339792) (lf 17068646789160) (lf 15414813339792) (lf 15414813339792)) (node (lf 5660817894048293930) (lf 14591636559900) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56988313) (lf 8952251355283534) (lf 56988313) (lf 56988313))) (node (node (lf 71179) (lf 210223) (lf 31180511336) (lf 71179)) (node (lf 22726658697) (lf 17482438736974) (lf 22726658697) (lf 22726658697)) (node (lf 34275686071) (lf 7894102402167838) (lf 34275686071) (lf 34275686071)) (node (lf 30724709) (lf 11014210853896) (lf 30724709) (lf 30724709))) (node (node (lf 9575653213215756) (lf 212315) (lf 12942094397482) (lf 9575653213215756)) (node (lf 25412586125) (lf 17061789064208) (lf 25412586125) (lf 25412586125)) (node (lf 27030030985) (lf 6556823253969964) (lf 27030030985) (lf 27030030985)) (node (lf 48883881060) (lf 21511565324) (lf 48883881060) (lf 48883881060))) (node (node (lf 78361) (lf 13216054804496) (lf 78361) (lf 78361)) (node (lf 49112723) (lf 8737564460603416) (lf 49112723) (lf 49112723)) (node (lf 59089553) (lf 17483234322478) (lf 59089553) (lf 59089553)) (node (lf 66973415) (lf 6626088460504078) (lf 66973415) (lf 66973415)))) (node (node (node (lf 39129733) (lf 211217) (lf 16789874468902) (lf 39129733)) (node (lf 5263725831013024772) (lf 17477875334188) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8809175004832922) (lf 17067426214940) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128723) (lf 15352396292104) (lf 128723) (lf 128723))) (node (node (lf 6047408653) (lf 219447) (lf 8385584908751908) (lf 6047408653)) (node (lf 6320051723) (lf 10464695169040) (lf 6320051723) (lf 6320051723)) (node (lf 17070649) (lf 8952244912832542) (lf 17070649) (lf 17070649)) (node (lf 29151847) (lf 14315161690120) (lf 29151847) (lf 29151847))) (node (node (lf 23798817421) (lf 201065) (lf 8386136275182640) (lf 23798817421)) (node (lf 14911036943) (lf 7894512839983120) (lf 14911036943) (lf 14911036943)) (node (lf 104011) (lf 7472304129867820) (lf 104011) (lf 104011)) (node (lf 17486886587598) (lf 11288812996620) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 11015690987656) (lf 13216056901656) (lf 11015690987656) (lf 11015690987656)) (node (lf 32795871380) (lf 6768201681630232) (lf 32795871380) (lf 32795871380)) (node (lf 6128983214411523140) (lf 8740317266225206) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17144231350488) (lf 6697969033705486) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 43848327) (lf 211229) (lf 13492681738288) (lf 43848327)) (node (lf 5299825684776764422) (lf 17066900647990) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 49641133) (lf 17072526508060) (lf 49641133) (lf 49641133)) (node (lf 114335) (lf 14522670142502) (lf 114335) (lf 114335))) (node (node (lf 10611335695) (lf 215361) (lf 13078740630564) (lf 10611335695)) (node (lf 6588487205) (lf 14587878455312) (lf 6588487205) (lf 6588487205)) (node (lf 100933) (lf 15415736556584) (lf 100933) (lf 100933)) (node (lf 16267907625) (lf 7330049980126216) (lf 16267907625) (lf 16267907625))) (node (node (lf 40708755) (lf 200053) (lf 15966569287728) (lf 40708755)) (node (lf 8737021481) (lf 11840162641944) (lf 8737021481) (lf 8737021481)) (node (lf 14919441935) (lf 8741140557774892) (lf 14919441935) (lf 14919441935)) (node (lf 65922739) (lf 12938067865612) (lf 65922739) (lf 65922739))) (node (node (lf 9996488740972556) (lf 27691621404) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25683644055) (lf 7895475986406424) (lf 25683644055) (lf 25683644055)) (node (lf 60951) (lf 8951011720338490) (lf 60951) (lf 60951)) (node (lf 65661116) (lf 15964432289812) (lf 65661116) (lf 65661116))))) (node (node (node (node (lf 4650039322884967428) (lf 197891) (lf 12939154192404) (lf 4650039322884967428)) (node (lf 7824008685366414) (lf 17063668123166) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 10985778093510680) (lf 13216704909340) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 25473561) (lf 8952249476235328) (lf 25473561) (lf 25473561))) (node (node (lf 27017941639) (lf 202023) (lf 14318926078012) (lf 27017941639)) (node (lf 7663276581) (lf 17068242825280) (lf 7663276581) (lf 7663276581)) (node (lf 17062196783) (lf 13215362735134) (lf 17062196783) (lf 17062196783)) (node (lf 117443) (lf 29979867192) (lf 117443) (lf 117443))) (node (node (lf 2285640201) (lf 221519) (lf 7331290957248550) (lf 2285640201)) (node (lf 5406433919755634700) (lf 6556132301101072) (lf 5406433919755634700) (lf 5406433919755634700)) (node (lf 9816541705) (lf 8741140020903976) (lf 9816541705) (lf 9816541705)) (node (lf 120427) (lf 14311933124616) (lf 120427) (lf 120427))) (node (node (lf 14430743) (lf 217471) (lf 8177093236006972) (lf 14430743)) (node (lf 46486161) (lf 7470652178059288) (lf 46486161) (lf 46486161)) (node (lf 59089615) (lf 17068231524398) (lf 59089615) (lf 59089615)) (node (lf 126583) (lf 12940773718030) (lf 126583) (lf 126583)))) (node (node (node (lf 68101) (lf 204041) (lf 22053705764) (lf 68101)) (node (lf 18979) (lf 12804950881324) (lf 18979) (lf 18979)) (node (lf 25685227187) (lf 25786604572) (lf 25685227187) (lf 25685227187)) (node (lf 47699) (lf 8953901428043860) (lf 47699) (lf 47699))) (node (node (lf 11279883) (lf 203057) (lf 6626091413294116) (lf 11279883)) (node (lf 31317118601) (lf 17070927179860) (lf 31317118601) (lf 31317118601)) (node (lf 17480567059638) (lf 7261196016713758) (lf 17480567059638) (lf 17480567059638)) (node (lf 28625477) (lf 5850794512885768) (lf 28625477) (lf 28625477))) (node (node (lf 21647138445) (lf 207763) (lf 6909079025907754) (lf 21647138445)) (node (lf 12942929384588) (lf 7471613176998928) (lf 12942929384588) (lf 12942929384588)) (node (lf 31329718981) (lf 7471616935095340) (lf 31329718981) (lf 31329718981)) (node (lf 25028547102764) (lf 14315162738700) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 7656974857) (lf 15415078076432) (lf 7656974857) (lf 7656974857)) (node (lf 49637013) (lf 13214557428760) (lf 49637013) (lf 49637013)) (node (lf 54891153) (lf 6768205708162102) (lf 54891153) (lf 54891153)) (node (lf 127609) (lf 6696732083115022) (lf 127609) (lf 127609)))) (node (node (node (lf 43326085) (lf 220433) (lf 12942120613930) (lf 43326085)) (node (lf 30781297317) (lf 28496930862) (lf 30781297317) (lf 30781297317)) (node (lf 96829) (lf 14594320924700) (lf 96829) (lf 96829)) (node (lf 128667) (lf 14313537183764) (lf 128667) (lf 128667))) (node (node (lf 9432439138292740) (lf 208185) (lf 6626916047021092) (lf 9432439138292740)) (node (lf 5372024291182269986) (lf 6765864145661968) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25954187953) (lf 6556135522326568) (lf 25954187953) (lf 25954187953)) (node (lf 27037223) (lf 6625950216243208) (lf 27037223) (lf 27037223))) (node (node (lf 28093784713) (lf 209257) (lf 15966568214576) (lf 28093784713)) (node (lf 8468059663) (lf 8739487532224528) (lf 8468059663) (lf 8468059663)) (node (lf 61710027) (lf 7261747651579948) (lf 61710027) (lf 61710027)) (node (lf 61186737) (lf 6204150601765900) (lf 61186737) (lf 61186737))) (node (node (lf 14864921996424) (lf 17064347627544) (lf 14864921996424) (lf 14864921996424)) (node (lf 7664854567) (lf 7894101596861464) (lf 7664854567) (lf 7664854567)) (node (lf 32940337861) (lf 8953897401511990) (lf 32940337861) (lf 32940337861)) (node (lf 33355371) (lf 12938348886030) (lf 33355371) (lf 33355371)))) (node (node (node (lf 52252295) (lf 218397) (lf 16791216646192) (lf 52252295)) (node (lf 12529537205382) (lf 13426116558906) (lf 12529537205382) (lf 12529537205382)) (node (lf 96941) (lf 11566090571806) (lf 96941) (lf 96941)) (node (lf 30257295568) (lf 14523744937002) (lf 30257295568) (lf 30257295568))) (node (node (lf 10615537167) (lf 222127) (lf 8389845516341284) (lf 10615537167)) (node (lf 8199099941) (lf 10877016751120) (lf 8199099941) (lf 8199099941)) (node (lf 55939781) (lf 7893828866436136) (lf 55939781) (lf 55939781)) (node (lf 6489412817325690920) (lf 8174887233413128) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 11415071251) (lf 209269) (lf 8386823738390578) (lf 11415071251)) (node (lf 6588486161) (lf 15413589063704) (lf 6588486161) (lf 6588486161)) (node (lf 6020685853485732878) (lf 13218583964718) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 25579782202468) (lf 6909074999375884) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 9998691925764108) (lf 30115938332) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16930540709014) (lf 8951419473799192) (lf 16930540709014) (lf 16930540709014)) (node (lf 111303) (lf 8741142436823098) (lf 111303) (lf 111303)) (node (lf 130687) (lf 6625951826855956) (lf 130687) (lf 130687))))) (node (node (node (node (lf 83589) (lf 201987) (lf 8599300335509524) (lf 83589)) (node (lf 25946308241) (lf 11842341328936) (lf 25946308241) (lf 25946308241)) (node (lf 8471737907) (lf 17065010286620) (lf 8471737907) (lf 8471737907)) (node (lf 59093717) (lf 8740319682144328) (lf 59093717) (lf 59093717))) (node (node (lf 27017945737) (lf 216361) (lf 16792827258940) (lf 27017945737)) (node (lf 14107824677) (lf 14183106911304) (lf 14107824677) (lf 14107824677)) (node (lf 17062194719) (lf 17475986545694) (lf 17062194719) (lf 17062194719)) (node (lf 118435) (lf 16385215355964) (lf 118435) (lf 118435))) (node (node (lf 10876100105) (lf 214357) (lf 8597928361883686) (lf 10876100105)) (node (lf 25413638827) (lf 7470925982226448) (lf 25413638827) (lf 25413638827)) (node (lf 11964549641) (lf 12804923350060) (lf 11964549641) (lf 11964549641)) (node (lf 29152811) (lf 6624438924614668) (lf 29152811) (lf 29152811))) (node (node (lf 41759383) (lf 11221713563664) (lf 16380497287228) (lf 41759383)) (node (lf 15449482771) (lf 11840163174424) (lf 15449482771) (lf 15449482771)) (node (lf 28105872017) (lf 17069305270318) (lf 28105872017) (lf 28105872017)) (node (lf 33353319) (lf 16376747580430) (lf 33353319) (lf 33353319)))) (node (node (node (lf 18092549) (lf 199949) (lf 12116950016038) (lf 18092549)) (node (lf 84643) (lf 13767023562796) (lf 84643) (lf 84643)) (node (lf 25416259227) (lf 33317477404) (lf 25416259227) (lf 25416259227)) (node (lf 42571) (lf 14523467587592) (lf 42571) (lf 42571))) (node (node (lf 44898955) (lf 202035) (lf 6274522567693348) (lf 44898955)) (node (lf 31319216777) (lf 17072537792608) (lf 31319216777) (lf 31319216777)) (node (lf 17480431529118) (lf 8950045889560606) (lf 17480431529118) (lf 17480431529118)) (node (lf 26511909) (lf 11291504691208) (lf 26511909) (lf 26511909))) (node (node (lf 23794622089) (lf 217441) (lf 8386822664648746) (lf 23794622089)) (node (lf 8468586027) (lf 6768200607888400) (lf 8468586027) (lf 8468586027)) (node (lf 31327621769) (lf 6768204365984812) (lf 31327621769) (lf 31327621769)) (node (lf 12886153764588622) (lf 16789063919628) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 9857679021583380) (lf 17476662393872) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 64317077) (lf 17062862806040) (lf 64317077) (lf 64317077)) (node (lf 109267) (lf 8949636793922614) (lf 109267) (lf 109267)) (node (lf 31779385) (lf 6626775655276558) (lf 31779385) (lf 31779385)))) (node (node (node (lf 51726981) (lf 206101) (lf 15965777612842) (lf 51726981)) (node (lf 60119717) (lf 33337176110) (lf 60119717) (lf 60119717)) (node (lf 8740166173) (lf 15420031537180) (lf 8740166173) (lf 8740166173)) (node (lf 24422941) (lf 29975199786) (lf 24422941) (lf 24422941))) (node (node (lf 45423243) (lf 219451) (lf 14315683868708) (lf 45423243)) (node (lf 25144153739) (lf 8947295231422480) (lf 25144153739) (lf 25144153739)) (node (lf 25953925296) (lf 7470929203451944) (lf 25953925296) (lf 25953925296)) (node (lf 61197991) (lf 11425701448712) (lf 61197991) (lf 61197991))) (node (node (lf 7330463521249416) (lf 204141) (lf 7331292299425840) (lf 7330463521249416)) (node (lf 14914706983) (lf 8951006083193872) (lf 14914706983) (lf 14914706983)) (node (lf 54889101) (lf 8950597524426796) (lf 54889101) (lf 54889101)) (node (lf 62496944) (lf 6696731814679564) (lf 62496944) (lf 62496944))) (node (node (lf 15481371) (lf 21918923804) (lf 15481371) (lf 15481371)) (node (lf 5586648824694721558) (lf 7261195211407384) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 16796599297172) (lf 7894518477127738) (lf 16796599297172) (lf 16796599297172)) (node (lf 128755) (lf 11703824700436) (lf 128755) (lf 128755)))) (node (node (node (lf 9804456457) (lf 215327) (lf 13492950173746) (lf 9804456457)) (node (lf 15829951136902) (lf 14594750326842) (lf 15829951136902) (lf 15829951136902)) (node (lf 8740697631) (lf 11840968480798) (lf 8740697631) (lf 8740697631)) (node (lf 15491735330976) (lf 14525355555882) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 21378702987) (lf 204101) (lf 12116922753062) (lf 21378702987)) (node (lf 14645746219) (lf 7892176377756688) (lf 14645746219) (lf 14645746219)) (node (lf 60131973) (lf 7894103744345128) (lf 60131973) (lf 60131973)) (node (lf 61198025) (lf 14311925772296) (lf 61198025) (lf 61198025))) (node (node (lf 11416119813) (lf 214393) (lf 14318905096248) (lf 11416119813)) (node (lf 10700453750265896) (lf 6555171302161432) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 8389164252632262) (lf 15417615608878) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 25579782195284) (lf 8386818638116876) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 10069198377858062) (lf 34142485532) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8739122713) (lf 11566088993820) (lf 8739122713) (lf 8739122713)) (node (lf 126675) (lf 7472856570040384) (lf 126675) (lf 126675)) (node (lf 34291441343) (lf 8385307883359252) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 83591) (lf 207763) (lf 12116681580580) (lf 83591)) (node (lf 30241272465) (lf 13426111840296) (lf 30241272465) (lf 30241272465)) (node (lf 16524801579) (lf 12804923349020) (lf 16524801579) (lf 16524801579)) (node (lf 59093705) (lf 7895895551027278) (lf 59093705) (lf 59093705))) (node (node (lf 7047339141565572) (lf 204075) (lf 26348673092) (lf 7047339141565572)) (node (lf 14105727497) (lf 17481633430600) (lf 14105727497) (lf 14105727497)) (node (lf 25954184863) (lf 7893827524258846) (lf 25954184863) (lf 25954184863)) (node (lf 124611) (lf 6272457225279496) (lf 124611) (lf 124611))) (node (node (lf 10884489741) (lf 217431) (lf 6697148158074922) (lf 10884489741)) (node (lf 25412589197) (lf 13213483686928) (lf 25412589197) (lf 25412589197)) (node (lf 5911824443228325896) (lf 14591636560940) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772907) (lf 11428944694284) (lf 62772907) (lf 62772907))) (node (node (lf 48049811) (lf 11566787350544) (lf 48049811) (lf 48049811)) (node (lf 10774259677545490) (lf 7048714587756568) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 59089609) (lf 17070110579758) (lf 59089609) (lf 59089609)) (node (lf 65400551) (lf 6625951021549582) (lf 65400551) (lf 65400551)))) (node (node (node (lf 9710085) (lf 197903) (lf 13079022697510) (lf 9710085)) (node (lf 84517) (lf 15416291016748) (lf 84517) (lf 84517)) (node (lf 33738815147) (lf 17066889341980) (lf 33738815147) (lf 33738815147)) (node (lf 63003) (lf 15349711927304) (lf 63003) (lf 63003))) (node (node (lf 44906123) (lf 210231) (lf 6907841270010916) (lf 44906123)) (node (lf 15966585310344) (lf 17484844941379) (lf 15966585310344) (lf 15966585310344)) (node (lf 8740696625) (lf 7895889108576286) (lf 8740696625) (lf 8740696625)) (node (lf 64342725) (lf 12253577372680) (lf 64342725) (lf 64342725))) (node (node (lf 28097979023) (lf 197987) (lf 15965763981354) (lf 28097979023)) (node (lf 6589009423) (lf 8949631693648912) (lf 6589009423) (lf 6589009423)) (node (lf 8177095005538440) (lf 8738529217639468) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772943) (lf 11288799365132) (lf 62772943) (lf 62772943))) (node (node (lf 20574972553) (lf 11841667356696) (lf 20574972553) (lf 20574972553)) (node (lf 64309909) (lf 7471614250740760) (lf 64309909) (lf 64309909)) (node (lf 109141) (lf 8950598866604086) (lf 109141) (lf 109141)) (node (lf 33485089513) (lf 12938336301070) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 10231303) (lf 214297) (lf 12255731147824) (lf 10231303)) (node (lf 5298136284355380230) (lf 14592999467062) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50690747) (lf 17482429013020) (lf 50690747) (lf 50690747)) (node (lf 48671) (lf 15348108648484) (lf 48671) (lf 48671))) (node (node (lf 45423237) (lf 205117) (lf 7331290688813092) (lf 45423237)) (node (lf 16103487915146) (lf 12801165244432) (lf 16103487915146) (lf 16103487915146)) (node (lf 35395) (lf 13216704912424) (lf 35395) (lf 35395)) (node (lf 64868007) (lf 11425715080200) (lf 64868007) (lf 64868007))) (node (node (lf 75283) (lf 205711) (lf 8597929704060976) (lf 75283)) (node (lf 5444222897855679502) (lf 8741136799678480) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 53053580) (lf 8951009841290284) (lf 53053580) (lf 53053580)) (node (lf 31255155) (lf 6697144131543052) (lf 31255155) (lf 31255155))) (node (node (lf 49102491) (lf 26221245468) (lf 49102491) (lf 49102491)) (node (lf 5588619561984085014) (lf 8950045084254232) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45639) (lf 8739493169369146) (lf 45639) (lf 45639)) (node (lf 66975467) (lf 12940775290900) (lf 66975467) (lf 66975467)))) (node (node (node (lf 4758336132710927364) (lf 198949) (lf 25543343160) (lf 4758336132710927364)) (node (lf 5513169417) (lf 17068651507770) (lf 5513169417) (lf 5513169417)) (node (lf 17062723127) (lf 7048715393062942) (lf 17062723127) (lf 17062723127)) (node (lf 51779) (lf 28364560426) (lf 51779) (lf 51779))) (node (node (lf 27824823943) (lf 213321) (lf 12116936384550) (lf 27824823943)) (node (lf 14642600485) (lf 11564211523600) (lf 14642600485) (lf 14642600485)) (node (lf 19172871) (lf 7894516061208616) (lf 19172871) (lf 19172871)) (node (lf 61197001) (lf 6909074462504968) (lf 61197001) (lf 61197001))) (node (node (lf 55913107) (lf 221561) (lf 16792815695928) (lf 55913107)) (node (lf 25950509737) (lf 8736602387921944) (lf 25950509737) (lf 25950509737)) (node (lf 8389164117101710) (lf 14593515615278) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65399525) (lf 5850795318192142) (lf 65399525) (lf 65399525))) (node (node (lf 25677872791) (lf 13216058474526) (lf 25677872791) (lf 25677872791)) (node (lf 16255315481) (lf 13765120637980) (lf 16255315481) (lf 16255315481)) (node (lf 126615) (lf 7473268886903872) (lf 126615) (lf 126615)) (node (lf 17557083503806) (lf 8174476527162388) (lf 17557083503806) (lf 17557083503806)))))) (node (node (node (node (node (lf 5639) (lf 33342017) (lf 12939141607444) (lf 5639)) (node (lf 7824008820896918) (lf 15419376713758) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 10981929802813464) (lf 11842310131740) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 23374361) (lf 8740318608402496) (lf 23374361) (lf 23374361))) (node (node (lf 20573393543) (lf 208165) (lf 32791128120) (lf 20573393543)) (node (lf 7661178377) (lf 14594341644352) (lf 7661178377) (lf 7661178377)) (node (lf 8471211551) (lf 8948671500015646) (lf 8471211551) (lf 8471211551)) (node (lf 6381115388755739682) (lf 15349722413104) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 14177456430726) (lf 213327) (lf 15965226037286) (lf 14177456430726)) (node (lf 14645746213) (lf 8948394743058448) (lf 14645746213) (lf 14645746213)) (node (lf 8106588688450694) (lf 7895890450753576) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61182633) (lf 7331424369671176) (lf 61182633) (lf 61182633))) (node (node (lf 77335) (lf 211867) (lf 8386962519522364) (lf 77335)) (node (lf 46488209) (lf 6555858496933912) (lf 46488209) (lf 46488209)) (node (lf 13040390673) (lf 14182002491438) (lf 13040390673) (lf 13040390673)) (node (lf 64342741) (lf 11703823127566) (lf 64342741) (lf 64342741)))) (node (node (node (lf 83603) (lf 211867) (lf 13491071125540) (lf 83603)) (node (lf 15418974878872) (lf 17477338463272) (lf 15418974878872) (lf 15418974878872)) (node (lf 5660817894048293914) (lf 15416273426460) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385113) (lf 8953900622737486) (lf 65385113) (lf 65385113))) (node (node (lf 3938827) (lf 216367) (lf 16798732839016) (lf 3938827)) (node (lf 31317118629) (lf 17482447125582) (lf 31317118629) (lf 31317118629)) (node (lf 34275686047) (lf 8738527338591262) (lf 34275686047) (lf 34275686047)) (node (lf 27576901) (lf 6624438387743752) (lf 27576901) (lf 27576901))) (node (node (lf 9575653213215752) (lf 215387) (lf 13079533875242) (lf 9575653213215752)) (node (lf 6626779844921484) (lf 17474107497488) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 28104298121) (lf 6767929488075820) (lf 28104298121) (lf 28104298121)) (node (lf 25028547102764) (lf 12940773193740) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 3361483273) (lf 13426105548816) (lf 3361483273) (lf 3361483273)) (node (lf 32664022707) (lf 8948670694709272) (lf 32664022707) (lf 32664022707)) (node (lf 107153) (lf 17072526508078) (lf 107153) (lf 107153)) (node (lf 66973367) (lf 11426520386574) (lf 66973367) (lf 66973367)))) (node (node (node (lf 43324037) (lf 213265) (lf 12117486886954) (lf 43324037)) (node (lf 10280713976038404) (lf 17480964701228) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8809175004828826) (lf 17479744648220) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 108187) (lf 14522663326732) (lf 108187) (lf 108187))) (node (node (lf 4829408839209325572) (lf 198969) (lf 6626778608066596) (lf 4829408839209325572)) (node (lf 7931188747) (lf 5921439209238544) (lf 7931188747) (lf 7931188747)) (node (lf 17070641) (lf 8953894180286494) (lf 17070641) (lf 17070641)) (node (lf 27577895) (lf 15964429144072) (lf 27577895) (lf 27577895))) (node (node (lf 28093784717) (lf 202089) (lf 12942899703856) (lf 28093784717)) (node (lf 8468059687) (lf 8738937776406544) (lf 8468059687) (lf 8468059687)) (node (lf 106187) (lf 7894516598079532) (lf 106187) (lf 106187)) (node (lf 62771921) (lf 5992769489751052) (lf 62771921) (lf 62771921))) (node (node (lf 7610840062175368) (lf 14182424550424) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 32798492820) (lf 7049676660438040) (lf 32798492820) (lf 32798492820)) (node (lf 6128138514200037396) (lf 8951423500331062) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33484820696) (lf 6909075267811342) (lf 33484820696) (lf 33484820696)))) (node (node (node (lf 52236935) (lf 212253) (lf 14317315465264) (lf 52236935)) (node (lf 24606232199) (lf 17068650459190) (lf 24606232199) (lf 24606232199)) (node (lf 50690733) (lf 17484844941340) (lf 50690733) (lf 50690733)) (node (lf 115297) (lf 14525086070822) (lf 115297) (lf 115297))) (node (node (lf 10615529999) (lf 217409) (lf 8387371615160356) (lf 10615529999)) (node (lf 8200149547) (lf 15412515321872) (lf 8200149547) (lf 8200149547)) (node (lf 11406618186253316) (lf 17065010289704) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 12674634408839240) (lf 12112896221192) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 47000211) (lf 202101) (lf 14317562916914) (lf 47000211)) (node (lf 6589010449) (lf 12527360030744) (lf 6589010449) (lf 6589010449)) (node (lf 14918915655) (lf 8952246791880748) (lf 14918915655) (lf 14918915655)) (node (lf 8813030826419378) (lf 13075507343372) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9998687764228108) (lf 27700010012) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33201942183) (lf 8951007156935704) (lf 33201942183) (lf 33201942183)) (node (lf 6165082517612825622) (lf 7895892866672698) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128188) (lf 21513689108) (lf 128188) (lf 128188))))) (node (node (node (node (lf 69253) (lf 199555) (lf 7331425980283924) (lf 69253)) (node (lf 21650813585) (lf 17068644167710) (lf 21650813585) (lf 21650813585)) (node (lf 5624718865320136728) (lf 13766462820380) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 31765065) (lf 8953898743689280) (lf 31765065) (lf 31765065))) (node (node (lf 20573393541) (lf 207143) (lf 15968193531964) (lf 20573393541)) (node (lf 6587435529) (lf 17068653080640) (lf 6587435529) (lf 6587435529)) (node (lf 17062196767) (lf 14589757512734) (lf 17062196767) (lf 17062196767)) (node (lf 120551) (lf 28369279036) (lf 120551) (lf 120551))) (node (node (lf 6581132813) (lf 209233) (lf 8175715893671974) (lf 6581132813)) (node (lf 5408123594653062156) (lf 6767238535206928) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 14112034313) (lf 8952246255009832) (lf 14112034313) (lf 14112034313)) (node (lf 29153899) (lf 8388192490790920) (lf 29153899) (lf 29153899))) (node (node (lf 8138259) (lf 219519) (lf 14318912446524) (lf 8138259)) (node (lf 50684561) (lf 7892864646271000) (lf 50684561) (lf 50684561)) (node (lf 107215) (lf 17480549957678) (lf 107215) (lf 107215)) (node (lf 31780467) (lf 13078212672526) (lf 31780467) (lf 31780467)))) (node (node (node (lf 3412485) (lf 206089) (lf 16377289169956) (lf 3412485)) (node (lf 20003) (lf 13425307579436) (lf 20003) (lf 20003)) (node (lf 25685227179) (lf 26862443548) (lf 25685227179) (lf 25685227179)) (node (lf 47691) (lf 8953903038656608) (lf 47691) (lf 47691))) (node (node (lf 19682827) (lf 208177) (lf 7329778860313636) (lf 19682827)) (node (lf 23800924809) (lf 17070935568468) (lf 23800924809) (lf 23800924809)) (node (lf 8950050334534814) (lf 7472302250819614) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 28625445) (lf 5991532002289672) (lf 28625445) (lf 28625445))) (node (node (lf 23794622093) (lf 211297) (lf 7331291494119466) (lf 23794622093)) (node (lf 12942525941900) (lf 7893825645210640) (lf 12942525941900) (lf 12942525941900)) (node (lf 29178038921) (lf 7893829403307052) (lf 29178038921) (lf 29178038921)) (node (lf 48883877932) (lf 15964430192652) (lf 48883877932) (lf 48883877932))) (node (node (lf 11960332821) (lf 15419373043728) (lf 11960332821) (lf 11960332821)) (node (lf 64322227) (lf 13764315339800) (lf 64322227) (lf 64322227)) (node (lf 59089553) (lf 7471893155181622) (lf 59089553) (lf 59089553)) (node (lf 16271600185) (lf 7330050785432590) (lf 16271600185) (lf 16271600185)))) (node (node (node (lf 51714693) (lf 198933) (lf 13079559568426) (lf 51714693)) (node (lf 44386949) (lf 30107549742) (lf 44386949) (lf 44386949)) (node (lf 8740173357) (lf 15418957791260) (lf 8740173357) (lf 8740173357)) (node (lf 17209720673434) (lf 28363014180) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 9432439139080708) (lf 210235) (lf 12254106903588) (lf 9432439139080708)) (node (lf 5372023466279846922) (lf 7469551592681488) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954187937) (lf 6767241756432424) (lf 25954187937) (lf 25954187937)) (node (lf 62771943) (lf 7329637663262728) (lf 62771943) (lf 62771943))) (node (node (lf 28097979017) (lf 199021) (lf 23650660400) (lf 28097979017)) (node (lf 14914706987) (lf 8950593766330384) (lf 14914706987) (lf 14914706987)) (node (lf 54367883) (lf 7472853885685804) (lf 54367883) (lf 54367883)) (node (lf 62509264) (lf 6274519346467852) (lf 62509264) (lf 62509264))) (node (node (lf 14864921995400) (lf 17068642594840) (lf 14864921995400) (lf 14864921995400)) (node (lf 15986880051) (lf 8738526533284888) (lf 15986880051) (lf 15986880051)) (node (lf 32939281045) (lf 7050093540704314) (lf 32939281045) (lf 32939281045)) (node (lf 33355323) (lf 8386818906552334) (lf 33355323) (lf 33355323)))) (node (node (node (lf 6977933276680327) (lf 220445) (lf 23932727346) (lf 6977933276680327)) (node (lf 15829951401634) (lf 13770116599866) (lf 15829951401634) (lf 15829951401634)) (node (lf 97855) (lf 7892865451577374) (lf 97855) (lf 97855)) (node (lf 15491735330976) (lf 28364533802) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 4865508142411944966) (lf 198981) (lf 16377276061732) (lf 4865508142411944966)) (node (lf 6051088909) (lf 6555170228419600) (lf 6051088909) (lf 6051088909)) (node (lf 60134085) (lf 8738253802859560) (lf 60134085) (lf 60134085)) (node (lf 12674634408824872) (lf 6626912288924680) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 11416119827) (lf 203659) (lf 13080619678770) (lf 11416119827)) (node (lf 8737020433) (lf 17062862796824) (lf 8737020433) (lf 8737020433)) (node (lf 6020685853485730830) (lf 13768341875758) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25579782202452) (lf 7331287467587596) (lf 25579782202452) (lf 25579782202452))) (node (node (lf 81439) (lf 33328787484) (lf 81439) (lf 81439)) (node (lf 16929599868054) (lf 8741137873420312) (lf 16929599868054) (lf 16929599868054)) (node (lf 126681) (lf 8952248670928954) (lf 126681) (lf 126681)) (node (lf 33349183) (lf 5992770563492884) (lf 33349183) (lf 33349183))))) (node (node (node (node (lf 99973) (lf 203659) (lf 8389843368857620) (lf 99973)) (node (lf 30241275537) (lf 13423427475496) (lf 30241275537) (lf 30241275537)) (node (lf 8471737899) (lf 17477328719900) (lf 8471737899) (lf 8471737899)) (node (lf 56994505) (lf 8951425916250184) (lf 56994505) (lf 56994505))) (node (node (lf 27022140041) (lf 197931) (lf 25543366718) (lf 27022140041)) (node (lf 14103628297) (lf 14595415386184) (lf 14103628297) (lf 14103628297)) (node (lf 17062190623) (lf 6556821374921758) (lf 17062190623) (lf 17062190623)) (node (lf 124651) (lf 5216926054750216) (lf 124651) (lf 124651))) (node (node (lf 10884489743) (lf 221525) (lf 14315959656486) (lf 10884489743)) (node (lf 23801976461) (lf 7893138450438160) (lf 23801976461) (lf 23801976461)) (node (lf 14112033289) (lf 13217241783340) (lf 14112033289) (lf 14112033289)) (node (lf 28087851) (lf 11015017211916) (lf 28087851) (lf 28087851))) (node (node (lf 40185479) (lf 21915252752) (lf 16792815720508) (lf 40185479)) (node (lf 10770410849977362) (lf 6415395885439000) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 59089615) (lf 17481623703598) (lf 59089615) (lf 59089615)) (node (lf 33353271) (lf 16789064443918) (lf 33353271) (lf 33353271)))) (node (node (node (lf 5511685) (lf 203021) (lf 12254388970534) (lf 5511685)) (node (lf 85667) (lf 13770112929836) (lf 85667) (lf 85667)) (node (lf 33738290859) (lf 34124356636) (lf 33738290859) (lf 33738290859)) (node (lf 63059) (lf 18275397640) (lf 63059) (lf 63059))) (node (node (lf 53287563) (lf 205107) (lf 11704337454116) (lf 53287563)) (node (lf 12117354301576) (lf 17072546181216) (lf 12117354301576) (lf 12117354301576)) (node (lf 98881) (lf 8950595645378590) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 11428943645704) (lf 64344805) (lf 64344805))) (node (node (lf 28089589385) (lf 218465) (lf 13079545936938) (lf 28089589385)) (node (lf 6589011471) (lf 7471888054907920) (lf 6589011471) (lf 6589011471)) (node (lf 31329718921) (lf 7049679344792620) (lf 31329718921) (lf 31329718921)) (node (lf 12886153764588590) (lf 5992632050796556) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 5047131659050690568) (lf 17480957361168) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 49629845) (lf 17475181239320) (lf 49629845) (lf 49629845)) (node (lf 108227) (lf 7472305472045110) (lf 108227) (lf 108227)) (node (lf 16271069753) (lf 12113715159054) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 69127) (lf 208149) (lf 22859012138) (lf 69127)) (node (lf 8033879178167428) (lf 13425310200886) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 11122667829090332) (lf 17069305270300) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 49759) (lf 27959273040) (lf 49759) (lf 49759))) (node (node (lf 23257750149) (lf 198973) (lf 22040047652) (lf 23257750149)) (node (lf 31590275755) (lf 11564209944592) (lf 31590275755) (lf 31590275755)) (node (lf 25953925280) (lf 7893141671663656) (lf 25953925280) (lf 25953925280)) (node (lf 64872167) (lf 6626087655197704) (lf 64872167) (lf 64872167))) (node (node (lf 7330465535302796) (lf 207213) (lf 8175717235849264) (lf 7330465535302796)) (node (lf 14910508559) (lf 7895887229528080) (lf 14910508559) (lf 14910508559)) (node (lf 54629572) (lf 7473266202549292) (lf 54629572) (lf 54629572)) (node (lf 32004743344) (lf 11701129860108) (lf 32004743344) (lf 32004743344))) (node (node (lf 15482395) (lf 23128201244) (lf 15482395) (lf 15482395)) (node (lf 5588619561984091174) (lf 7472301445513240) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 8599858840176788) (lf 8738943413551162) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 128747) (lf 12116141563924) (lf 128747) (lf 128747)))) (node (node (node (lf 9808650761) (lf 217375) (lf 14317583900722) (lf 9808650761)) (node (lf 86569) (lf 15418170064954) (lf 86569) (lf 86569)) (node (lf 17062723131) (lf 6415396690745374) (lf 17062723131) (lf 17062723131)) (node (lf 52837) (lf 14526160865322) (lf 52837) (lf 52837))) (node (node (lf 21378702983) (lf 206149) (lf 6626778876502054) (lf 21378702983)) (node (lf 14641550861) (lf 8736601314180112) (lf 14641550861) (lf 14641550861)) (node (lf 8036632260609156) (lf 8738528680768552) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197993) (lf 15961199505416) (lf 61197993) (lf 61197993))) (node (node (lf 9712814068605956) (lf 215971) (lf 15968178829368) (lf 9712814068605956)) (node (lf 10699422554935312) (lf 6766277536267288) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 7825252091006094) (lf 17066889341998) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65399539) (lf 13075519405068) (lf 65399539) (lf 65399539))) (node (node (lf 10069198377856014) (lf 11841668929566) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16257413687) (lf 11840967949340) (lf 16257413687) (lf 16257413687)) (node (lf 108183) (lf 7895069038252096) (lf 108183) (lf 108183)) (node (lf 34290392767) (lf 6626364143719444) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 99975) (lf 208131) (lf 12254120535076) (lf 99975)) (node (lf 30249665177) (lf 15415754145832) (lf 30249665177) (lf 30249665177)) (node (lf 8471209515) (lf 13217241782300) (lf 8471209515) (lf 8471209515)) (node (lf 65389273) (lf 8740320487450702) (lf 65389273) (lf 65389273))) (node (node (lf 7048438653193348) (lf 207147) (lf 16793901000772) (lf 7048438653193348)) (node (lf 14107824649) (lf 14596229081166) (lf 14107824649) (lf 14107824649)) (node (lf 34276212407) (lf 8738252460682270) (lf 34276212407) (lf 34276212407)) (node (lf 8530729332999330) (lf 6624300948789256) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10884489737) (lf 218455) (lf 8174891796815914) (lf 10884489737)) (node (lf 25413638821) (lf 13763241597968) (lf 25413638821) (lf 25413638821)) (node (lf 5912387943877872648) (lf 15416273427500) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65918635) (lf 11703822603276) (lf 65918635) (lf 65918635))) (node (node (lf 41758343) (lf 13422884311056) (lf 41758343) (lf 41758343)) (node (lf 49114803) (lf 7259820821862424) (lf 49114803) (lf 49114803)) (node (lf 107209) (lf 17482429013038) (lf 107209) (lf 107209)) (node (lf 65400503) (lf 7329638468569102) (lf 65400503) (lf 65400503)))) (node (node (node (lf 18098693) (lf 200975) (lf 13491339560998) (lf 18098693)) (node (lf 6050564613) (lf 15419380383788) (lf 6050564613) (lf 6050564613)) (node (lf 33737762475) (lf 17479207775260) (lf 33737762475) (lf 33737762475)) (node (lf 6237280849675981850) (lf 14311926571016) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 53302923) (lf 213303) (lf 7330053738222628) (lf 53302923)) (node (lf 15966585309320) (lf 17484863044704) (lf 15966585309320) (lf 15966585309320)) (node (lf 17071673) (lf 8740314044999710) (lf 17071673) (lf 17071673)) (node (lf 64342693) (lf 21510516744) (lf 64342693) (lf 64342693))) (node (node (lf 21647137417) (lf 200035) (lf 16378081368106) (lf 21647137417)) (node (lf 14911036967) (lf 7050087903559696) (lf 14911036967) (lf 14911036967)) (node (lf 8177644761352328) (lf 8949635451745324) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 66969319) (lf 6625950753114124) (lf 66969319) (lf 66969319))) (node (node (lf 21649239689) (lf 13423423281176) (lf 21649239689) (lf 21649239689)) (node (lf 25279678612) (lf 7893826718952472) (lf 25279678612) (lf 25279678612)) (node (lf 15727897157) (lf 7473267544726582) (lf 15727897157) (lf 15727897157)) (node (lf 17144231350488) (lf 13075775778830) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 18619911) (lf 217369) (lf 23664291888) (lf 18619911)) (node (lf 5299825684777029154) (lf 14594749278262) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50690747) (lf 15421642156060) (lf 50690747) (lf 50690747)) (node (lf 115423) (lf 14525085546532) (lf 115423) (lf 115423))) (node (node (lf 11839114384516) (lf 209815) (lf 8175715625236516) (lf 11839114384516)) (node (lf 8245948021818506) (lf 13213483677712) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 101059) (lf 13766462823464) (lf 101059) (lf 101059)) (node (lf 60657319) (lf 6274518809596936) (lf 60657319) (lf 60657319))) (node (node (lf 13380115) (lf 209263) (lf 13080351243312) (lf 13380115)) (node (lf 90673) (lf 8952243033784336) (lf 90673) (lf 90673)) (node (lf 54626444) (lf 7895890987624492) (lf 54626444) (lf 54626444)) (node (lf 30729779) (lf 12113446723596) (lf 30729779) (lf 30729779))) (node (node (lf 49100435) (lf 25812566044) (lf 49100435) (lf 49100435)) (node (lf 25683650215) (lf 7472851201331224) (lf 25683650215) (lf 25683650215)) (node (lf 45591) (lf 8950599403475002) (lf 45591) (lf 45591)) (node (lf 66975419) (lf 13078214245396) (lf 66975419) (lf 66975419)))) (node (node (node (lf 4758337232222555140) (lf 199973) (lf 26348652600) (lf 4758337232222555140)) (node (lf 14103629349) (lf 17479754382394) (lf 14103629349) (lf 14103629349)) (node (lf 8740691487) (lf 7259821627168798) (lf 8740691487) (lf 8740691487)) (node (lf 54887) (lf 29975173162) (lf 54887) (lf 54887))) (node (node (lf 10877042234502) (lf 214345) (lf 6626916315456550) (lf 10877042234502)) (node (lf 8200149517) (lf 6766963657297936) (lf 8200149517) (lf 8200149517)) (node (lf 54366919) (lf 8738940997632040) (lf 54366919) (lf 54366919)) (node (lf 61196969) (lf 7331286930716680) (lf 61196969) (lf 61196969))) (node (node (lf 40184453) (lf 199555) (lf 14319173532728) (lf 40184453)) (node (lf 23801975441) (lf 8947708622027800) (lf 23801975441) (lf 23801975441)) (node (lf 107089) (lf 15418152481838) (lf 107089) (lf 107089)) (node (lf 65399509) (lf 6624851509913614) (lf 65399509) (lf 65399509))) (node (node (lf 25677872783) (lf 13426109218846) (lf 25677872783) (lf 25677872783)) (node (lf 8739115545) (lf 14177439071260) (lf 8739115545) (lf 8739115545)) (node (lf 8670640303869078) (lf 7895481355115584) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17556546632894) (lf 8385582761268244) (lf 17556546632894) (lf 17556546632894)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13884da36a87921ef9e167788d4e0afa46e20c9dfe1dc9e222e18f6e3afa47a1cd646f90484069099dca15190aa783846a91584ae00784e236d9e1e38a84da1ef9de20269d460558792921a40a784a436758a46e917877245a9dfe40b85e644d85a142ac40692190a9915e4367588d7e788a41210185469028d7629ea45677a9e163db8d42344a426772a486784807e26e846a13784e202b80d2754815a91fa47278387be77882be3af801a3b8a476406647f1e4a4367588d7e788a41210185469028d7629ea45677a9e163db8d4292190aa78387be91f6427151846a92084ae3448d169096487151a41211a84621199dca778a48212b8d1234584de1cf85b5920c01e00884e234785b991cc82e20f9de2911c75677f50ab90da41210185469029e1242a9e2277a846a91c809a12b8d767858f6e911647f7788ebe917a47b3b8916291dd2fe4b164477588b86358807e26ea4452a1ca8622c64739048406151a40a2af646f7589e222e18d6201f89ba778a45e458901e47789d542ac406151a436758a41277a846a35f84ae02687661dc9d467789dfe0f182be20a879625c872e458901e46b88ae1859e19101d0aa788840691ac77277f645f0af872d8fac68e8fa9dc9101c40678390aa788a45e20aa4671d99de1917e41276c84069179dca90d9d629199d460f1a46945bd03245b646b11a9e0e8fa9e1a18598318fac6aa1a9a3e9919ddb29049dea1019e0e1e890aa7888d7e117a436758846a026816a12b84ee15887667859de236382be1cb9166409911612f86aa918c5ba38e9e1d917e41277a8406783897276c87a242a9e2235f845e90d9d6211a868e20b9022751809a12b84ee15887667859de236382be12fa43e1cb50230f1815617988ae2a1c596164e44e46b440791790aa788877277f9e1a1019dca17a8e2235f9db2117a436758a41277a846a12b84ee15887667859de23638d460af879a20c872e459916a409902e445913612f8592168440742a9e2235f9db2117a436758a41277a846a91784ae13b85621d99e1677882be1e68406052817205a9d5275180ba01b8a86445902640891660068d0a1cd44077589de20af8d8e1179c8272285ba16c8d323908e3a2098876787872e459902644584be2a186ae02b9d5201582d22fd84062ba8211917c09a02a8abd916d1624bf918d912da2e1c5999142addb290d9d62904846a42a9e161588d7690284ae784805a2e1a44942addea3db8d4a1448d8e42a8dd1915cb7a2e19e12914c9be02a8d8227b50ab77a8f6e352928a40992a24b28eda3418e4a7864baf30c8bad40ed03a42a644f4bf912d912cd6226e9dea3daa4473ba92d240c91ea27564433da8ee190de436786643f445a43b4c0916590dc0a29049dea11aa43a751876e1d8877a77f9de278884663af8d5690d84ae3448d1635d9e163db8eda4b1901e444916290c9db290f87322098832772816a16f643f1e484dd90cc466144879a90c64373af846690d9de990ee41277a87621de9de278884663af8d5690aa40a90dc4ee151856276c9e161e68f6e3b692c64079112458a4332a1a42f004873590ac1862af6427138a42300c85b9907d02e4a98e59906ca962ad64170ff8445904de1a18f9dfe1909d461899dca0558e22171a412758a41677887667888d56758806e0f1815638885c6396819a4ab90774969075905c06e0f181561188832168912e4079066066641338884621d8877a77a9de278888323558ebe168912e44d901e40b91ae4b1916a22c8eda1fb8731903d2de479640b11a80aa36084ad164cd8e1649e1a39492a2409928a3748f7277a64072689d89900c79a77a63ff4a9a3fb4b791018fdcd5e01e84918fcce4205f85bd8fbc86277f63eb7549e1e05ca3e738e85b98f8d12e4bf929d8f7c46202e869213063db422a3d74c390e1083cbce43a92ee48d420b0828032083570b20087ee20197098f4ddfe2629de98f3c0b636384c177ccf723d99df18f2ccbe3358ff23248ae98f1c5ce20c9a298f0d2c248063bf76c9dd61999dc98eecd7a27b63b732f8c3e33863b332f8b1a2a38aed296c16a18b81bd291ca5a2918bfd8ebc8721d48d2e17063ab34b85b58e9e35a106a3a30ed80552a1cd8e1314a7b2a18bda29e4e3738d8e32327639f31283958e6cc4a0e64de34c19225377cde233b8ddd8e5ccaa2e383ce8e4d22a4bb90d18e3cca60f38cd28e2d0ce4c192612a7ca9e2be63873eb8d3d3f9ccc62ff8fe6327638333089fe2a38b162bb637f27f8af58decfbe3fe63772a38aad8dcdda67738512776636f38e85c18daccba309831620183ee8d9c3728d8d0e24c390b1221cf4e258486f31383990e7c88616f886e327438b0e78be20e2488721a817a16f48832218c9a220635f3888e4d8d6c3360ec84198d5c6d28a463538d49886227984d8d4c8a222a9a758d3ccba0e98c558d2c3ba1034c5723da3452edcb662ed8c562e463470c883e58d0c16605b8c9d8cfc4621a7882e166633b1168489) (ReplayFast.packedGroup 6 0x21a9d5202e9e1277f876e1dc87567589e2277882be3af879a8eac73690f84b9784c85e7728406775889a8f19de2721c7663f5501b406801921addea2179dca0e79a2a91c9e0e1019dd60589d462649a2e21a9dfe8f19de21d89d620f1983121ac99e762485f00184ee1019dd611a9dea21a898625e9dfe783876e21787721d59d627889de20af8ebe1199c8676ca4aa1e68736459902644584be12e8d9602ea4a5721ddea1019dd621a897a783898677f885e71f800611a854e78485b521adc7e0e78406775846a21a9e0e7219db28ea803205a817275182aa754821e584961e1a29e1e38e8db616d893213a63ab7219db2001854e71f840611a85ba784ce3a3a95c8721a9e0e71f9dea11a9c861e69de221c85b221a9e0e77a9c861e69de221c879271f846a010a3aa1d45c8771f839e1019dd6721816a05c9d460aa9d52087867a5845c8721a9e0e71f839e1019dd611a85b216e8e3a787867e68b8932689486b71f839e1019dd621a816a05c9d460aa9d520878682584486b721901e444886a77a800613b84067758e3a7878ea61a1854e76c845e1e88d9612f5c8771f839e00184ee1019dd611a915272186ea1a1a461721c39e00184ee1019dd605a81727519d521a0821e1b95c831a186e921ac86a71fc49600155db21e8fcd4aac45e1e68731458d2de46d50c70ff9d890e7c406775839e77f8602786486b11a85b90e7c5c61019dd61db9d6221a806e01f9d467849e1a1759dca11a9c82722816a0e7486b171876e75884067759e1a18185d6751886a7724aa738f8c9d21ac75677887727889dea05a846a7209c8a4318b86784839f2a9839e38f8c9e21a85b1431cebe7868d5605a846a7209c8a33d90467848aa60e78e1a3b990a339292ce413d2de4a9504b33d904726e8d622e189d5408cf6e3774d4330b8ba9001c406775846a00185c635084ae0269d461819e19350c006171a40a78489ba1019dd63508d7e7869e221809dfe1db87567589de277a8b8601f902140cd2fe4584baf41290c5001c00677a4b833248ab522bd03a4b5483b3da8ee918cc0da2ff40071019dd618c9dfe26188ae7889e1a35580067518b82778876275883c622d883a46e4b8322b9e227868d563af8b824a9902e4b388352e0c8ae7889e1a3558e5d20ed0324aa8e5d20dcf6a3b6459347a815f4ae92d1001c406775863277f89860268bae18d9dca92284620019d621d89de220ca43616488b1001c63277f809a2eb88ae7889e1a35586367728e22118a48a0619c8671f80062e081b6396929e407912e90d859e20b883620e815e0569e0e31f9d52762924649283fe413904642290e609183ea57640071019dd618c9dfe261809a2eb88ae7889e1a35586367728e22118a48a91a8e4e4a792a6407902e44b90a24b3859e3ba8006005880a0bc646b22b9e227868d563888406775a46739386ea46ce4a24a84baf101846a12b8d763ac463322b9e221019dd611a9c821db9d6277a8632026864a12ba40a35d9e127858b8614d8f6e66a8bae66c463377a8756778876e75888ae7889d4601b86329029e1226e8d622e190232758cf70af8ebe11991de47a901e40c916242992d2408873518cc75677888ae788846618c9dca9229e1a3888156355859e44b901e4a78cf5408cee21fe82f133dce5278648af91a902291986367518cf691f8406775877a1d99d6277a9de20f1806e26184660af88ae46b91b246d901e409902e4589156428a45e1ba87f20bb647f2098cf610190229198636775846a92b81728db85c27878d1e92c9db21178d961d99dea7788986140a49e91f64b303484e192bdd461019dd6754821e053877a7589dea0f1806e261818e1bc906a928d3024554cf74088406775846a33d882692a9db292884e200c80d28db9d521a29e1d92ac406775846a19f867a929de1e75481728db64a31019dd611a8d1e36d85c278781721a29d51927c7921e6a49b76ca49713684de00c8d1e1704cf7408a46618d9d461019dd611a877a1d99d6277a9de20f1806e26184660af88ae46b91b246d901e409902e458928a428a45e1ce82ee1e4879a33d8d021fc87fa76c8dd2924c4de920cdaa78564674088d7e1019dd611a84ae1de8766008809a7589dea7789d460f18986119a46622b91ae407a4824589db21e6a45d919c46a20985b1408cd7e1019dd611a9dca118a48a91984ae1de87661dc809a7589dea7789dfe751898620c9021919e48a77284627868e221dc9dfe919a43644b91361de8766407902e7589de24a7916a0af873a33d8e51919ddca20ca465922ddca1019dd68ef866e92280d2754648f2639021922ddca1019dd611aa3be19c84e236d9e1d4acd0424ac647f91f86e9921d2fe444647f45684be446d02e44663ef8fb9dc990dc5c690d647b44492fe45464772718c9d91bcd3e01584d634f80563d4a4570d187e190dc59a904ce2278650ab4c09131101e436758a41277a846a10185469029e12921a42677290aa783a45612b801e)) (q (ReplayFast.packedGroup 6 0x43e90fe4bf930244b919239a84760019d9e116a3c613780360348d2236d87527549e1e209815a38a86a216950c70019d9e77f85c611684ee1bf8f8243e92fe44b91ae36d90c67879d5277cce2a1a8815a16751af20e834a77f84ee17180067678f8243f93024648e6a43e92fe44b8556785847611684ea00d80d2754815a407882690485a1407c00611d87523b1878e77c91ad39addea1e487be2038972783483b171847620e9dca9059db240780d239a9dfe8f186fa1bfa33e43184e939ace6a20e9dca191a4d60559d458cfce6a9059db220e9dca77a87be7838f9277f897220b873e6bd4e6b11da41676c901e9369e16034a48220e9dca1719dea0019d9e39a9dfe8f186fe43184ea1e487be783897293250c7034a3c69208f8243e92fe44b8d221348db67878e2a8cf9e0e937804243164df11d8006767845a1d48826168814a43163c79208f8243e92fe44b847613884da36d87be8f164db36a855692c648377a84760019d9e13b852a92084e139ac83a772864675181560019d9e01c9e1a3888d5e9059db240785c611d845a12290fa43f92fe4c0912e46485a239a9e0e242869e2399e1e36da4b21559e1677a875e2048f6e7884e6b20e9dca7868e221718006767845a1919d46055912e16888264ada41676c901e03484761ef899a13684ea25686fe3488d8636d8fda1d49e1e0108e6a2b08205407e41676c883a7729d52407869a1a89e0e7878db61c0a4bd407c83a772815a1718006767845a9368f8243e92fe44b901d3e0c006767845a3e064db77a8006767a4d677fa41676c883a77285c611684ee14a9e1636aa4be7838a8725c882e2a164d720e9dca1718006767845a1919e1a7518d5e388807216791364b79102124641720e9dca1719dea0019d9e13da4d29059d52922c0ba1a4845a93584c233b8cfe121a48a93164d7116911244592fe4c090fa44c848633ca4c5934c00676784f6171845a783868e1e88f9277fa4624bf90fa3e0cf821214f931718006767845a1919e1a3e49d45905e4069059d89911cbda2f7a3c946ed2ba46e51af0b384760019d9e1d48eb63b19e22359a44646b64cf3e98fc9932c45a3548f72121881243f930246464c7056869216763ab1a58d968ea64c38f488b192fc4761ef84dd905c27290564bb0ff895592bcf3e3118e123e2483b20ea49f18b9d4618a9dfe75883c61719e1a0019d9e1168d5e01c9dfe12491024b791b68f488b520ec006767845a1719e1a357862e751807218a9dfe124a49e44092de4a984761da9e2292b88398ebc4761ef87528eb8d2200c84e920ec2ce0019d9e1168d5e01c9dea12491064ae92d20c28b7a20e64b711684f61aa84bd92bc0067678d5e0088e5a38685c192ac836788649f0019d9e1168d5e01c9dea12491024b791b62098872783897222c648f05c85b9918d11244ba461275c9ba27550c743181fd922e44e43e51ef49691ed8fbc00676785de182a3ed91fe48643e4f9338881563e4a44e16764733638dd991ac60e78664631a3882e166859633f800e1326447441a43f4ae92d23b6643726e8b86274642f3f68959900c4763478d2e13a80361d463c77879e0e8cfce2a8cf5e1343f9c7f92886e9409c47640992db00c804213a8d221d4502711d92da13a803603487527548d2e19b90254b6cd1e36d85c27878672772528f0019d9e17e9e1946bc45a3598485459ce1e3935043053821e063502f44092de46d88b1409c5c2772501f904859d3e4d0fa0019d9e01c8006767845a1248f833579e1921ad0424b644073e08bde3e4439f4b7928d001c0060e7854e1018eb1217c0d213a439f21784068ef9db277284620e7800613b9dea40b886a778879a12f91164099132459901e77f88324aa8d06166501f2179dca118876e75882be1cd8ebe1dc9e2121ac40677a9dd621a8986911486b71f902e21a885e101a3be76c9dca0e7800613b9dd61d59dfe12787627589e1a388a3aa407915246b86e678488b58eac462444912e130800e167506b4c0906940bcd020018406217a3be76c9dca11884ee8f1a40277f87561db9de2758902e0af800e8ea64038f180061019db233f9dea217a3be77284620e784ee7758986900859e00384ba444901e45486e9900c4067759dea261a3c60019db2217a3be772846213b912e44c901e409918e445881212e800e40b9de21d98f6a78863c7001840676c8cfe33b9dea217a3be0e784ee775879a778875677f89869199e19784c2160f181be751502f21784068ef9db277284620e7800613b8cfe340859e44c9136409902e77a911645a879a90b84b921ac006125814a21784068ef9db277284620e79dd621a8826165912e44d901e40b91ae45a9e123409dea4aa9de21d59dfe26188b1784c14a2179dca118839e101a3be21a88261659132409911676c800613b84be8f79d52058a4027589e1277f87568f164031d8a3c79009de1784dd462179dca11884069239dd521ac006101885e8ef9dea76c9dca11884ee) (ReplayFast.packedGroup 6 0x90090c625e85c27549dca0569df21679e1e33c8d0636d84ea00d87523b1a4a925ec0d2217857e136487f15d928e77546e777a80067678576775851a1b9466b77a8576775897a0019d9e146868219a9dc91a0ddea15d9dd625e8006767851a1a08972754887e05a9d461b9c5f6087862a21886e521fc59677a80067678576775851a11d887d25cc59677a80067678576775851a11d817221fc5b2171887d218e4a243f4683165857677584761a18682929459777a8006767857677588261659e0e25e8972772886277f85f240b8629348c7a2365a4b5217cdaa217497377a85767758596783897a0019d9e146866b172866a21fde1218a47c771f913118addea0019d9e15d9dd61468f81165c82621c885a77a80067679dfe15d9dd677285ca261851a21f45770019d9e25c9d4601c87c6165845a15d8826216a3ee12091024b791b69309dfd15dcf9277fa33e1f18f8243e92fe43f93024a2911234b9dca4b69e1e3a48d223e49dfe8cf87c68f4859618a800615da4066674d2311d8f9277fa33e1f18f8243e92fe43f93024a2911234b9dca4b69e1e16587be348901d4b6c59644b87c677a84760019d9e1168e2a8ea9df276c9d521ef8d2203484ea7858d8635491633dc8dd134bc7c6165862a11d8006767845a16c85b6010817234b8e3a1d4a3ae7549e1e1e49db21ab80ba12e4f9325c9d461f19dea0019d9e1d7a41678891024418d663da92de4ae92a64b49e1a1848eda3418e4d25cc62a11d8006767897220e9dca926847618a897220e9dca3e49e19431c4764b6501f7858db613a80364074f9338880067678d5e1f18e6a3e049731f185960019d9e21c885a7729dfe1768f8244092de4a99e1a357a35d1f1c59677a800676784f614a9db23489e15165c7c61658006767897277f88629269dc925cc5960019d9e1769dca1f185960019d9e218a46a77f45971f1873e16548674589101165c86625c84ee1f18006767859675180723e44597431886625c871213b87c62099e0e18a9dea0019d9e1168a5a06f9dca0528162754869a68985961e8913676c92de15591027858d5212150c7219897213b87c60168f9325b88260019d9e11688ba120902e77f4973219896e1f1882643188ba77f887f40b8f81219de0e18a9dea11d8006767886621f9c8a1d69dfe25c9a4e66787a23e45c8b18a9e0e219887e77a90c666799961fb88f61fa99b263597020ca91af3138395431ddea11d800676784f63e4c52a9249db121fc73e1f148671f19e0e18a9dea2199db21e8873e77a897e693486713b85560019d9e7858d5221f9dca1f1862a1cf882678384760019d9e116886613a8db67878e2a1a7859a44d92de4408485219de0e77a9c8a03480d6754869a68b9a2625c88f677f98ea219841921fc7c6783862a77a8476722886221f9dfe25c873e69387a276c9a2e2499a962a19e1e40086b236ea3c52a1cdb638ea42213a47c7783862a77a84760019c8a3e490c615d8a8677f89728cf871669a946620b9dca16d85b268ba40200c802205c89161f1a3a663d4a872a18f9278390c61d79dea7859e223db862a101897e6a489a67624a8711d862a2a19e19431c4ee18a9dea11d8006767855676c87a28fa91ae4319dfe25f88123da875e78850c711d862a8fa9dea1e88006767845a8cf8f8243e92fe444a46212f9dca3659e1e38e85b53e4de0e18a9dea11d8006767a41213d852a3e49db27859dca9369d521a690c677fa33e20b9a29431ddea0019d9e14a9e164319e19904de0e18a8006767a412772a41e77fa482926c5e2786648318a9dea76289a625f999d907e33e20b9999904de0e18a84760019d9e90485b205a9d461849e19905c006767845a1d7875a7889d62359807a123641318a847666485b216da3ea00c8d1e1389db13e4c62a77a84760018f9276763c72179d513e4c4f616d9db23478f918cfc00691a9d9d46bc45a46391964bf92ba444910612f84ba33b800212350c70019d9e18a9dea11d845a13b84f676c8daa9369d522a18f927728e22056869a16791364b791028fd875a7584f9316c80321384a870019d9e17886127729d4620ec16a16c462b20e862a772864675185c60019d9e1169e1a01c8d5e77a8a86785852a12291024b792a68d74a8720e862a7728646751800676780727868e2235785c677a845a2a18d2276c84f61228e6b9079101348c4761ef8daa15584dd2a1c83a18a9dca77a8476783a4d23e49db21a68a851f0c32a1f089552a1e4da754483b2a19dca1719e1a18b9d4620e834a39a8d227884e6b0019d9e1169dea77f8d5e01c849244092de46d90fe4c0919211da3d23da88b2208881620984ee13d87929264d232a19dca1daa49d2a1c7021719dfe77a80067678a8676c84f63e090fe4c0919220e834a3488696787898a2088f723a49e15348c0067679dea13da4d28f4a40666e4a8777a80067679dfe171847611690c6348852a7858daa936a4be7549e0e056869a2a14d2320e834a1718f82))) (q (q (ReplayFast.packedGroup 6 0x3a820a75247d730a99a91f4c7d22fe87d596bccaa0b9831678365ab964a55a66b65a73d3a481968c33230d8391967c2d60b999aa966cb6a3c58ba98cfccca8cf5e2350aa51e66c900a7886593667a51e66ca5925c08806963a59a57da53230e99a205080ea75f659b960a58d965cae608265939638cbe95a658f667a51e66c901266b658b252a3a9961c12a8e6658332f942d047c11e043805595fc71e26d657b3318fa63d3893e3fd65773128391468d30646865734c3917995acc4233865674c392322f365633d08f4a34f654f32f8b5230e8cd9927d31a926d2c248559972d38ab550ad996603942a927a51e66ca54e2f58bde300a56657da49a6358cba0e9832295699ae30e8c4230a99a25c099aa03a87fa32a82e6783a5620dc649b94799b210c99ae401a49a66d656710aa56a635654f95398d695a95f695699ae10f970294799b21fe8c2695699ae32f83220e98cba336a56694799b21fe8c260c88cba24aa3464388b524c399a242ca56f03a837195ac3220e98cba94799b2110843666b970230590061fea56766d8fa6959836a42c930e438a3462489991959c2e666a88d2957cf163f2654f94799b2332842a10c842257d99ae5c08cae3058ca6401831a1fe99b63e989423fd8ffa2fa8e623a199926698b0a0738cd249792664c392ee48290ba2b7836a27d82d60b999a23e499a9927d42a6039996667a55e95398d6665a51e66c999e1fb901266b8c3a310842e66881425c095f61c8a49e03a9dcd957e51e66c999e40499ae912ccbe93d542b603999694799b250a98d632e83a60c8a44a300a54e667a55e66b8c4230a970266a87fa0b98caa0da9e0e958d0b23b4930e438a34693c890e666655f953999e956e51e66c900666da5573e9a5532348fcd953cc020c8a51e66c87ee8d390e24c390b240499ae3108c2a5c099aa952c2e60da644b91299ae94cccbe338644b6038ca694799b2305a53266783a632e900666d8cc6952871e91295f6248a346438930e4978cd29448afe2c299a26698e8627f8a8e2ba654b94c999e94fc8d226d653394799b294e99b6331901294c653b947900a66c542b603a51e66c999650a8be2300a53a66b8c4230a970266a831a1fe8caa0b99e0e3b4a53e950c8d23f5653f66597020c6a51e66c87fa0da90b64c190ce667a4b6666a34a40299b594ecbe22f7a51e66ca53e401a4ea66d542f2d78ce550ae54294e99b62508cca50a942e3e98ff63fe8f42908a5473c48fc5950ccca94ca53f94799b2404999d94eccca94ca51e40199b194de51e66c900a667653333899ad8d2ccca253a34994bc3022ea652b0618249949cb362bd65233cf8f8593cc8be93c651f3c0942a50ba51b1018df6379a5179438d3e3ea8fc5942ccca94265133048b0e334638737da385943cfae3f1650b24da349440cb6a44050f747690f5941cb4a33763878e18fc5460d2ee4606503499a4ff4bb90b993ecf3a3cc8d3d93dcb4633664f33ec8fc94b3d2de4b364ef3a18ae993accc6250840e3268ff5904ccae0eb8cd2497930e0c5891690464e7334a41790590e1938cfba3ed8d3d937cb6a2ea4ba32768ba1935c32278564d34749c7e0fa64cb06183d5930cb6a2e864bf49c926d92dc3aa22883d192ac3d2929d2da42d512f0e9831644b83e5928e3620da41470c59e15050c1420078145754cdf6754649f1b4999190bd1da49d4eef3cd8cc63bb8efa3e9a42d926c94291a64930b99db32d99db1922cf36920ccc691acfa63fd64631cf888990bcff2908ce7639f8d3d907cc4e0e464174c3925d904d0e20f96407332893a0d0840d900cf1a3e35d473139d458fbc3b607a8409783cc0e2d99e0d8fad26e8f9d27247463d30b5877d8f1cf3e8efcc463818f8d4c2d30e4c263af3ec8fcd8eac73e1f6633f25183428d25e2366d8a472528a45787c9fe2a05e1732e88ea0eb83e5784d2264c191f948ad2ee48a5e0f2e4836a775d2264c190b576ccb9248a92ee43483d1754cf363318de634f8fba39d8ff1751c3320e45c8b3bb8efa34f5c7f49c90f14b6d30643352d3438930e470528f0cc8f4e1f651b71fba0f944cc3a68d3912f0f49113438930e432510330c8ba9431cf3640bcf0a409cc323e1501f3068cd1122c0821224f932768ba534dc806309837134bc16a8f94d0736f8dba2ff4a473ef897b3d38ff525ccd4a3d98dd121fcd3634780ca13846e749c90c11a0d03243e466b35c8a46385463b11c816a18e85bd18acfde39b459709781bd15dc66a21f862a77a80067678576775851a165a3be43f930245589921ba45971b99d5219a9db2165887e18a90fa4bf92b64449dea0019d9e15d9dd61468476116868205c9e0e170a36e3869e1e19f8d9625c84be39b896e1e4a42d1b9c66a76c859621f862a43e92fe4449dea0019d9e15d9dd61468476116867a92280ba77284c23659e1e8db816a75189921b9466b165887e18a91064ae92d243e92fe44b85767759dea11d8006767845a19a9e0e1ef9026) (ReplayFast.packedGroup 6 0x967917a1f552273cda63945ed73669a83aa45e9a963318fa63cd8ff23a19a868e58c323119a8a6a08b0248963973cd9466518a3c945ed73630683aa45e9a4e98f8c323119a8a6a08b660b992262bf8b026a18a8e2ab8ab627281868e552270b98b663068ca632b901e498930643392260f48b92980c89a974ced23f5517b5cd87f245e65cf3cda4e7313a6398f2ceee3e1523348c81f971cce066685c6f3cf8f8d668cf021015233313946251992033c090c366b8f861018f328e14ab3107832a33281f210283b20ed811e21b41fb1f5a59e6a481fa9399a8e32f97362028c269539a8203c8ab26a58fa643098f625e942e693961e0508f260c69c7271b99a275f90b242f930e4b092324808bce992a52e27c8cda6a18bde3a1a3c92ace59e6a481fa9399a8e69a83aa32d8f9e5cd87d69539a8203c880a3098b4632f8cda30a9a8a2d98caa0b9836242c90b64c3930649190ce4898c7e0f38b8e2a281862728ab150bccbe10b942d939d7363099a6a4019a963e98ca60ea92f73f38fc62268ed23c5a4926a241fb07e9a9296792f697c9a8d8dfc0ee97452f769a83aa32998f64019a963e98c1632ea37e58792166a18b0a93992f58dfcfa633198f632e946251992166a192f6438930e4978cd22c09a823f3812a3f18ef63c48776908a39e2fe8ff14bdcfa63318cba9819a4e3d38ff6237a6020fa52173318e86482cff23fe8f4e25541fb07ea56a6a341fb6a492166a58fa625e9a4e3c987d61fd8c163298cae5189466482961e9739a8207e9a862c28cd249b92724bd8fc63b48ef63c48f769088dc62cf8e9d07ed61e25e9a4e33294621f58e862c9a37e3fe81fa68b87220ff84da1b384b681a65cf3058cae3e98dca944926e49c92f6973520b0ca841e961841e6a48c1632b832a6a0a66e2d39209882cc36988520b3e99a9225e9a4e3c987d61fda3ba482497b332895225e520b3e9a6726a19a8227d9a921f58dca8828e622b4920a4c392e297363bb5198a8a2ad8aae3f181b23c5a3b9882c7d63e98cca5188ff23d38f4a6939a2e13784b688266733328e8607c8ff22fca52599bcafe33294625198b026a181f22a3840a2bb8ab60ec83b628281b2015666b2d98b8d485da9295a9215999ccbe3388cda998cb5e111665f20087fe5d2665b32aa6570b99e0d994c0ee094660b4b691c5974e52e09391fe4bb9091971c6e2072a4d39348995430d7360c583a632e83de309a60a42c90b642f90c24c393064b0927243890ce48092f60f988de5cd880a309a5d232fa6522f78c2a3fd9a8a6a58caa0b9a5c622683d1994d73632f8ce233684462bf8b562cc9a826a180f2993c9f628f664b9538b2e6a0a52e6a166470b5980d76cccaa76c66433138f8598fcf3e98ecf023e166373cd8f8598cc0a20c2660f1e0a60e1e1662f24b9a2d98ad0ea46087b940dc01a49690354a3c94a4a366272268fcd988cf1691a661f0c58369986c0e60dc4bab3f28baa22682d60f4661732e892a8d14a473318a4597dcfb297d66132d982d62e4660f02884ad982c31620299a1981e5fa68b66030769a2d97fc1860f365fb32e89228d164ef27fa4ed423d2da42365f73b488c63f265f332f8c4293d509b476909997be4fe42465eb30fa449979d30e48261f71c8a1f68a464633ec88c691861f787d890223c9a65978c7d60509dce03980ee5ce65df02181bd976d62203c9591975cfb20ddcf023f143630dd8bbe0d865d3372a54e6a065cf3dda5cb3b48fc550ac92650a65c73c88fca3b4a54e3dd8dca6a0656b32f842695a659f231a3ad964c31a963c4b68dc87ba95c91c1956e4fe472653b1b886ca584599b2da999994dcafe3ac4ba32da8ba13e4cb6a3e4652f3728c1e03b89f62c18a3d8dcc6ca23c899587dda2623e9a45788d00a6b359b740499b34039ad166bcf3a3798f7d66ad0066a5528f1cf928d669ccc63cd8ff5668c36a0dc82d60b980f26a29a82350cb6a3c58d41667c4b687a599b3bf8ba9664cc0e95257030ca8cca107840a0e6839207a9701635e1f614fa37145eda2e3cb892612d831a30687ba45e930e42c836a0b582e66a2980f3c091015c0c2f6047542b12d87b94c6c6ba4c6914f4b0914d485d0066a347d748588d21f55217603999e66b8cbe50a9e2263599b2666a53a23a99b63d38fa63fc999239883a632e87d622699ae9538e8666899a627d81da0fa90e243b930e4b090ca485a44a2b88c2a3108c5e66a9702947c2e60f4646b2daa52d788d99e66b8cbe50aa53a66d8f4e254a46966cd99e66b8cbe78847d71f599b657dcfa63f347d766ba59294799b232da53610f844210c980e5c095f66358c260c583a68eb999a24783e6438930e42ca54e66880ea0d982e61f5a59d66bd9ae956a58d0bec3060be8055970ccca0d083ba10665bf2fd8bf21f665bb2a38c9d96dca8e2ad65b30bf805596ac4e21f7659396a88d296465ab96489ae50aa592664893a635a5aa32f942e57d81c6338a54e3108ce666881425c08b2e)) (q (ReplayFast.packedGroup 6 0x329945a0ea88a242e897a66d9a9a03c920a68e9aae6408b0290450bb19a810e3008c4e30c81fa30f87d69678c4643c8ca64338fa62f78bd63fc945a2288e8647590ba51c9e2251a50bb1f58c0230c8c463138fa62f78bd63fc8e8632988a24758e7639f83aa42e917a1378fd61018c463138c3242e8bde2f58ff22f48e927548ece1d687564899a5a68e86ca66752270b9920a7f5851e80051ff4bb91fd2e3cb660b9a4b68e48b8d475ccae5ce972e5ca973e8dc8b02475a42e334517b3b49c8a51ca4924de50f36a89a766af9746438c0f21ff9209433d0ce1ff900e5d350cf45e900e8f2410f19a922604350bb4df9476788946d2acc9969568371043c10e71c8669043c66a07ea59e1f5810e43c90e248c8ab207e866a1f590ba9998cca93d50bb23b88a20ea90f26a8974603c920a6af8efe66682d60d890b642e93064bb90ce47283ca26581861b8962e49bcfc62d38b8148cc1fa19a810e1f5a59e43c926e438d0e245e50f31f987fe98f972d438cca64039aaa5d3a3ca03c999a0b590e1043c66a07ea59e1f5923204387e6912a63e697410f1f5a59e07e866a48c810e2ace44a6b3410f1f5a59e07e866a48c926e22888ee0438ab13e1d0f28f989952acc7d6258a63e2ac8cbe3368b5e94ea1f52acd90668f9a5e3cb8322963410f07e87d6967866a48c926e95a88ee3e7810e98f87d668f86ca256a1f5043c41e51f947a2ac9ab26b3832a1f59a3e1b28e664c68f3e21b8f8e3e19d460438de61daa5a94c6da3e6b38cb6332895a69784163cb84b6070931a3f8526f9129a7548cd2321f9900e49b523345e88a20ea8cae48c900e643a63e6919a6631592d28dc526f98f9a6548cd23223b88e6691523348c88a23298cae304900e523948a69186ca26591d249c926e9448cd258d8b022ac9ab945ed00e69f4bab3c08fd519ac1fa96787d619a8bd62f78baa3e98ff6237945e30e8c4a30ba65e45ea65e32990125d29a7a6b09a4222882e61b2a4b65cce60a265545f1f5a59e07e866a2ea8fa62f78bd63fc8e863fd88de8d1a54a997973230a945a0ea88a251799b66a680f24829a6e6b05a9b6a79a9a63e8caa0b98cb244b5a6f482990268e9aae076a36966dd72a5cf96e61b28cb2934545f1f5a65e50b9a6d516d45a51791d95cce65e66da3526b283aa5cca68225e9905952cfa62f78bd63fc8c4251e947e476cfa699f4bab2ea8c3a66c50df47690dd66dda7a4049a752eacbaa66da66e98e8c2a997a3ca402974a6a99e226b063cb5d39aaa6b19e2303c920b32a82e6438c362929a4b52eacc4266c466b07ea59e1f5866a99790e29539e223e98baa45eda768d49aca0ea920a25e97312eade223e9a65e32b8ca6404974a69e8c1a0ea88a22ea921664288ea9714bab22883aa3e9897a698a3ca0c691c647293064bb90ce42ea54a6b08b6a3c58ba9449c89a3f250e31f581fa19aa65e96790e2449a3469999aa269d99065d18c2203c83160dca362785512766da66698e50e31f581fa19aa65e96790e23e9897a45e91262289a6e50b97326b25a6f1f5814294e8722978a5da77357335d19a3e69788e63c9a591449c7d65cc9a6e69d9a2a03c942e1b281421c89dcd438c1fa66d8cca93da63919ac1fa96787d64499e2219a90e29539a768d483aa48288026b2520b9539a7664188ea3e98cc69a09209438cfa632b8ca64049a7a64292160ea88a223a9ab697187e669883329889ac2301a64a438930e432925e92d8cd20b58b0a0e5812a58c65c79929a4243886ca4c391c2265466b96781fa4499e223e98cc61f5832a95a897a9719a768d49aca51e947e6979a3e0ea88028dc91c64c190ce9889abe32a8669971e59e07e91267888fa625e832a33187d63299012521948269e9a6269083aa22887e68dc91c64c190ce19ae4b60f582d6061a5c61c88b3e3aa8eb22ad8abe39d8e7e37e8c869588669971c32a107812a0e35e2395399b378899b26b25e234049e21449c1fa96787d6981a67633191266a89aa669b8ce2336a56a20083aa228843a2cb98fa5889a9a32e88ea971512799d8cc693da6763e98cc61f5a59e07ea60669da3526b283aa2008c1e449990632e88ea9a08ff23c68f4e697a4d60c890ea4bb923698892166af9ab22d989f62f3668332e8e8668f9ab21b2a4d3076a4d1449c7d66b28dca200a3523e9832a25e9a5e68f86ca12da37247292ee449854203b962e1078fa63f38fc61dd839199fcfc699ecef63c4a42199dc7d696781fa98181fa912a63999bda7a4029a7d98ede226b2660766da3473e9917b45e90126a9517b404917a0ea88a299b8f4e32b9a62238a606642a346438930e497921698e66073298cae98191d249c926e944a63a99c963199bccc632b8ff63fc88de3a1a63a497926e4c3927243891d2981897a404a64b6429a426ad81da0fa663b3048ca632b90123348b026ad6607404a3cb6909a628e5c7e68dc52334039aa945ad2de45a517b4049a7907ec1fa45ea5ea6a3517b48c81fa) (ReplayFast.packedGroup 6 0x6a2973660f9a8e92b926693f925e979844e1e99a92309836a0b58d423c5a4de2f79a824019a963e9a6723fc9a8639889f68ee8ad14c0c3422548f4e915930207ac1ea0be61ab5cd983e6a3a4ae499a4fe4988de24978ca632b80e21e99a92309821607e8b660b9a66a2e489ca01a8ed61c6a1aa0d58f5e9598a1a6a08e0e29e61ab5cd82e607e84ee664831a0c4a0128a586f6456a3fa45a84821cda1aa1d8a2cd941ddd60d9650393d9a89915c4ce91564f730a8cd993bcf6a2e464db38e85bd925ce86917cfa63fc4b433e992151e9e45e9368b421e9983e5cd8c1a92b926647fa4fe991a49592bcca6909645f1e98c3293d983e1e9a5022d09736306a42649991fe93fa45e925e4ae0d9645f99187a5384c12e384a4962a04b439178b42936cb4a6a364af07e97362f1831a6938f0a92ba4ee6a04b4360f87a691797363068ca6909926647f8c322d08b226a09a8627da4d993bcc323cf8f0a9308f8a2728dc628d645f60f87a694080e207e97369179a82308a4ed940cc32329a4f593bc7a630ca4ee93dccda6a364ef03881fa1e9a45e6a08cce113a4d25cda42649991fe30ca4db3c2a4c22728a36371a4b1934c9f227d9a8607ca4c72a38aed92ccefe101645f276a3cd1e9cb4e91787a660f97366a282e632a8c0e07ea426498926637891fe93f8b920d98ed22f1831a693a4ae6a0a0038008a3d925cbf23e264930f99a2e248892e2459a4e6a58a4669a47a72d387a6917da8e807cc3e33647a7038983e5cd9a8a0b98caa3038b6607e8cae333a426113925e4989266378a4fe99a89ca8f39a82286a45e06181b209692fe0ea9a6a8e49a4e0c6999295987a63cb9a96253a1f60c2a01d917d83e5cd82e63038caa9099262378a66a2728abd8fdc66a3fc63cf3848a798e9c9fe29c41fb07e983d69bc7f269b638f0338bfd8e1c9e6930637f0ce80556a6cde68e1542b32c9a994c3cb068df521799c921544bccba44b530732aa4914c0ccca8e952ff32ba38d4bbcf2e50a462b36286294bacb2693b52df330a5254b2ccae944448b35a84894b0c47292552bf351916520ec62e20e52bb117a4c54adcd5a2754a8711c8a854a8c466917529b145a3cd16dc46e16d5273116a3f50faccba0fa44bb11784b91cdc4661cd473311987311cec4661ce472f119872d130c45e13044cb11784c912fc45e12f459f118859d168c462168459b1188599169c46216949cf26e89cd274c9ba2744b972d98b95121c45a121449311684912b5ccb22b54b932d98b912e2cb662e243f332e83f10f8ccba0f843ef32e83ed3f8ccb63f84ae332c8ae12b7ccb22b74ad332c8ad12b6ccb22b6448f116848d120c45a120524749c924540fd27240f50db49c90d940ad2de40a524f4c0924d4a0d3024b251e34c091e143fd30243f527f4c092a1451d2c245150974b0909544ad2c244a52374bb923549ed2ee4ba523b4c19239490d30e490519f4c3919d452d30e45251bf46f92bd496d1be4a6521f46f921d47cd1be47c50834969081417d25a41751974ae9195429d2ba4294d0f4bf8d0d406d2fe40652574bf92b541ed2fe41e4d0f49e8d0d494d282343524f49f8d0d31fd25631f524b4938c7d491d25231f52434918c7d48ed24a31f4bcf48e8bcd48fd2422f3523748d8bcd40fd23e2f3401b40f801940ad02a006648f36384c711784c590bc3220f9ccba0f964273068cd332b8cd12e8cc2e2e84c5732e8c55904ccbe9415c6f3139c6d8fcc4429604ce33318ce1411c07e411485f11b885d77cc46277c63ef11ca48d8f9c46e92c4d2f11c8d2d8deccc68de4a9f3308a9d8dbc4728db49ef26f89ed3b3cb723b342d32dd82d112bc46a12b44e711b84e513ac46e13a45b311c85b1339ccbe3394cdb32f8cd9138c46e13844df11b84dd136c46e1364bb32da8bb12e9cb6a2e94aef3308aed33accbe33a4a0f2708a0d170c47217063cb11c85b516fc47216f45bb11c85b92bcccc22bc4aeb3308ae92bdccc22bd4afb3308af9400ccc64004ff33318ff13feccc63fe5d9f0019d9d778c576778475311d875121bc33221b44173328415102ccca102440f332840d104ccca1044ff73318ff53ffccc63ff4cdf30e8cdd8e4c946970637311ba4d98d6c4728fc6347189a42587dccca8d6600337184057f5cc1a25498f69049a2d106ccca1065e2323790f1754ca022ff5a9b0f88c762b54b2b27f8b2a2a05a6f0c6901f3068cae0dca50240759b73118e063df59a70218135667cfa625e599b3688e15517cf123f5545b46890e54dfccca8fb537b25183421f64cdf32f8b3a33751e7394904f41391e54c6ced210152330cc8395489c1ea07b8055476c32a8d251d792a836145ec4268cf43030c0a5a143cccba0c583e5433ccaa0b9a4b542ec2d60e4466b3eb8faa34f410f07ea59e1f5866a0438bd62f78c4e30c8c3e31190f24338fa63fc90ba1ff937a4df91d942ec7d696781fa0438c0219a8c4e30c8c4630f90f24338fa62f78bd63fc8e8666988de)))) (q (q (ReplayFast.packedGroup 6 0x3b3c89a0f64c2f24383ae90b4a4331d83e10d3c8de3fd41eb0d381ea15dcb4633941fb032857107ac1ea5879a8e4c69a8a07e8b0e8e98c2e6a041fb07e9a9260f9a8e5cd8c1a07a961e92b926647fa4fe15d8a426a080ea0d983622f19de1290c1ea4c69a8a276cc2e2cf8f922768ecd15dd73660f81ea5879a8e92b926647f81fa6a4931a6a28ca630682d615d8c2e3c59a822ec80ea2728a3a2908bc63dc901d07ed31a6a281fa382a4b14c6da8e07a961e4c68afe2c38b0a6a09a868e08a8e2ad8aae693c16266ac9e206f531b4c69a9260f973692b926693fa592693973660f8ca666a8fa63d38a463fd9fd669a531b60f97360b98ca607a961e07e8e0a4c69092499a4ae4b28afe2c29a826a18c4627fa3822a38eb22ad8a8207086be06180e209065930c687fa664658f254840d8e9c1ea58781fa2bf8b0e2c29a826a18e0e276a3a5952c91e43c5a2f93f9a2d94ece0a1014a3f27d81ca28f9a2d941e5062e44a3f47f8a3d0d3c1ea0d38b4611565272f18371944cc922ae531b5cd8c0e48a931a2e464ef93b8361940c0c204e64d30c581ca50a637f2539f033ef8ff563dc66a3274f833b4a6110d3c1ea63da37e3368bda93d9736587a54e6a080ea07e84ee3e0834e786c0920218abd0d3da8a5cd983e0b981ea587813a00d80c20c2a3b27c0834e6a14f837679e1a3578e5e4a9a3fa3e064932728aad915cc922ada3cf2ab809e27b637f3368bda9539a825878b066a18a8e8ec8ab62ab816202781bd449d1260f44ecf2ab8abe2a5809606f47473d187463b34bcf2f3a3c228f62cf3878d463758e52784d27e4a247430ee84190cec33a1d05caf9798add68bd0ea484942963dc1ea11552f79588ff13d7c66a3f34e130c687fa0dc49fb27d8ad50d3c1ce68b43470d1a37d07ac9fa07a8afe33981ea2bf89fa8079a92940973630989fa10b98f60c5983e07a8afe3d782e60d3836527ec1fa1c689fa6a49a8e07a8afe5cd8e126a08b026a18a8e784983e4bd8ab60959cad800c3160e983e14bdcca630682b207c98f60e990066a58fa64bd5e1307a9a8e3849a822c09a862a389fa6a48afe11381f272bcaf23a199a9384c1fa1c681ea2bf8e0e3ac4ad3497a3d60f849fb07a8afe07e8e0a204c71a3ac430730aa5310bec33601542e310283ba25642a719a8fd107acb4e07a8ce60b888126a297366a38c1a78481ea07e9fc60be9a921fe9a4e60fa4ae49792668f5a4fe0c198f60c582a603883650c1c30651894662b442fb0b881ea7f188126a297366a38c1a07e9462519983e92b926693f89fa7628366044830e0c598f64df82f927ed7366a381ea78488126a282e260fa4ae49991fe497a3d63068cae07e80e20d582a663d8c323c28e126a09cae93089ca27ea56628d8f1a466cdc63e249fb9349a810b8d7366a38c1a32b9e1207a81fa0d68352762812e6a0919a1fe983e92b82e249789fa456821613b871a1bda0cd27edcae13ba3fa44684828148566152a1428208f6292389fa95947431d082d1466c2d62049a8a6039a91204da8e5cd8c1a8b388127848ca23349262378a4ed204da8e6a488128b38ca25cd8c1a07a81fa7628cd204b92624999a823aecde247fa4fe2e483663b48bc680048136a4a2ce6a38ca22d997363068cae78481ea07e946251980e20d58cd27f1925e4988de22e4a66a3b489ca358a3ce6a08a1a28ba5668508eba37c8e0219a88121e7a0ee1d68fc9204c1fa13b8eda204886a46642a70e992fe0f8818607082a58eeca8e2ba62cf5cd82e660f48638ce88621bd61ab31d8ad5784c1ea8405c9b7848a393b5cf1693047a73e98ff915dc2d696641eb2d3983e5cd87a66a48c2607a857610b98f60e983163b587fa6939c9a43c90ea93f83660b582e66a2a02b30aa5993b5c57660f81ea1e99a9210b98f65cd8316309834e0dc457707a983e5cd87a66a48c2607e9a8e1138ca692b925e498926697992da37891fe93fa02a1fe9a4e86a83662f183123b59a8a2da8f168b39a6a0ea83d2226857604b9a82778cf7228f457715d80061e04ed713b8b923b58f6e28f9a8204b9de23e086821cd61ab5cd87a66a49a8e60fa4ae49991fe11381ea30982d60b99a8a3c5a4de2ec8c2e2729a829348a3980ad73660fa4ae499a4fe47f8ca607a87a66a48c2607e901e0d88bc60b582e66a28f162ec9dea272812e28e9a8107ad83e1e99a9207a842e63da5023d7d7360c583a632e8c262d98caa0b9834e66487fa69393026a09c9a43c90e643d8de299a8b922868f5e48f5c9b237a62e9699a954c0cc3a336434f0e990b28f5a49107ad83e5cd87a66a481fa51894666a3844e32ba4ae86a9a8a07a87fa6938f160d383062b4d30266a434f5cd83560d6925e3099c9a350a02a6a08f5e934a56507ac1fa1c6a1aa6a28b6a5cd983e6a3a4ae497a5e611380e21e99a9230994625198ad22f1834e0c69a4e8b39a6a0ea92fe06182aa80481ee07a62cf33283ba3eca39232781c207c8a8a2b59a852b4e1aa) (ReplayFast.packedGroup 6 0x9858caa9b38eba10a88d23f58ed22e48de24988cd24018afe521948258c92ca2c28fce6a99ab6517a6c13aee6ce112871e2348fd63b49e2240199092b1c2e632a81ea2b19a5e0c68eba3b39ac93aec31a3ae87f260f87d53aed47a51f82e632a9e0e3b4a5192b1c1ea2b18eba10a93260b98caa51a946e40587f21fea5421f58ed223487162e4a50626a922e3788936437926269ea6f2334546f0b98caa664906640190b622688be4b683d20ea9a7951ad00658c53270c690174019a613aec1ea2b1844a085871e9888eba4059e2264287fa63b50174c981e93aed99240190b2698990a8f5a6112b1c2e632a8ac610a90169888eba3c09469405c2e632a90163ae946a3b48b929418de203992621f58cd21c58e0a94d546b1018e063798df651b946a94550173c096161018e0a1f587f24054ac711282169888f021018e0a3798df61f58ac61fc98492b1d99242c8ac6612d452515a515405d99242ca57258592ee5844ac795ca3d698492ee63a40bf4c782e69858caa07a901602fa57a6b39ad22b1842a58d93262e48de24988cd24b28afe2c29aaa6ae8a8e8e0a3762ad81f666a4ac7112990e1c783a60c58ac678840bf0b98caa02f9a5e6b2831a3b3c7fa61240bf0b98caa02fa3be3b38bc60c69a663e989423fe9a269708e623a18ed26958b922c281ce72b92213b3ccaa0b9a3be9728b92941922e37880e62eb90de49887d699d8cd21c5894208d8ece26a65cb3b4a5c26999ad21fe88d241963bf10aa6229b7984b78393273b4a541419c2e632aa5d278340bf0b98caa11282161c7a62202f990e64298ee3e987fa9729e0d02fc3a678880be6988ac73da9992234932642c40bf32a984a3349e223b4a5c20e98cae0b98caa2d9a6766b490b242da6fe3c9a3d695992da41983e297e80be2b183ce41e814e079584b0e9925e9b593278f5a68d405c1ea4c7a6160b98caa3d6a6c6612a57a3cfa3be6aa8eba58d842a1c7a6fa0c59e224058ed24c9840641a8e0a9bfa6f59b1d47e51ea6c66b3584b07a931e98582e632aa70210a984a58d8eba71c9aa99c0c1ea4c7a6163d682e611282161c7a6229be9e224058ed24c9840641a8e0a38187d69bf836666480f21fc9a519bfc3a632a90b242da3d64b68de20f883ce99a814e01d81959bed90e4fb93f29b166f79bd87d53aec0ea4b28b0e3ae66f703c83659bcc2360ea83cd9bbc44a1c789a9788c3a60b98caa2e49306488889a8f59e2226a66eb49090c9449d0b63e98ed24b691259b9d1f200666e302681bd98cc3160e982e632a999278390b23b4a3d643ca54a237a63269d66d7499a4fe49892da0b98caa22688be0f483aa9b566df58587fa58c66d769ea59269266776b4a5926995c7f24c89a9612c942922583b38e85b94c7c1ea9b5844210c95b25fb96ca6128c0e953984297a985299d983695e98563c8931e9b298394c7cc0e2d9831632e8f9e952891e43a9c7e48d931e27c89f63f89846398a6db2cba3b999de54e61080ea0c58e1242ca3d699d98319b5c1ea613a6ce955a6a99b4e4823fe8f42517a4219b3c8d22ea66cb3ec88be3f366c73bba48a2678fd59afe6be5d366bb9ae9ac59b0cc9219a89fe3a08ae93aed2623ae92659afd0065d266bb4019ac19add00669f661b202a6199acda424019a459abc16a16e66ab614900661566a795c90b19a8cb1e2bc59a703299a59a7e4223fc669b1c589a99a5ca163dd669349680199a3c3e623789a999cc92e99c668b3288cd19a1ce862ba668332892c999fe3d649792c999dc92299cc1c60fb63ab2f88bde24ca3a999bc3ae997c9160fa64630eea46198cc73e91887861e082ca98c664b8f5a54998ee346220525349491ee273488b3ef8889290c1ca2908ad998bc1ca0f8654b0eba549988c31a0c5961610a98ed985e6165d08c1a6af66173038c065d15a6f0399a6d204d1f244341eb07aa5f220465db3fc8ff639888de9768add984c3a698566070e983e5978ca0e2ff65db48690f60fa65c78f583e9970cfa63f14813204a20a07a65ab2a48e45969ca962ae5a970cb813d6a4c16206f5a8f3ef90016a2c9fe2ba5a870e983d10e3cbde2fe838d6a0cb4e3ac54632fe8391204c8125189a8d60fce0a66854636a09a8a3288c0660fa5a651892623348afe2c09a862a3a3762ad9a6b027946735e89ed518ced23288c0651894664b68de22e289ca3c08ef63c49a924019a963e9a4223f38ff222688c69589a6a2a483aa9328ab9969c1ea51894663f18fa66a590066a48c4e43065a307283e9966cc4e3828f8d92cc0d213a63772c7a37590bd28637463a79058cd17f5c1260e25de33e98f363fc561f04983992fdcbda2fd8395204da8e6a2983e043961e20481ea04c8389587d83e0438e0e07a81326a39a8a7789fd6204c2d638381ea04c8c4a3288c062cf8a8229e89fe2729a8699a8de24988cd22c288125875fd707a81328e75de33128bf60ca8a822d684515cdc32a0e64f933e48b914c6e66a3e4cde24988cd1)) (q (ReplayFast.packedGroup 6 0x21d8c9da3ee77e19468f73ec8c9d968c91e96868f32c7a8e9a3bcafea3ac9be2718aada39c9be270812a3128a75a38cb36a36552754990124039585549d51e4019525a37c9be2718ab9a36c9c6270a685a35c8da3f568d3328a19e9ee4ebb0b98eb9a33cc4e98f68cb158a8952b1cac60f968c75cc90cda29c8d226b4b9f3e98cc60f0c9c62db805201283c10dac8060da484b2e789ed211c84a31e88454c1cc0e4c14e333678e3234f680f05c98399a2cc069a2a4160fa5d13089a80d731c92a2479a4972ee8a672e85f21839d1172edcba1809cc5a30d526545900654768bf7049c0a4019c0da2edbb26ea90066eb68b7007802208468b336a854635d84ae00784e1a28c5b28f28022a285cff73f9ce61789d2173fc5da1839cfd391ce4634f67a302ea7a14a6c45e4a668af1cf8965669c28266968ab03281359c3e70e37468a77489d0e17e9cc1a28cd1612b689f05a85b1a26d7e640397dda25cd76a24c09a12b67eb9fa8451a23c56e1f5688b09c8209a21cdaa13768833af87391a0c682123687f4039a1943cc3ae43c687b35d8566a1dc08e12b684f156a84da1cd10a41780f5a1bc0fe4179109a1ac8c6258686729a813da18cef634f685f57495d6a16d006573685762798a240198a59f8e7e265a68532479b59a13cdaaa12c0ca1396847388859da10db166c790066c6683f36d84dd0cec2f60ce683b03484d9a0dc92e6ec5b0f6c381ca58e67f336aa7f1a0cc0ca138682f03284d9a0ad0aa1bc6827032a82336a84e1a07c8da9ed681b08786f5a05d0066096813086a80f02c80f5a02d9ca6749006673680791fa7d5a00cd669ffcebe3b667fb24188fa23b992d9fdd07606567f3138803e34f67ef13587dd9fac2660e567e724a891265167cf02da7cd9f8c90e6ec67df36d84e19f4c0b613167133308cca9f444873548d8a9c484859f6cd8a37567d702e86ae9f367d309582099f3cd9613067cb40196499f1ce3a36d8e899f0c1728db67bf497a7bb301a6899edcc823f367b349691211ebcdb68f947ab1eb8bca1ea67af019a3399eac0da0348aed9e9c0728ce67a319e86ee91e84c19e7ccee33f8e51904cc4210ea4119e6cc323bfa4c19e5ce822818ae9279c9e62ab67932988d7202489ed9e3c0d2400678b2ee8bc6334a4160f967873c98dca3dd67837ada18e184a2b19dfe3ca170816a198530f072930d9dec02a01181bd9ddcd7a3f5673f9dda73e7a985e279f673f17ba73d9dddee687085de89967739dc85e6182a1859dcdeae1769e899dbced2996676b00780360c267679d9a76a89b85e67bb676b17a86167aa67678c2a25617b9ed50f0c3c232767630e081359d7c03a00fa5619d6c6fa26a67573518e493e4cc063e46753073930d9d3cf727b2674b4269275103c4221034ac73018ac59d1c8d226a67432c68cd994cc43e94c673f184a171879c58687964db05aa4d99ced88a06296759cde3a60f867339a987b99cbde9e3fe619f8e283d585ac116015607b1789fcd7b1c90a12da0797a7ce3a8f25e777a79e7617885de7b15e7786785ee79d5e9f891a16a1849e9d92ccdb692c43db69d818a59c43cb0f28c660f6672b2b6a7273178cd19c8c5868275caf3839cad9c7ceb22b98ea1400c4ea3d28db640047b72cf8eb1119c45e11987b59bdd0ee92690ea32e81ca27d923631acc6a2b5436b3098369489e6f6489a3a39bd8416104833e8e8671b9588ffd9c5c162081501f2c3901d3abcb263a18ead9c4cdd69c3d25a443670b3248aad9c1c3ba10467032ab8c923f166ff17ea1759bed45a21366f70ec833610366f320489cd9b7cdd603fa6d741792959b1d0066e363bf0c6a3bd0bec33e0be66c303a83619a5cc0a30797bd93ae5322f78be293a668f2508ff52f3ccb227d8bcd995ccaa0c6a65599dcc2603a8e1198cdafe4019b05928c5ca17e85f28994da717685e28ac4bb72ed9b666e6891a6bb4bb72ed9b0224399252edc92224289266544a1f3058da50dbcb662ed922248b8de29598bae4b9836e2878f754bed0065e152e30c5a4a243c501f03a901d2edcb662ed8b964b8836e42c8bae95992fa9a552e32868a2e95992e23dd4da73028c265f44da33698da22ff66233288b91985d7d63069c51972c66a22dcd6e3f54867121886622d65370c68369915cf223c99b958efc31664f5e232cb8ce5783c67291950ab42a915572bc9fe2c98a8102fc1ea02f9cae66a81e972bdcae6af5c7f22f9c7d72be6ce6b0a5564019ac502fc1ea02f99ab234984b517a54e2d1a4563f3546f272a3753f2c31695290ea3daa4fe6644ebb3f2889a44b40bf07a80be3ae97454c7cde61014ebb2348eb9405d0da46a4ebb955974e3f590063c097492b1e4169a240bf985931e07a80be2b18eba9508ed2405889a22f93060ea9a75405c2e632aa6169508ed22e4922e2eb8eba3b39aca405842a24e962e9a687d64c9c80a0398361405ceba3b39aca985844a641871e98c8f6a7884ecf3c0947a51fa5193aec2e6) (ReplayFast.packedGroup 4 0x8b7c49615b6247891a26e8b788328c26247a4fa26620aa245a4fc83e20ba2d506bc9c22db8bfd068c1a206b80551d2c74aa4ec3260b469372f48bee0e454632f79461a4cc32e037692f11d846e1f762bb8a9a2ba2e1a0059f9c8ea9f9410b030808604f41070418002042561f0cc961d9fcc78e1df8ec61d44ceb23b88e261f4b332cc8cea2f68be22bb8c9610267e723888ee650452311ba7f1121c52212167871fda785986cc26986676323ea7e59d6c08a9d86617233a7593e4cca23e44da71728da56a1ca1e9854e133098e1135ecca66a1484b35e8849669c552669440f0ca840d9a5cc269a5692b05c85b198dcc3e98d658f0d0a58d918c94691852eb33192e9122c45a122483b11c8839a49c0764ad531b3018ca24c6650b0caa5092e9cc2a2e96533310a53193ac43293a69233ec88c6957650b108a509938cf4a3d0a4e29088ff9962cf4e96268f70ee8ccaa3d691f0ee8409047c41e0ca839a4df811d524c8e62389491930cc2a930691b00b8d1aa45c55e12b69133268fcda39cb5aa394707235870626d690f00b804a06fa90b2d3a8e9992e64a48869070c894c5a40c47a9cf860e9dc68ff))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14315832778760),(6,7316170302288301060),(47,7470928281763884),(65,9293627408785417),(66,7048438654769801),(67,13217269045277),(71,3897947000169374865),(80,13766483845257),(81,19662509981209),(87,204661),(104,3500891359399975558),(107,16934844335766),(122,25814925356),(126,8174891678372487),(130,27690344591),(131,5174290599591316502),(169,8600822921918626),(180,12252775786643),(184,2346201994618463923342),(190,6836922120737924),(192,28636430489),(193,59091616),(206,24602292883),(209,6838365632402564),(211,34291182655),(216,19248976242696),(218,9859947972275220),(219,150076599910057312855724928020),(221,128249),(226,21515020424),(227,16995225774216),(231,203625),(240,17209716733086),(242,19524392069132),(246,2069392075998737480205),(248,19657937923086),(249,19662099985430),(250,19662099985422),(251,19662099983374),(252,10066995192540174),(257,65399016),(258,11016497343630),(259,13288402138265),(260,13078217176206),(261,13078217174158),(262,13078081645710),(281,10915271776421398),(288,20072003291652),(289,3912690523461669),(290,20075359784997),(291,20079519484420),(292,20079520532996),(299,15691170269828),(302,10347922430381574),(303,10351222040580135),(304,10351220965264902),(305,10351222039006726),(306,10351222040579590),(310,24471752326),(311,30917873831),(312,30914203270),(313,15829951401606),(314,30917873286),(328,8530729735639207),(349,115360),(356,191301),(357,6239472839890052),(358,10492234943715371),(359,10492233332577802),(360,10492234943190538),(361,10492234943714826),(364,25009673866),(365,16105367230119),(366,31452124810),(367,16105367230090),(368,31455794826),(394,12885122301066798),(396,4439367835572841607),(398,16105773553293),(410,17279518606498),(416,21110311635460),(441,219929),(449,25949454481),(459,21035958691346),(460,21043475934259),(461,21043474884114),(462,21043475932690),(464,13081841052814),(465,33618519735),(466,12871251863699),(468,16655125669522),(489,66968766),(490,10911423485731878),(491,32122162831),(493,60920496),(496,6768549872611991),(497,10524531889821736),(500,25549431974),(501,23129511976),(516,166693),(525,25579378755641),(526,25010984589),(529,11052161512006698),(530,16863167064708),(535,31320526479),(536,923491852253352173572),(537,1803695848566049308),(538,208757),(539,17135753573000),(543,31585291913),(544,13081982624938),(545,8703759729913502),(546,8985096865277082),(555,191253),(557,61196988),(604,24754742676520),(606,34291150495),(627,22278551144964),(628,11406619797654020),(629,22278554290692),(630,28641155216),(633,30791803082),(635,15696547383940),(638,11757088458445326),(643,15833181032070),(647,15421656855129),(655,491939214894153164399112),(656,3085762254072306215953),(657,66942647),(662,12186336434820),(670,15970888681608),(673,16448427742887),(679,16383070510219),(681,8283611403474586),(684,416168888682548992158728),(689,1750392832935080982),(692,24262142864398),(693,11757088458443790),(694,11759150178276366),(695,11759150178274318),(696,11759150042745870),(698,16383207118022),(699,14321487285390),(700,16383207117966),(701,16383207115918),(702,16383071587470),(714,8177645567419016),(716,7930730168263310),(720,17551300064401),(736,65904780),(738,11970670340647492),(739,850138489812765391385),(740,11970670340647444),(741,11970669802981396),(743,34276734110),(744,64072393),(745,30254925972),(746,127676),(747,221977),(748,32805062804),(749,4584395751978233919),(755,558200063828146558086152),(765,26749511816),(779,38401764895),(789,19662508932634),(794,11757294752402446),(799,7786519121491432474),(820,24202299093072),(822,59093200),(823,59085472),(824,34284613792),(825,59089056),(826,8949346196026908),(829,2999707120820720249348),(833,8142874722520726),(835,7011619336587609122),(840,10351841726713381),(843,32123213453),(845,9859947972275208),(848,55939732),(862,9999035523676692),(872,8213862748890262),(873,12942895765029),(887,24755145314344),(888,213845),(900,19257708261896),(908,4530145099213014178),(909,16455554409626),(913,1182827972285276199933090),(922,20149464254508),(939,17554659447472),(942,2310241765261724891673),(947,17141259616300),(949,56732356),(955,17556951106722),(983,15836132243618),(992,11979542804607061),(993,10102389892739120),(996,7984500744212),(1010,1173552113320820750873),(1016,13449173917031486),(1017,2355858382102114153622),(1020,34291182830),(1021,34291182782),(1022,34291178686),(1023,34290130110),(1024,8989220301000326),(1029,161565),(1030,7009925527627107332),(1031,1750638641696484369),(1032,12674428242522664),(1033,33484826837),(1034,7154040715702963204),(1035,65400021),(1036,199475),(1037,7298155903778819076),(1038,207637),(1039,7732335187937758230),(1040,4829585862192536068),(1041,43517250069),(1042,1080938928399520115204),(1043,187205),(1047,207625),(1049,6620510632030742),(1050,201485),(1053,207629),(1054,199439),(1056,207631),(1059,146193),(1061,217873),(1062,221969),(1064,50091840612),(1065,204565),(1066,156459),(1070,14864921996309),(1072,17143955555490),(1073,66974421),(1075,9998211568384537),(1078,219933),(1079,221981),(1080,1533796807164049945),(1084,19662107328025),(1085,221983),(1087,201509),(1088,33484286612),(1092,147229),(1094,203559),(1097,5071026048581514260),(1098,217897),(1099,1659510221278818836),(1100,1659615777616837140),(1105,217901),(1106,211759),(1107,217903),(1112,12673603213488680),(1113,25028816324652),(1114,203571),(1115,204595),(1118,15487029034649),(1120,215863),(1125,204601),(1126,17144231342185),(1127,211771),(1128,213819),(1131,17131724417160),(1132,187185),(1133,6696042070572087),(1134,204605),(1135,208751),(1141,849633063622406318088),(1142,17548607307417),(1144,201541),(1145,22348487510060),(1147,207685),(1148,208709),(1151,215881),(1152,33476936866),(1154,1533514919464677896),(1157,8989222585332881),(1159,208721),(1161,3501489495608205956),(1162,215893),(1164,14868009003144),(1165,7588219999861902358),(1166,7516303143849202714),(1167,7786378383466204182),(1168,7444245549811274778),(1169,7732475925962986522),(1170,7570346339377648666),(1171,7083676930625537058),(1172,539329297475088417309700),(1173,199535),(1174,208745),(1179,64037516),(1180,20080728492565),(1182,215929),(1183,201581),(1184,201589),(1187,34274635417),(1190,20217631100425),(1192,21035958691349),(1194,10774259679127079),(1196,208749),(1197,22279762250244),(1198,10492233063878159),(1199,25028816327212),(1200,12806295212199),(1202,24202299085329),(1203,203637),(1204,164639),(1206,213789),(1207,16383070511758),(1208,1587452352362197524),(1210,34279888073),(1211,5588935808879710742),(1213,4602484099642393762),(1214,4582071238754855960),(1215,1750498381620848652),(1216,59089097),(1217,4087236378506265),(1218,211839),(1219,2182526808017354257),(1222,6677218756628),(1223,65399015),(1225,9859944751048721),(1246,16930138055839),(1247,11016496292491),(1290,3085761198471216114702),(1291,59063953),(1302,161567),(1303,117436),(1304,33193800340),(1305,16864778488452),(1306,4473632455026563088),(1307,106053),(1316,13424742661691),(1353,17488084303969),(1398,25684965035),(1405,130748),(1415,7612422760247953),(1472,3897947000169640593),(1474,6415121025106489),(1484,10032021148561456),(1485,14864923570824),(1539,65383060),(1550,32123213450),(1551,127657),(1554,59091132),(1589,2142998696647255413286),(1597,2125490676725617083546),(1636,9857472864203286),(1637,53027468),(1638,8742729321386152),(1639,66940575),(1640,127720),(1641,12185801661065),(1642,59091137),(1643,33484295896),(1644,8953903050687020),(1645,33484826825),(1675,5064866169173584910),(1683,7085619650043533),(1690,16864778488461),(1691,1750639122602799633),(1696,60907665),(1697,8741145934869076),(1698,16383207118025),(1699,17556546616507),(1700,11839114910340),(1701,3608801210791957124),(1702,8777708744311970),(1731,3717731396601003535),(1819,33481125529),(1820,127689),(1823,25953136304),(1824,5480287018699479080),(1825,49374885),(1826,8777776389260450),(1830,6146011623851591688),(1835,14871242822280),(1838,15349722466349),(1841,3357093515296004127),(1855,15349720832549),(1860,4757527992739828228),(1873,17135753573012),(1876,4439684908055106198),(1895,14311925762056),(1900,2092772301059929108),(1909,174873),(1912,66974446),(1916,20493313791503),(1923,525189940199631637993000),(1924,187241),(1925,19662509981206),(1926,54596229),(1927,8177645703238280),(1928,59088544),(1949,6274522591290413),(1959,32126884011),(1969,3428587325617888809),(1984,34290105531),(2037,11635106588817),(2048,19657938711054),(2055,65389264),(2058,59091604),(2078,5639676067858964),(2138,1792384318899919327876),(2151,12426413599896588),(2154,11757088457373198),(2169,1755508979623324834342),(2173,25543124622),(2178,109209),(2193,6697973893879867),(2222,2254040225876890908720),(2227,2003440560364345384),(2231,12117891959944),(2254,10280714513697284),(2255,25146769567),(2256,17209720642187),(2257,23801450149),(2258,17548607307414),(2259,19662508932637),(2260,7894104281219645),(2261,3428932641391402513),(2262,27295045803),(2263,25028545501227),(2264,147225),(2265,10103969626205192),(2266,2182033468607962120),(2267,32126883466),(2268,31319215759),(2269,106180),(2270,34288008379),(2271,34290103967),(2272,54366862),(2273,32809267413),(2274,181021),(2275,4439367835568378503),(2276,25146769038),(2277,11263473901919785),(2278,13834129845384),(2279,13833189533832),(2280,3501489495608204420),(2281,19735533105232),(2282,29175936695),(2283,96443),(2284,30253354126),(2285,65389216),(2286,31998451398),(2287,8738252460667415),(2288,217929),(2289,65376951),(2290,31455795371),(2291,8036633335664781),(2292,25279678485),(2293,211743),(2294,147217),(2295,10351220562611727),(2296,187179),(2297,30914203279),(2298,181057),(2299,31452124815),(2300,59081361),(2301,4602343361617167522),(2302,203557),(2303,187173),(2304,33481142391),(2305,13287462878874),(2306,26486067365),(2307,203589),(2308,59060881),(2309,181023),(2310,54597771),(2311,17132664728724),(2312,8988677133927586),(2313,24202299088921),(2314,54626317),(2315,13659796827326504),(2316,5522757997423781415),(2317,5840788570236004868),(2318,201523),(2319,27435208074340),(2320,13096641922902073),(2321,8988400374095521),(2322,115416),(2323,199467),(2324,28506688165),(2325,8952248132759136),(2326,160563),(2327,66972910),(2328,49114783),(2329,1007260601101019797544),(2330,32805857945),(2331,586227236880787359408919684),(2332,6489412817049899047),(2333,17209720669850),(2334,156455),(2335,151333),(2336,66972862),(2337,199463),(2338,66974398),(2339,10351428197436934),(2340,54629445),(2341,66972879),(2342,217935),(2343,196431),(2344,12942091508261),(2345,146201),(2346,9893138809500692),(2347,24202295917081),(2348,32125832847),(2349,9998692604721684),(2350,6768549873402511),(2351,220001),(2352,32808217284),(2353,27971652750),(2354,10002063483222554),(2355,66971836),(2356,3085761198471216116241),(2357,19662509993503),(2358,16448964613773),(2359,32805857940),(2360,8989019246001314),(2361,65399961),(2362,34284602015),(2363,1608189331331239318398984),(2364,64062139),(2365,59091664),(2366,8777913827689634),(2367,215833),(2368,7047339143139972),(2369,1071571583007286896648),(2370,25953123993),(2371,125163),(2372,65898636),(2373,16798482269346),(2374,33484276898),(2375,5119331988141257753),(2376,33484288183),(2377,9857681042977288),(2378,9579849404391950),(2379,11548799724179985),(2380,59081369),(2381,9857679029449236),(2382,65398953),(2383,50684064),(2384,125121),(2385,128229),(2386,19670831480345),(2387,115401),(2388,128193),(2389,130753),(2390,164633),(2391,65645244),(2392,8989020060222626),(2393,7444104811786046486),(2394,59063961),(2395,5047132831443332113),(2396,211767),(2397,13834129845396),(2398,66945719),(2399,25953386641),(2400,59064465),(2401,13834129845393),(2402,34274635414),(2403,17548070436506),(2404,9859950664497689),(2405,16452047937679),(2406,33484788377),(2407,187),(2408,5156591825732776977),(2409,51452043),(2410,33616942762),(2411,4087235842161177),(2412,3500503713234621574),(2413,54632076),(2414,17209720675994),(2415,26759229106),(2416,130804),(2417,28389473530894),(2418,8847319953406114),(2419,66974361),(2420,96373),(2421,127675),(2422,1206513730503194565161998),(2423,11839114384521),(2424,1163827537165161588665478),(2425,211791),(2426,127713),(2427,144145),(2428,115353),(2429,95861),(2430,19661164658202),(2431,10002063475094548),(2432,59965),(2433,19662099986966),(2434,164637),(2435,4403548216347414690),(2436,19670830431773),(2437,25953917609),(2438,9859944751049745),(2439,9857679023157780),(2440,11970671011736084),(2441,128061),(2442,5174288396265999382),(2443,10068163423644689),(2444,8952248669598766),(2445,34290919649),(2446,3429363253233667749),(2447,65384631),(2448,33484826777),(2449,65382933),(2450,23450402700825),(2451,5912387943879447048),(2452,4902736167321215500),(2453,4087235848452633),(2454,4087235841634838),(2455,10066791182906382),(2456,7930871902715032),(2457,15490923707544),(2458,11969020535539732),(2459,19661701529102),(2460,10071464107322385),(2461,9859949053882897),(2462,17556412662946),(2463,19735533097489),(2464,24202297250321),(2465,17551438222534),(2466,1750392832935080974),(2467,17557085586079),(2468,6505522369361611780),(2469,14595412521561),(2470,25953925289),(2471,4602484650471949474),(2472,31998186638),(2473,159513),(2474,8953896051693596),(2475,31452124813),(2476,8953896051694636),(2477,4582213350632748076),(2478,4584397537326442540),(2479,4584394785862998040),(2480,9856648229431313),(2481,4583128831501838390),(2482,99003),(2483,127681),(2484,8989220839979170),(2485,185097),(2486,32002907846),(2487,496791068624948602080260),(2488,11841933744778),(2489,5857004023020260356),(2490,5138402540597580826),(2491,4042028931912907928),(2492,20148247366148),(2493,1356409126571194286091281),(2494,5174429134292280346),(2495,1755508912484799240746),(2496,64069828),(2497,13081841319566),(2498,65904836),(2499,10317281478887464),(2500,29968112265),(2501,14175577119366),(2502,4602061611485199522),(2503,31192866959),(2504,3428728063509945901),(2505,24202298040395),(2506,3252647643033599254030),(2507,8989220302051499),(2508,5066202005209107478),(2509,896327513964255128590),(2510,4474125035286059533),(2511,6626366312183853),(2512,59093199),(2513,50691248),(2514,181009),(2515,6624298947344396),(2516,2182526808018932241),(2517,48883881065),(2518,5922058382938758),(2519,17556679805063),(2520,6768202503454263),(2521,6697972812250157),(2522,28494080647),(2523,8626019841094166),(2524,5992632068110893),(2525,60132028),(2526,23128252557),(2527,8246087341135524),(2528,3392910658070667309),(2529,6777679131877600809),(2530,1750639124755791386),(2531,8989220301000335),(2532,31328406153),(2533,31058927306),(2534,65383108),(2535,48883879468),(2536,1839195711235432463),(2537,10280714513697293),(2538,14321487269511),(2539,10280714513697289),(2540,185127),(2541,114364),(2542,47270111824),(2543,55323175504),(2544,32126883471),(2545,17486879217319),(2546,8735636953783312),(2547,10351839440555529),(2548,10351222039006729),(2549,20218434833935),(2550,12674015933009960),(2551,32122162822),(2552,2346201817042747686455),(2553,8949358678801979),(2554,1059805804962837138319503),(2555,8671254341561479),(2556,6627468246067346),(2557,14252696503849988),(2558,6556821393015359),(2559,25579782195251),(2560,25579782170149),(2561,20149715357199),(2562,8953903049628712),(2563,32123213455),(2564,4757210232670917124),(2565,7892861297381404),(2566,5478632319866641933),(2567,114349),(2568,31316856454),(2569,31316856457),(2570,10524531889821712),(2571,24471752329),(2572,30914203273),(2573,2346201810574659575327),(2574,24471752335),(2575,32125833383),(2576,8953903055929390),(2577,10492439491008010),(2578,15829951401609),(2579,31320526473),(2580,1774244521490580794399),(2581,8953903055929372),(2582,7891212029933584),(2583,8953903043328016),(2584,8636282449265826),(2585,4204719950711295108),(2586,17480567061150),(2587,5280754788997532676),(2588,5279627789579062276),(2589,15691170269833),(2590,31317904009),(2591,4475463691648664104),(2592,21043878585874),(2593,31320527015),(2594,14180011031695),(2595,3176597279148628008),(2596,15691170269837),(2597,16034767653517),(2598,4584398359281828376),(2599,25009673869),(2600,12804953034917),(2601,50691232),(2602,5922471102452356),(2603,8950050334795422),(2604,16035439791781),(2605,27690344069),(2606,4584398364667838522),(2607,4584398367353776192),(2608,8953903056781376),(2609,402001789234147294722585),(2610,16035439790733),(2611,65367705),(2612,1750392832666121228),(2613,125101),(2614,34280152771),(2615,99980),(2616,34279884433),(2617,27028959889),(2618,106691),(2619,99921),(2620,106179),(2621,28238771871),(2622,8246087341136548),(2623,4511425016226477739),(2624,12942115363365),(2625,7894724098670103),(2626,99985),(2627,51206285),(2628,96411),(2629,8034223312409220),(2630,13424099674761),(2631,12872058743950),(2632,109243),(2633,22279762250253),(2634,25009673871),(2635,33065617046),(2636,6977933679333511),(2637,28361962132),(2638,12252776573075)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s37089,get4 s37089 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s37089 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaccc4c2003859dacbcc9a1066b2b241912d94dc7ea94d530335c8e152d5cb564c0656f308a56dac9c0c29c56b230ec84096a5c3926a58389ac7c64aa256b1b178a35d22bc2be2e18ebe0bc88ae3b942ef0af82edac5c0360108205ac4c46a11b856dac3c17217067370e98c16329a735ac2e74a0926b0715f857203284e9a71e9c61b286d668f6b0325383ba7c0a37a2fea80e1066aff92190329f48d021cd6afb02c805e08680fdabdcd463638a323755e7f353aace4a65e73030813a0088205400de7e79c433f400a78e0cf841991acc3691a664b3c5a5413f2cc0e32a8fca992aa6dabcc1ea10f80beabbcc2a91245bf38f85bdabac93a26b69f33ce8f3234f9c8aa7c4af33a19de1282caea2bc8a0a07f6ae700c84e1063c06e0f1818d9e0c14e0655e8b02e867a1305e7f79f9e8a17c85f67b95e8b79f9ebe182a78179fc60e18485fa7ad5e737a29e7e79c86169e05e7f1809e7d7a2e1967a285fe8706ae38189fa22e1a04d978cd069786adf3cb87b9ab6ce3e8f26ad70ca84228e667272368ba92f0cb0e9c94acf2f08ace48e4c7b2918f4e1708e3e3fc4b3307c8b310fbc3ee0fa8bc62f28c7631e8ae29278fe1319d25e3196ad33ef8ff1ab3d116ab2d1e22736ac70178d46751ca2e273570321ca36d21bcc4e0cc886e7518f3e71ba5221da856aa0987dd047d7020ec811d390ce4216e6ac30b992e1aa3c0ca15484e1a9ec2e644b67fb0cc8f3ea4b63873bba5c1319c3ee0fa8bbe3194a43979a3d62904bbb43baa7a9268bba2b74f073c18c328e167e79fea7e52ccc42e2cc6787307a785988cc069886993301aa8d931cb5a931410b09581099e2ce42a64436f308836d9bdcb069bd6507303a505968c91e0eb81ca2c2a5a29e2914daabcc122c381caaab6abf3bf8ba1aaecc323bfa521aadc1ca0719b39aacc8f623f9aed9efcb0aaaaa7bd8eece868ee6aaf27d914daaacb0a86a6aa72cf8ab5aa8ce06101542b2c281ca30492ca27d925e453a5e650a5e7f1819e7d343cd0e3b652ef1fc92edaa7c0e61fc8371aa6c03e01289c207f8aeda7ccdf610161ab979a3d607283ee0fa8bc686a63bb3308a8e2c7a9f28ee6a9737e8dea34f64772dba4756f9cb0a6f96a932cf8aada52c476a52436b0c583695dcc8065dc6a8f3288b89aa2ca8e2c78ab5aa1c6de1b887d529cce0e29c66a32a3a6a196eccc296e6a832a88c9da9fd1e24a24a430728a422f18add997c3ae9974b172a38b166a2672703a824d453d0ee8f5a49a497a7262b546b70fa86b645390ed319cc663344fff3d3893e3ff6a7b43ba3d6926925e9ca66872a38b1e9a1665f071a65da9dc28e0a28eb1281ca062ff6a7322981e999ecfa6970a67a3fc6a6f0b98b91a9ac1860f269b706d88daa6d6a679388ff5a98d1a221459fb67e90066806a5f178a099a96c066357848da95c7ee201977d212c0a62126a53184a0d5a82c8f6a826a4f36089eda92ce7a3a08d3da91d1be4486a4303c8d350efc2f60ef6a3f43f848d9fec9069fe6a3b2d38ea9a8dcce22f7a4819f3c5069f35e178f59e15a8cc1c28e06a2f398a3ba6fe49230c8892297e84b698a6a2b0258309a6dc4961bf8661931cbf22f78e0ea6d4b232c8a4c5a89c9166c763670c5a3660f86a230308055a87e60a0f5474b019848d0efc3be1d26a1b04882fe0e24d0f34392c58f6e3da0fa6a172d38abda84c9621f66a0f2c38251a82c8fe6b56a070eba5a1a80d6ca12596c5a7fc18a0f569fb03481fda7dcbf23fc69f32f98c9da14c8064b865c797191c1604d8121b895b524ac92aa1469efa4e805572bc13272b69eb3d49d51a79e20a7155a8f20087ee676494b3d3894a6a369e33e989563fd69df3729beda18cf12a1869db2cba4f5a75c4961c08661a74cb2e6ae63db8f68249911ce862cb9e229118cd9a73cf4e3fc411312586fe04469cb24188f66e569c767286c21f569c324188fe6d468af224a8ae22369bf3c3a4dda6ec8fe23d9ae9a6dc12e2a069b3a6c9baa2419bdda6cc8ea2479c19a59ce86a59630336d857988ccd061394f57875a30213da23106bcd2634e8f5606b69af25a89ada6ac162a6769a7157a971a68c326015699f03081fd97be5ee093699b05881fda65c4da13780d6341699305f85c1044c112133856da63e98e247890e6e5698f6f7892a6d8698b2f78be21f7698713a8571a60c70a26d697f2f78be21f652eb2f88bde1f7a92e4ba697b0728ad5a5dc0c204d697335f8642a24696f0c5a62d2f5cbd6327696ba5a891e24b9afda5adbde2459b51a59cb362bc4eaf3a18ead986d0ea93fa6194bdc6523eba77d4bac4ce0154eaf4ba8eae3248a9a37e92f507ec1fa15f696324590f1a57c70a26a695b24f89a907ec1fa04e69573b4a8d5a54c1c61b18249a53c0ca04f663b24c873e26a87d298e877da52c46a1df694707183e9a50c58621467fb23d88ea6da67e79fea7e66546363007802207f4d3723a831643ca36234d693f8658da68905f437e69f421769f61) (ReplayFast.packedGroup 6 0xb9a669abccefe3f166373c0a635a83c91a4d564c332aaa6d80ac2d680a49d73c5a4c1204c81227543cf32a82e60f349fb2c189f9a82ce663f866eb32d8caa2d983aa4338f9e9ba6983313811da5ed0da0f566531b6a651a57c1220e56947071a8893c2cf0a91a688b24b83e9a14c606781434f3e9834d9e9c18a094662f0498395941c8fea51640326592d205163c303aaa0d8d9cbc21af89b5881c91a3998f9e3f861a73118a81807e1a688184f28a447d311d846e1f45d473539d457cfc3ba3ef894e2235b37005800e1e687366c9cd021315a8b3658e2a1a5ab3168fe486913a3de33f92b968de26288786927e55a33130a7b23745a2b0e981ca8d95a27253a48964bd7ee64b9832641592f0c188d225b991302f98eb3c58fd560cd83207a88d263a990a40195f664358eb9b381e960cc96e404990a5cad83e043561323d88ea6d9519b11d84722254ec33b0919a64b88e6644519b23888f264550bf0cba38d3b0c8eaa824a4f80ea08e1779e41283ca4e0338a0d1d2cd661d2436768f836697c97290d9da3e60c83663b09a4230f8b3b2d28cd90d9cec26908c3e0d9831a98f9a250d9cec2690a01e5848ec26908b3a9539a3203a8c222bf81ea30f8b1a68d836668e90be4818bae95b87eaaae9a2542fda3a27d8a3a272a7990d9c9f632c8c222d982e632aa5060d98ed242c90be959a3c23c6919a9934b3b0d2857625b80be93d8b3a3b09a420d2857625b80be93d8afe60c843263a83a61108c3e2c6961203a8c220c59a3698b8a3e9bd8dc69004b3b2ce9a313b0c5763b0896eabc4ec307a900a6918ec268a92f323195f53b0d83207aa54e68c900a691a44668d89f632c8c260ea8ec26898f260c6923eabb9a3948fcb664338f57437923d3b0c1ea4029a463e98c260d28f4e25ea48263aa6662378c2aa1482e668e4da7291aada7a78ff12bdc28a097840924fc93e9288da688d493f863a1c2175a17107ec1fa6d38f023b04303868a24a178a2f107ed2f207e871e59141fb3dc87161c289a2672880a1fd97666ba83026d081fa24f9b5224c9afe3e788de3c89a3e0858f563f88e62268899a3b0893a6488f122f38332528949e1df838a51883921ef8bda3129b269dc85b2a678af63708f5d2bdce9a2bd9b360728b067d09f921839f3d3d5c9a22668ec224f9b5224e992224c9afe0c09b423c48bce0eb8f9e0cc99ca08593124c591a247f81fa0e283923d58e9a2f68c4a3a49b269dca52ea678af66cd4f57237877e1c987be213885617a8f552f3c77a2f352f31c2899a68f89a21c498653b0c99a3f54bcf26d838a1c5870aa1d4b9739e9a8907ec2d623494a2527a3ae57d8fce5178fd69b39afe6d48f963248ec23eb866a3b4876a1de9b4e3c88c0a07e99ca2f38b3eaa4aa963a789ca3988db62e592224c28fe223789121f49ae92f3cc0a3b48b660b59b262128dca8dd8aae6cd8afe2d389f659180ee94b8bce47d91fa8f0830e9798de24bc8b929e18c5e6baa97a3d487da24e992107ec71637b89b615f87b66a0838202281f9785cbbe78590c9476c41e476645b0ffa8898e6c81a916ab497c0d1964a4458f0188d4a28b8b86274aa7e37644cb003858e13259ab019a7d291fa3395adcd5e184a7a55acc67e39c56af0ca8426a47568727d8c262f3923e3dc8bae95b566f233a981590c4b688453534d4968659099aa5ab545b245a9625169355590d6425ad93529559685590d3525a190069b396b1579c8d6a5753570ea88a6a50535331b96ae4d5935240390125ada3865ac4c6f31b95e6590857558acbde398a45d31be5ea5ac900a5ad8c6e59b95cb2539f02567cbde9124c6f97a96b240296b695a959e57288a20ea8c6e58a96a323695f5036c0da138411b0cb811a8e6569707686b5596cfb22328fcd590c96e0f7a5f21114c6f9539696308880640296b6667a446590965a5a888e61b085860c68f2632c89f626591c2467a56631b8851addc1aa06e8055494c9ba4944a5b1ba915a446a7d51c4e0f61c4a0be180a1091c4c712810860e8424713ade871279286168424713026ab7612b85461c4a0726a48a5a7c586928256b7bade9fb60f19e4a026ab7612b8712296a09617aa109adec0a21dea10eadd84ae1d885461578562837a07275fa1063af929a35291164a08f663b66b77345a10a17a8616825a6ae7926a73228aa71adccdaa8f94e472db8b723218c8a3914593358859135ccd7227b6b6f28989cda01c07aa0145932e1a4361648ee9adadf06812869a80d6b6745d886a3b66b63ad7a11220a883e82652731839271a01cd5ea016b5f20a883282768071839166124e3fe12453032989301259e80612342e30b88965ad6de2e22b9e45ad5c1be0598409ad4dbee2c19bfd9dcc032008813d9cfc032008813579be73e9dc861617a9e6d805eb5201e80828056b537f6807e86d6b4f0af82f1ad2cebe1cd6b47359807a1236b430569df244fc1e6420913dacfcd521236aff1e6aafdacec4f61236b374489142)) (q (ReplayFast.packedGroup 6 0x33dccf61db807e7ea486b11f8a120b1a0361718d8290284ee825886a75ca87aa45854a82aa08e8198d463638602375a09a4a187721d5a48640ca0b68248ebe90c486b82582c680d85c690284ee11f8a1221aa0b61de87721d99faa826a092018835a18082be823854681980b672c486b0b1a03602a85c690284ee11f8a1221aa066151854e835a08e82aa3e21808f6e8268dde1db92967ea905e018835aaf6486b35582c680d85c690284ee11f8a1202d886a7ea80620d68102414906249690ae82487568268602823856282a8f6e91c50af0afaafd21acd560b1a036171a40a13b847e284876e1d8a09a82486021e6a08e158a0aa3db8d8e9eca48d11fc2c680d847e75c886a42b84ee158854682aa0668258d463639caa8288d8202a89ee2dea13a82d8f6e4408762824879a3baa7d292192c5440c0aa360a13a82d8f6e27ba46a7ea91020d697c228ca0a62aaabae1d5a0920afa80184ec0aa36089ee2de884a1d99faa82480620d682bead3aafe4275cab21a82c680d90ae158a0aa151a066363847e75c80b682584ee01a8a2e72aa0b678fc77a1d99faa824835a0af9cb3040aafe4145cab28b8d463db858e3769faa4a287624a0a7fe8244cf71db87727eaa0b633da43542bc47e75c82c680d85c6902a0a2356806a42ba0aa35da89612babae02887727eaa0b633d904542bc2c680d90ae1de876e3f550af11f9d720b1a036171a40a8288a2e01a8d5a21a9faa3b8abae78faac633dc77282d8b8633d4ee3902a0a2356a97282d8b8690d91ea057abb23ba486b11f9d720b1a036171a0d6823a3e2180a09a21aab1e902a0aa828876e28b853a7eaa0960e2835a5c5486b0b1a0368238602826876e21a4a5f01a9d4521ac4ee0b1a036835a3e2026a08e180a09a1dca0b6355847e75c9faa0188a5e828aa4e2de8756824a0960af8ebe0d682f242790aeabf886a8198ee2153aba533de09633d87568244a5f01882c680da08e180a09a1dca0b6355a0961d5835a22ba09111fc2c680d85c6023a87a82a8d4611fa0d6823a3e2180a09a1dca0b629784ee152a0668258d8e3db8dd24a1a4867a29f0e2e8c2566a44a5f171877282da40a82887561dba0927eaa0961f0c07e2e1904911fc2c680d85c6a1ea0aa351808ea45855e35f8d8282da0a20deabae78f87561dbabbd0dec282a1342c717e85e2823861278f82c675c82820219caa72caa5e11e85c6af487c2002808201e847e84e9faa1dd875a06fabca82480320108ebe82ca14a3dbaa8e2848ba22978dde0c292860d2837a04ca48640ca39a90c879288ca065aa3c0329dc813a154834a819a8031e6a39982cc56a298a7711f0c5fa178a08e1849e3e0b19d720a0808617181be2a587c282a856a9dc8a6229a8aad1f0ea5e17887c27ea8776af2875a824847aaf48d5e14a8f6e1239106057a80129bca129dc47c311eabd217882c675c861278f85fa8238d5ea9785c60b58a6e43e910e921925a82ca14a14a87c2284aa8e37547c30a08086afa87c204eabf300c81bd1f0c552819828202181be05981627c380ba92387921e687a2824a09e216899a1f0840a2556bef1e48751afac282af5c086a13e77206f60b335785e217ea08e1849e3e0b19d7211eabd229b910a47b8282021856aa13813e04280ca7c3a06613d89663a4a0b1a13c5e20b19d72357847a2848a62273abd529bc282021848eace84ee14aa06682aa84e03299a60cc813e29b8391aa3cd86363aa8e8196be306f8a962ab6bdf06f8fc28d042c711eabd214982c6af5806617885fa8238d5ea96910a47bab6e8299d463a6a0a981ed04e39242c7178abe2af782c681eabe70d6a095910c2bea2042c7171aa5e17e85e21849e3eaf8abde02780668238d5e11e848e43e9106057abd20b1877682d42c740c834a1d6a0923afa4422de830a01082ba0b282c606fab4a1ce8af61e48796209a09e2668955910cebe9106bdf178861278f85fa8238d5e0278066171abde1236be3149a095af7d10a417abde03d82160279a922aa9f0e08aa0a5af7c0b27c385970588595af6c10204180b20859a927c36bd784ea04daf4e042178a095aebebae7939e3e17a9e61af3e03681685ea8116bcb82d85e28545cb372985e272c613b84e85e2828607b81e9fa9852e0aa178a149a97ebca183aa5daf2e0ae176a121af1cd8e68c6bc32de8ee1aefdfaa824a096aeecb8601d8cf6a496917023a915aedcdda9b581019ece7b23766acbab29289aeccf6e8256bafaeba0ae179a121aebc61617ba099aeaebaa8438f728536bab3da8f668416ba73dba0a9ae8eba278f85ca78d6ba317d85d280d6b9fa9f8ddd835e0d618185ee82360d782b85d283563e37909e621759e3d168c5a2357a3e2ac66b9b9568995a50c89ea50687fa1f9a21ae5c0d20816b932358fcdae3e58e3268979ae2c456114832a1d06b8732a82e623a88a244b6b830be8bfd3e1c8ea1fb8f8630b6b7f27d8b062b747473ea87459e9c6c69e96b7b22a86c22656b33) (ReplayFast.packedGroup 6 0x82f9fae836a0ba0d688ad162c37a3b8847e17b85d6171858a18a9d7674ca8ca763462b171a87a8418772853876e1d59fca1caa0f1162c2c675a82c60dea056171847e175a03a17b9e361628a6a0218282272abe1162c56aafa437b3b88d5a26e847e17b8e2217582c6171858a2848a2e288837a118876e7279ca280e9e3675a862a02581be6a4a7727c184ee72c869202e8d8e1309116493abde8188ebe1d6a03d0dec58a28b8a123b8847e17b85d60b1837a7e89d567ed9e2e7eb855e023a9a60a0814204f9a961d59fd251880ca0cb8c4e7ec8f6e7e987de144879a677437b1628a2228b8a123b889ca26e847e17b85d60b1807e0dea03a78d9d6aaf4862a021886a80f875e818aae22ec8f6e29e814204f9a960328c4e4a0a03129ec5ee78d9d6a02185d680e85c613b9cb24b58d8e8f79116478904521ac5c60af9d6a021846206f9a92052a7727c184ee72c80ba3639036447a3dd164d03292184ee72c8d8e1e684be16192a10dec58a28b8a123b8847e17b85d61718772164a0da764837a79a45931628a2e284847e17b85d6171859275fa0be792837b157808e0de45933b8875601f858a2888a2e2848d5a11f85ee164886a74c9e5a157829e050834aad6486b3db8b86026862a1ca9d7a157813e0509a96032832e9078c364a0a06d1cacb8601f8d5a412462b0a0829276245932e1807e356847e175904a82e458b3b8847e17582c6162a03a1dc876e8369fae494a0bd162cba23b8847e1628629139c28203299a6139813e0cca575162c5ee162876e1dc9e2e79a9252792458b162846a3718d5a27289ba11885c6026a97212b876e1d58d1a1ca828209782920e29caa29e85920569d7e8409fb6837806a02c88691cacdc61718722266abaa1019a925929b2a72aa3a28e0aab6649458b11a8dc627285ee17185861ca809aa5c84ae1db87563448d1a162872226688baaea84066a4967672aa3a2071994d162c58a3718d5a27289ba1188282097829229e838a72a869275184e202b859275fa1027eda0de01a886badb82be9b945931649fd2764835a14f9715164cf6e1649d567ec8ebe21a5d4781c9fa6494a08972adf2e7bd9f16494cf6e164472b1ca8abe794899a2d387211cac68e1a7869a78e9e661eb9e2518ac47e0b18dc62e885ee78d872a80c92527c1862a085828275a806a02c9d4647c906203f853e810462b1718ee23718ba20b1847e17b9e361caa0324948d5a388872225b899aaf4a04aada8f7272a81be00c84e23618db6373a05e4a1925618a5cab007805a025808613689ce7e89d6a1e491ea0d6853e465881d494c16209780d208187ae2c78e9d1cac47e17b8e2217584620b18d8e4949e3e75a851672a91028f7858a1a3872978fd2520b1847e17b9e360a0a04217b9e360218d8e171851272aa3de4b5da927c1525336382c611f85ee78d8ee235685c6016806a01f9d6a7e882826a49f06af4851278f4ba33b88d5a11f85ee0b185c613b92d6016806a01f8ba272c8d8e4949e3675a9fa20a0abd26a49f0678fe3de448925a3768f6e1dda061494cba272c8d8e13b8d5a17b85d6157877275f9252764a3de3dba7b12e8c4ee35685ee175a03a75d87721528ba2836a06a82f8f6e363a7b28f752d73b8847e17582c64b58d023639e7e80ea06a152877282f9e3e75d5e7f4b58d8e3408ee20b19cb279f854681c877221aa08979fc2c611f85d638885ee3b892d679f8d8e72c80b234084ee356abd227391f241881020d69fa21dd886a8185e7f3628d8e3569e7e72c9f1278d9f0680ca05e09780d29c58ae6814a07aadb5f1336385c61519e3a3c79f0979fcd0280e8ba2494877282f9e3f21aa0d9752c54681c8f6e1dca08972cdcb275b854675a5cb3154855e80c5cab356aacd2e8c5c680e9e427c4808e2e852d713b8d5aab28dd5494c5c675a9d7674c9d4a3c7c09a165472b1ca928a4789d451cac0b635689ba376aaf6751925247791f23c7a48640690629f4810203f831a1ca87fa09287b246090913b8cd5a11f85d617a82c6af3a0c23b884ee1578562151a0f6760a11e81d806a28b80b63639d4647791ee47ca4864a590629f48dda1fe8101440ca2e01a9e7d3b8c2c6af3abae026847e17a85d683085c6a25a9728478ee27eea0f684a85c63db9102164c07e16452831449a113b8c5ea175a0c2a5ca12a171809a12b8d12a25a11e1d8a0f68388ee2440ca1228b837a7604ee33af8f6e17a886a7608ee23778512a0ca0753b8cebe3db8d5a33dd28a4a08ed921acf6e356806a273a43e47a447f825886a8288d5a11f8a120b1a03633d82c680d847e284886a8288d5a4409caa82d85c6aeba09a026a89618084ae82aa08e3448f6e3b89faa1d8a0923af8eda4b192d6921903247ba43281989ce002806aad29d721e4a8493b8e89682a807e3b85cab1718d7e33d84ae026abad440c86a828847e28482c680d84ee440a09a180a08e157854675ca06601a80b678f8fd6440c86a8288d5a11f8a120b1a036))) (q (q (ReplayFast.packedGroup 6 0x2a483f63f943f36418fa60fc8f36922a5ce3c088de5d1984e4099abe32a8eb90fcd47e51ea67a4bc9a766418f4e697890e6b2984e41f9abe0fc97461fe911d41fcf1697043f3613a20a6af8caa6418f4e69783224bc9a762438bfa2f783ae3e9836641f83f243992da45da55207a517725b87ee92d89560b5a0fa9fa9f7d45ceb022319f3d45bd02e6af4dfb37e8eb145ac3e2497913f2ef8cd144ec9964b4a34d44de1ee7da869288d511f0e98c0eab050a3043984d427cc1a421c31aaa74fc33f09ec5420d48e401948541fc1c207181da58b9ab2418ce86a5992de324a9f5412c4dea0f8f4a917503b9aa984d408c4161048bfa326a68d3f0c4dea0e84da349801e8e845a716994813b9c72a6974ee39af97453b2ced29334d1b404984d342c43e6134cf76b3974658b83660c5a61a99c4bb364390066414ba325b80be10c992d29ee5c62654a6f0439851288cc1a03986ce2c281ce093908a425a5e649aa72921accaaa9e478b9ad9a791cada624019a65169d47a4019489164c3a64b844e70c1a66293d447f265a3ea9ee446303aa56e1b481ce97b42c72f7a6650aee6d637741df1a480ba8f781de420911d079caee3a240fb0b1847e17b859278d82ba813809eaf485d680eabce3888aaa81484e608582820979d6a7c1815a03e858611881e68158d4628c8e4a4a9839e0bccf7237741e72aaa0520a09d6a0979f0602c815a08582f242181e62b285a50bcce220bc85a73a4a05d0bcd1be4ac8aca0bc446302c84628178aca079907e421927e46f82f339c8cee39240fb02c8e2203ea0621ca85a681782f200280627e8875aa20a03d169c15a1a88aca44f85a50bcc4620bc8e9203fa0564188f6e4968ddd1cac15a388917645b925a44e85a61a8a05e11882f23a4902281542f328c82f1118c53e0bcce9281540fb05680b2118875e1dda03e7e882be0d680621e2913616986a21a4a05e80c872a45c905e40e80f603e82f214f8a122de8d72815472b02c872e1ce8792342a83e1ca84ee41480f51e2d16a40a8d0a1ce44e70b1847e17b859278d82ba813809eaf4abce7289c9e17184e606fa3423f08f6a818462b363851202e869268c44e717182c611f8592af385d680e85ee78dabd20aea04e139809e7289c9e06fa34280f8e2218a87768188d563af90a23b6462b3f08789139caaa1d6875e139a0567e88476814809e26f9ca2727859606f9f0682ca34275a838a3b2835a08a9a9a56944e72aaa0521d7a062355875a0278e2206f8e4a4a9839e4b384e63b684ee14f8d0275a8a6e37344e73778dd228c8d863639d6a72c84e680c45930ae847e17b85d6171862a164a0ca795a0fe1dca13ea32a1363db886a84c82921db9fc21d5a0ea23482be3af8d56288ab661cd4a231e6a07e22bc5461c8486b1db85c6175a0ca17b9e56a32a136026877284fa0fe3db8d567f0886a12b8756344a0ea3af82be22b9d86139a07e363851228848af14f88ad21ac5c617b9e561dc85d6832a8ca84d84ee1578546761a07e1d58869164c62a11f85ee17582c617180aa902876e1dc84ee1d58592790a0be8369fae82e82be2aaa0ce29ea0d2159854e75da06a0d6806242b80b6414909e04082f22848b7aa934a7b0af8ebe35584ee3db88ae75d854a81a8d8e288c79a374873690e928922bcf6e22b45931718d821d5a40a13b87721db85eea458562151859229e8aaa74c9e4a7979e6a78b9e462889e3929ee142840a0ee8519d9e7f1a082288c79a3db835a0afa399164c5c690285461588d82a45875613b87721db8e221649fca853a0f2763a1068218d5642b929e3924593171a40a1518d82a45875613b87721db8d461649cb2752a08a81b88af28c8dde3af8cf5164cd4613b8d8e21a9d7e7559d9275e8f6e164a42d21acd8e28c80b6abd92864a5a48640c905e4a684c6161886a1e69fb6910a10d21ae0de1629fb118ac2ba11f85d617a85c6aeba116830a0f6360a40aa4584ee1588546760a11e81d8d8e02d8aaa8468a32abd92864a5a48641784c61e6a0e21d89fba162c35a01881010decd8a375928692186964a642bb16280e20de8ee211f82c618aabd281582ba0e29fa2175a03a01a8d5a26e886a1d7a03e0af88ae477ab6e3a6a05122bc72a7c1a37280c850eabf486b272aae221a89caab8a0627e8835a3568bb2175a03a47a815e477a48623488c63ba8ee65eb979634087ee200858612f971a155a0310aec37a0b1862a815abd211f858a3b8875a1dda06217185d680e85ee78d80961659f0602c82ba80f8ebe22b81be05b8e9a92448af025806a35682160a4a052289ab6e47a91f2057906203e80fe0d2880aaf0830921ac06a4ad472b118815a02c90190aec06a35689ba11880420ae81be09782927c1a05205680b29b9ab6d18ac58a0de8ee218a876e1dca14e841806a7f2835a1ca875683c472b35688ad18ac58a01a8ee2356847e17b85d61db862a7929e2e0d687721d5ab5a79a462b171876e01a8d5aa2587721588756) (ReplayFast.packedGroup 6 0x1e2824e8828542047a6b91e2e6ce1cac78a150424b093a20a150811e23489ae23787aa9508ed23c0872a0928332abaa6b232886e640e83a60718ca60fa90e68f58de249792ca28290066b189f26aa4a0b6b09aa627ce62231290b91eac8d294f87aa9b3886f1e48542093811e6b4824a1c596369ac87d612da6ca1fda9ae33d80e203baad66aa47ab1e4824e94f88d2150811e401a5423c08ef63c485a642087162f39a421f584b69b28fcea6b8c923268fae0ca840aa0ea07280c8ee61498e9aaa59d6e0428ab5150ca0a9b28ece6b28a0a0479ace21b9a5e3cb8cb60939a763e7891215099060c888d20eba20a6af8b66302a9ae342a61232a90e643a90f631f92364c88a8a27c8fe23988ace6ac8b1e2ba45436138a0a09384220d9886e697811e6b39a762448f9e3b39aca3cb947a234a20a94f945e6af87163028caa1f587f612d85423f893124c58de246090a21c987a9150c86e6978a0a09384220d9811e6b38ece6b2832a94f87161f584b61fda20a6af8caa30286be234945e69d891251e8e623999ab23848de242887261ea918644a916e0e4838a31280e26a88dca150516f3b39aca30282d645b50a3478a60d384c86e6978ece6b28a0a94f87161f587f6234945e51e92e645f87aa1c9a60e3b4a7862c59aa1282c11e07a8e1266c486f0d9886e9b2811e282824d21bc24e047886e282c1ea66c9c6e38290a121bc11e6b39a762468f9e093886e10d842258b990699790f64c8a6ce6b28f223f8a2063989ab22a38b1e9a88ab60588a091aec7de12c86b921bc86e1c99a763fb9906613918a58b947a093a65e4398de2234a20a94fa8ce5179abe1c59aca9838caa30291e33b48bce8f48b9121bc86e58b824e477c436462c71e94f486f6139a764628fee641811e6b3891a3e783aaa5190e6468884e21b86be94f4fef24ea8a521bda760ea824e0cc811e6b3889a26d89ae21b893a8829aca1b99abe1c58f2230281c61f5a88a43990ee43d8de242593223fba20645b9ab1462c11e6b3891a3e78cb60938d0a10883aa641a94607190e643b90f64688de2425932221388568829abe2d98caa48e8a8aa339aca3c88c0a8818fe26ac8e6219c916e0b583c6090a3da0388afe2fd8ae945bccaa51ba6693fbc2d60f1824203880ee8e79aa13b9e08614aa031319c1caaabaaaa3194ee33ce8de63e34bb30c692ed093c11e09381ea66c8bb2384d72a6134bb3093878b07a811e40399b25ca98551b9c11e2ec9909093c96e1e2824e04788d226d8ee26b397460c6a57e1c58baa58b87d60d99aca03992ee46286e63844ee323489b60938792047a57e1c587d62ea8ee29ac87f212d8ca20398cf775fa82e81c4ca351a9635093c11e093a6ce3b9424f33d824e32898325fb4ca325b8ca126cc71e10a89b133dc24e25b9a5e6418ca3234aaea1e2e64a02f424f093a6ce234811e6b2896e1e2991226d478b1c7871633d87d5093c11e093878a328a64a6b14ca31e29006328a64a6b04ca325baaba8f180be5d09a9e3469a7295290ee42588d295f9a3a4d481c68d9478b25b8b7a02f8d1a047a6ce3b888d29ac8fd63b4878a3288c06047a9624398de2a9b9039346c8be24c89ad093c11e3b9945251583f2696a6ca09343f330c8efe430424f5cb9a66692a54a4398de27318c1a3289836a9ea602a9b411f0478fe5092c43695f411f0fc9012346811e3988e862f09ab6690824e58c8b0a07386d29ee925e49da5e64268ade2b6824a27d8a8a061aaa66a94bc33c0a5c1093d01252194820938f4e99e424f4049486520824e99e4a6f8ff8489093d012521948239f896e3fba4e2614810e1c68dfe128ab05047c3f2404896e3e98d1a778a45ea738ffa093811e2bf8eaa1c68a6d047d0126989a423018b6632b8bc29ee811e4974bc325398523cd9909047da622f79486520896e3e992162559ab62f0831a04797492f0cf1a25ba56627d9aa69318a6d093c3f23469012778963225b824e2bf8b0e3aa8e9e6a98e0e1c8424f778901258ca45e2fc824e9a19ab5093e7ba49d909a778901269086d29178fa6a739a622fc8bfa2f781ce09380e22f09aa645b91773b4a5c145be7ba4988de23288f92a6482d6272a39e29f974a3839a6e1f54bc3778901269081ce49d909a1b4a45e2fe8bde2f0974a57da5c21dd8395409c7fa9954d1b0fc8d1a9708f166b090123f9e55607a4f3732983a68e9a5f9346cf363c0902651d94728e143f33469aca3cd916e3469aca3e983f225e9a5e95581ea4bc9a7697397466138ebb1fa8fe5346cfa60fc897a697a55607a92f269d947e51e8f260d98d1a0438eba1b4962e2d09ab232c907e6af8c0a45d8bde931811e6a8974627d831a48f517751e947e99e4ebb3ae907e6af4ebb0fca55607a8d1a3e9897a69787ee4bc9a7632a8eba5d18fe70c68f4b433a4a66644ebb0fc832a4bc9a7695581ea346aa723e9897a69787ee238947e51e899647192da92d82d699ea5c22f78bea2fc8f4a5188f12a18a4e2)) (q (ReplayFast.packedGroup 6 0x10caae9275c9be2754f679b3a57a55390065514ecf401954d384ea5eaf34ba726f82d60b98ba654f4e033228c822ff4d0f3878d0b3578e4e8ffa7ad317de7a7a885e27b44ba3ac28cd12ccc8a6a7f4a3f6f788e66d4486f9728fcd20ec9aa26d82661d1c3fea6741fb07e862310c85750d9c3665c180ea66f436703980ee5d741fb2e8893624e81fa10886226ba9afe591976661983669b39b4d0d9c3aa0c687fa1d190b64b6a64a6d0a65a0f38ed2062a8d60d94747964a64a6d0462307e899e1088ba224e89429b3886e28f8b320c686226d587fa419a64a6d246239f2900652a94a651786229928fce6d18fd6324866a3b48f922bf8b0a9e59b39188c2e69929b4507ec936250a6ce31781fa9b38d0a2e8893624e8942188986a1d1986d188cca60ea8d0e59288d294f86be1c29a42229818a0f59e4e435883a45180faa978621343d0066bc88d294f87161c299d269187f61c44c6fa5e91a907ec8d207e486f343976d07ee6ce24e894207e8c6e6bc986e6d5976e1fe89b683d870a229886d31bc9b61c5870a4019aee31b9a4107ec1fa26d4d0f4019769342c1fa94f4c6f5da99ce61a87f21c44c5f98c9b012e8c42a4624acf2a28acd1d1d0061d14b336bc90066bb4a3f61b900661a49f36d290066d1474794c9865118cef61d14377930ab323588d0d0daced2930416f0bf8bf5047c11e05b836a40281ea94c8d090dac11e0da83769539aa90dac16e0dd8a3e4029856047816e0dd8a3e0da900a6ae8b2e3368bd2a769ac611888063848cce2e896362cc990e27c83652e8c96e0d2821603a84464829a7e2a3a8f528fcece118c36a05b83762e8974e28f900a1184ba305b83760478c4294c8cda07a900aa744a3f0478b2e5cf44e703a8c1e0c58a3e3dc84e50dac9f605b8c1e0478c6e317834a0da8b0603a8a3a47da3d6979a4d238081ea2e88575380c36a2c18c6e27d816e3078c5e03a8a3a4818bae0dd811e4028806615872a0d8a02a6b14ba32e8811d0dac3763d996366158c5e31b816e307811e2d7a4f66b18caa0b9ab3248b8bae380836a50b990d380c3763d9811e58d8b5e93d8e023174f6705b900a3178ecf0d28d0a0474c5f05b83760478c5e5d3900a342cb461184c6f047aaee05b83760478c5e31b8d0a6154c6f05b83760478c6e342974d31bc16e0dd811e31b9ac6342d00a3424c6f32a82e631b80ea28980f21f58ece02f8e113b3c16e0dd811e402880658d8b5e1c6984a50ba296226990e260912d31bc16e0dd811e31b8afe3b380be40288064829a7e23198493b3cce60474c6f05b872b0b98caa307872a9938f723d98362775aa6d1cad1fa4818de22eba4ed05bc11e31b872a3848432109842e07a974a61496329539aa630880ea9128b462f48c2a6b082e63b39ab62c189f63b989ca2af8aae05b81be02180967584ee732a8c22726ab313b3ccaa8dd8a8e272a8f62e39a79384c5760474c6f1ca811e6428c6eabb9ac131bc3766b4811e384985231ba5f25d24e1307a811e384a5325d24e132de8e03047834a342c0be15d4c6f32a82e6241ab2a262911d27cc8fe44744e70728b0627d831668ba56d0ddc3763f94463047a4f602f8ce50ddc11e3f6837627c84e631ba5f29119846953984256c8b0633396ca20180ea342999e60d83660c68461342d6ca56c896e11197eea8d81ca237a36931bc4e604793ae4ec896e50ba4129998bde99e44e73f6837627c811e333a54e91184e650ba56a667836631b86d2342973e5cb973a2c181ce1fb88f215d8b468a59f82916a2fd342cfda0dd89f204784e650ba56a6678c6e911a54e2018d0a3808e126ab8df26954e1303a811e33383662c181ce2d19f8279c9de9380c8066949a9e37cd1769954d0babb811d31bc11e911a54e588962658595923078cb227d8f260c695f6231961a48f907e31b44e73f6837627c84e6047896e97c811e33dc44615d4c5f97c811d139c4e622695f5139c11e333896e904a6662f7836692088de139a4463428c5e0768cf5317c11e2d5a41225ba446139a6669a58bde9178e623428df231789f631d83a60ea8ae264096e663c92120b98a4693fa53663b4df363e973a21a9a9d342d73e63f886a6ab4c5f34289f63174d0b483921a4b690f60fa99025b98ca332aa51d317cae23178a8a32890ca8f583ea33dd3ee4fca679328c3d62b3c18666549f304798522b3990a27ca4492b3c11e9119ab69539aa6333942e95a999e58c974a6988366282cb060c687ea11849f30478bde30a8c429209ac25d288de1ead11e26288690ddc11e98d985666887aa9b3810e522948e3808df219a83751eae636047478b0ff82091cae5ea047463318ca5e11b9c7ea99545a70e99305150e90ea37424f0e98d7a44483e5092c1b235c411f150824e047872a092842210d878a40e86e632883a61eaa6b207185a69ee925e8f5a94699ba6ca69f45a71ca88d2047878a5178542093824a10d8ca242085a62bf8b0a3f38c9219aa7966ad90066ae47ab) (ReplayFast.packedGroup 6 0x8fc802e06b836a014830694c94de4d18b06139938506bc05210f8a7216494f206b862253641af06b80521648a7253c836a10f8b9e4ee938693a94da2018cca2718b6e2758fa625e94ea32794ae32a82e60e8a592449a6552e7d00a5404593164843d109cbfa8df41af10f8cca0da8f5a0ca84262e78bba310917a06b4bbb2e7843e109a50a29c836a47e95152e7c43e109832a012803e25391da0818741109c43e29c805253c8c421098ce201495020daa53240294d929cca7210f4b533c9831a9594ad3ae2a70529cc36a01489c62db901229ca8f65364a730da90060148592955950110fc36a22f940e483942695590124ff402f30e89be00b89c200f8cde29c8b5229d844210f81352b1c12a8e743ef0768e6624b8bba0fb436b3f28369290c1daa22494b0b9a5350dae90a22f805253e836a164941d0dad3660da939e55b83062c281ca0c593e20e98ad292b436b01494fa0c1804a00f836a08088be507894a9b28451252d56e4f88ca64d98b0a0729f22252942a2cf9535252d3662c281ca4f889b239883a62ef8bc60c8914e53383ea2528fde56149b332983a62c281ca2ee8a4245a436b01494fa012803e0da956e08196ad0dac05253e832a0ee804a00f836a561894e08184190dac05253ea50a403951d014c36a3078fca0c1805226c939e4f88ac6561a54a8f5925e3b588be55b4ac70f78ecd26ce53255b8b9e26c94ce95e95864f88ca6882955e301a5a247d49b394c956e0eb890e0c88ac6882955d014cc1e0da8fca2098d3a014941e955958648489b21d494ce420a90a4479365420d24e10349b324e89b242052130da8fca30783064e79212533921a901924f326ab92150521b24e93e210c842a55b93662c291865799485484cfca0da830630793e295595862098d3a01487921d4921210c842a55b93663298b0a4619a6e521944a447a615484c9123cb8f9e52aa2064c491a24d5966e5214b9f2c28b024d9a8e654d472b329a51d0dacb9e22f836a4e593da307830626f802e271804aa42935ea3781bea3aaa922358fd62bf953203a8f161ca95550dae90a307836a955924d0dad2122e78c1e0c190064a0921a3298c162c28cd24988de2461a55652395660daa8d54a0cb0a4869186955948e494cf16a35521b95593a5484cc1ea37a90e23595f64ad4b9fa428b9d408d3560474b9f3079212012803e22f8b9e4d78422408820630784220ca88260c18d320128d2600f84161708e8a528893a07384ea4a0521322f8b9e4d783065038ece55f8f22a8190f64c8a2065284b9f307830648692522e788dea3795e6a434b9f2c28c1620992d63298cd2497a1aa2e792114b5c8262e792b740193e9494d21a307842240892523078422209830634c804a349803e07e893a07384ea17082063a292837c29f0e1a59f29494d082307521b307921a4cd8422408924f401936d408c04a00f9021486c8260f790062e7936d408c9420819021485c0fa7c952134019425483d0065035207384811d307cc1e26f89c6aa451fb402957d47cc41e0caa585307c8be3074f67239a9413c6cb4e06d8abd307d1f23f283063078f1a404900a54c957e66793da52494a253187ee2289012a42935e2c186d20738996473909694aa8dd3c6d56e54d8c122c093e222883aa3298cd249892da3d983d5307d1f23f2830630791f60c18fca47c8c1e404a90a4d74c1f47e90124029532503957e3e98c1e27d8b0623a83ae07283ea9768f1a3d3a9069bd51fb55b941e54d8b0a23a8c6547de90a4d951f347ca90a4d351f33f291f222fa8c129cc9be2708a7147cd1f222f951529ccc3a2d48a7147ccfca54783062c28c1647c93c20ea8cd249892da57da8de226a4c947ccca64f051eb254897a0d0ab2d478d25e979ab7d461c3aa329a4ae06288a6867517f844ab5e839511f085830634c804a349803e07e81ce3998e8a08184ea447516f27d8b02453512b8ad88328a2511f7dd9f861e69f5142ec11e428e90279b5083012803e108832a0818415419e3a6981503b10ba3b53f9e7260474fcb9c985413d9c186a374ed7a3ba4ad3b3cfa633188260f04ba726fa79a55547871fa8f49164cfb216443074f3830654287864e389be22f9542306900e4048ca655395469e6a8ee54fa4260b9926249992da93fa4b694d94e229194b522fcb46a3a47871e1a5f255047870c1950a1e19546403a5ce55347870c19012542459333283ba91d43070c18fb29b39546164938e1e194b61fe88be54f8ba63b48ece5508cbe91d93ce0eea5ae5004ba793c830522fe9220c147870c189be8ea8ed60c1859222f802e014830a98e4593955954e9b3954694c900655043073b3954232f8306553a4ea0dbcfa60f043079b395463b3954294c938e3098f6652d831a1fe88d23c9805234e8752538802e32d89124f38ba6164940210c8306337953e0c2952a0db8ed21e14ecf9b395469558ecd3d9cfca3d995413f2e5324e394e29b395464f389d654f88d295e954e3f29402)))) (q (q (q (ReplayFast.packedGroup 6 0x7368b721e48b761d4885a738882644191ba0209cd626185f222c408312e82962309cee0208002057879a7368b721e48b761d4885a738882644191ba26884be4cd44bb13d82962309cee0209c922599d0202e808a723910a4179c6612e822a0899cf23a59cd512fc5c64e144bb13d92ee33b80f5057c08a72382962309cee020910a41790fa40ca48600084f612c847a1e39ce221984be71980b69f484ba3659d02267815e724499f7199cee26793b21af856e29d90369654a777199cee2f98bd273c8a76289823e580499f085826203f8a2673c44bf2679cd639084be12e8d0200480ba1cd9c9273684764eb4e4319e9c9239090370ff9ca5267c99a191828215a8721219c4b23238c8a2fa8bee73d8d8e923a7d202b801202e9c6672481624eb82560818476a4b9cda50c872e15c8826266a3ba256478f226808a72382962309cee020910646590fa92184f6262880e0d29316725a94a0d69c664eb9c9202e896692384ba7409cf6057c67a4ec408b729815e11684f6000829644290fa92190322309cee020899e226847a2198b761e3808a2da9345219c47a13d80020a590fa921903244288c273b8082057845a267860a40d9cda1da9c960f1898a219503722684b23238c8a2da8b762fa8bee1c987de2249036725808a0c2838272950372268b760b5a7f1267dce272989ba47b899e1939c9640d875e4119d0540dc4b22fa8bee1f79cda1e69b360af92a240d882602ea4ba724464f2da8b760229345057c2962309cee4429076441815e00084f612c9c6602d935e4bb9c96729864e1dd875a7419cda3af8835193dc664d78186020847a738860a1938c429e09c91193c64ea2348c3442905e2309c8e4ee910e49684f62da91164f39c669e48a5673d9466363897274153cf01c800213d8b6a2dd80b64d792ee03d9c960d283094d7c21a4d753bb00084f602480a67199c9602d835a4bb917a4d7c2327249ca63109cd5445c8c2348cc862ad48c3443925a442905e13d8b6a02788c273da79235c9c66284806602d810229c8cef0d2931672548c32da809e3638dd63748a123db946674142971cc8295000c0021cccd5e73e4003000911643f8297ace805a019807a7199c964d79ca5000dcea1e884f62da829640c90fa000a48e1319cf633bab3a020806673ba792719400313d8b6a00080b6aceab3e7198d6a73da79273b429773a87a213d873212f8676735829672947331cc9ce273a8d2274087a213d8d023639cf62309cda1cd801212e86764ecce9273548c32fa8bee12c87e22dc8b7623187510a5c73273889a673a87a22fa8bee12c87e213d8b722dd84be131a7d20049c660a593b273687521d6875e2309c967418722ad1856a4439cf649689714ecdcea1e88bea2fb84b21f88c8a1cb891a2398ff66dd473373a87a22fa8bee12c87e213d8c8e3228b722dd889a2238752736882a1cb87320049b254ebc0862db8b764e3c162a88538726288b14cdc72215a933673d535f2da8b764d1c3820c253373548d8e13d9163acf910e49691614c5cb6a2ddaa292f5cbd22f552ef13e80660d6a872ace52e7365a7d6a918e714b8d0ae41452df1739ee54b5d2d64b79e9a17a9eb54b7c61617ba2354b5debe89085e68ac44ab12a87814adc03e01281fd4a0e416997524f4029c2d486c3061144c430ff827226884461148c429d0a459484c956a738961166ce2a1a58599221c886255462312286228c4487b21ea8fd483c05e08d80fd26cc55226c4a4f7baa1c6184a329292eba22934a0f2808a4a2838aad222c3ba22251fb05882622b9ab9547dc6a2ad051933f2a679275c082275517b017a811319cb06319516b303ab31369cf4e369514f3f2a385449cd5eac645931758591447c5261d24e43095a9a92e5cc0e9304a9b2a68b9534ec9c634e417f05f8e41420e8da00b5067a38802d3f2e8f200b4ed71b486c607a4ecf1f4a46d34eea9a00b492b2418929002cf6e352a39a206800aa8f9191339e49eadf49e32c58e822a3a3828dd8ab627889de6a4866aae44ce33299065315c8aaa7f4c3b0219a91307d002198811d2eec08605a828606f4b9f2609c8129cc35a04049d735aa6f212249b3032a7dd22fc95a07e8969188cd5e8ce459319b815aa11454317e860678d453b150853a635853614c9db514ec54276aa1ea14ea20d150c54216485061429ded164c54277385168a6454314085121439dd9104e92a10444e7357a7ad104c41210fc3b616c43a31baa47a12f436f52e94be40390126e3a3866e2436b2fca1a506bc1da23f83e900bc36a06b802e0db965a07a436f9b2802d0dac5c615041af22f81ad0c1cce63368c4211141af0da81ae40491f906bc02e06b836a29190124f694c6528a9ba0e98c561fba3d6470ab7a51f88ca57d40533eca62500bc1ae0f7836a014802e536830653c8cbe402836e5404307014802e53690120da402f06b836a014830600b94f2a4293464ee81ca2c289b29cd8e620c894ae3ff9006540402f) (ReplayFast.packedGroup 6 0x1884ee15185627329cde73d80b6363814a73b8a2e29c905292184c61e68766736414b02d800272d877a72580622daa452284876629c92e273640a701b800272d8b6a2f98bd274180a605284ee15185627329cde73d8d4a3db81529148a821db8aaa7389cfa7238616047415373d8d8e71980b60009cb673b8a2e376928692184c61e68762736414b0009cb60289d067198be62fa8bd290284ae73b9cde35d9cf63e28a7e3db853e05240a7737806e7199c96018800272d8b6a2fb8bd20d6839602984ee15185627329cf602d8d8e3528f6e1639cee9148a12aed40a701b9c660d6800272d8b6a9029cee2e1971a022c50e14f9ccaa2c9cf501bc00272d846a321855e01b93ae022a40a2ae408b01b80c20009cb6023855e09a8136029a9363109cea725846a4eb9c8e7378c8e3228bea2fb863e738888e0f1808a1d99cda1f6879620a9871022c0020229cb5029c00272d806e030855e09aa75a729406f0009cb6322806e1de876e3f4408b322863e3f4406f7249cde0009cb6023846a3238c862db8b762fa8bee725808a171864218f9c8e0609ce2053806e0f1805602b80ca732845e02987661f79cda1e682be4ed902a41b8199029cc8a3f4408b7259cde0009cb61578b6a2fa8bd2a45a87a9028d1235f9cf673b9d063e28b863db9a12144a83273240833639e8901cc14e063401719fa7cd000dcde00080133228fcd002cd8a45840030058b6a2dd8072025830a00486461658776741875a3238c8a2fa8bee00089a622e899a102a64273a8ff61f68f6a2ed400301c801602580121918b6a2dd830a02081be00c834a1dd9d06359875a7368002732872213b85521559c6673d911e3db800a443879249684ea3618dd1020cbee2f482820a28399005dca60009cca0048072191828a2698bee2f487221548396005407300480027328bea2fb8bd272380720209c66149808a73dab3e441910a465905e0299c960e5835a45e9c9272989a63109cea054875e7418f8a3db882220688f25da415373a8c8a2fa8bee73687da1e5a78e5e197522409775029dcf67198bea2f487761d69d063e28f6e0299c927299cda3238c8a2fa8bee2698c4273a87da22587966d99aee2399b71029cb6a2ddaafa45e8a2e0d29cee0298309022c0827198526723807200480027328b6a36a85568dc9c9202c814e022917a0d2835a725a76a138408b116905241590fe123874a33e9d06406875e1dd9cda0af9c95020c0120009cca032855205780120009cca26c9d02723808273d9cfa01cab3e44392b2354861245940833218b6a9e48ab9004dca67358012020808a1939c9601e851a2da8482443925a054819673da7922759ced065c51a0bc41531939c9601e851a1209106465800273280ca021827e284813e04e855a0d284b9020c012735847a719808a0209cf615f815228b8a3273b8aaa73c4153019851a120910a417800273284860249d021eb9c91022c5fa73e408371980661468002732846e2db8b76120910a47b905e022809272480d205880560259c96054835a02041532db8b7611b80d205880560259c9636a9cfa3578aaa47e9cee39189d235b8b86741409302c822603f408b71980661468482442905e0009cca2da8a120229c964c580960d28d7273b8a2673c9cfa3439d0247e9d12724408b71980661468482442905e0009cca2fb8bd20b5835a0e5808a73b8a2673c80920899c9247e9d023439cf9024ca2673c828e2f4959223380179128455004dcd614680027328b6a723807217d848243e910a40c907641780920b69c6608c8012284801673b8d720298152725401701c8482442905e47b907643e903200581530d680f60038195005c89a7188b62725819e1dd875a7419cda005a92673e40172868a2a2df8196003801605480f6ad283d20d5879e3d5401308caafa04180fe724835a0049c961dd875a7419cdaad2879221742db7359c8e17d847a15686561f540937238072735851a17d8482441919673d80920a542679e78dd1024dcf6735851a11e8b6a2dd8be62fa8bd20d28092719857e0d69c961dd830a7418f8a0298f6e73b8a7e052ca2e68240930d29c8e0009cca11b8c8e3218b6e2da8b76032814a0b69cee024805606082669409352295823a73c42db3549c8e01c851a17d8812120414b1939c960d4835e354807214685f612090fe455910e496910a41d90fa40c889a0009cca7188b620b982da4109c92099814a0249cee2e19d061d79cda12f9d0236284863748a161fe88063d8819a1cb87361ba903e0548fa21a191aa21444bf2fa8bee92c87da0ffa361052c07214685f6120910a41d800273280ca11b8b6e2dd8056052819912edcf60a5cf722648821057c52aa089cf5022cb6a0278d722aa8a12020dcf208f8105000c73200080820228c42729408b13d808a723815e1e69cda11d80824eb80022dc87922dd87522169ce212c847a735856e17c86521f540830229c8e12e808209f9ca5020dca60a58002057879a)) (q (ReplayFast.packedGroup 6 0x4049c593f4c18a0f24fbb3ee8fd2406a59e6e990126f4501b97594e64539bd53f4cfba234a6ca57d9bd53eed00e4018fba6e9a5d67034fbb9b2a6ce6f44fb749d909a1f54427109a349204c8da3f3412b04a88113e2d2d2ade4ad70628241233c1ce2b547cf1f388ce86f86167a148cf18386127b847cf7bca1d6182a3211f2c8cea3e46331f287ce18c4f6f13ca2013d8c1f29a84f5778ca01a17b9fed3bbdc8a3f54e4789286927de4e43359a87d376cdda404900e6d54ddb6d4900a6d34c5f4039012560474b50d944e403943d177c74a8948c5e177a1ad360d9fa67f4d67404900a6874bef47780bf1c780be2fb88d606d8659352c7062fbc8d21c78bee6a04d230198d0302d8d8e9b74cfb09f89b533be26a1a29f55321cfb22244a1b2718a192fbcbee11a88b6321a896a438c8f37b8f5d321c71e04780be17f4bef02f871e2ed4be722999e92bac9c22718aea00b4bb7047893f24f8bb62f985ce180a1852f9e19617aa1652edc93e928860ea4f4b6f17f811d02fc0be2db4b7f05a85be3f34b77a63993a65289126624b733ecaad92dbc71e9b28b4e8d68eaa936999502fe6ca02f4b63557a8612d5ca52a184b1b4be978102fc0be2c64b2b9b19b892c6c8d61c789b610a89aa3f5847225a90663bb8b1a35f8b2a958a45e39fa8612cac8d63f58d7e1c78e763aa8ea291784962d699992c6c8d61c786629df828e39d8ea929feada3f34a533aa8d9e3ac40bf23498ea02f4a1b2708a1a00b40bf234945e1188a5602f802e1c78fce2d38a526a04a7740197d529cd982401997d02fd18a234871e25b945e1189c7e02f8a5700a804e0c2a949261c986a5a9922246998902fcb363ac8eaa3678e7a34f804a27089c61708a1a096865a17f80bd294ce323aa4a3b3c0931d0aac2aa9f08ea928acc929e5866917fd2d628a85fe17492dd17fca2a89985fe7ab4a2b18086061759ea50accb4e0ac4a1f19ea1e1286cb362bb4a173138ee2722a9f29904987a5a9949172c5ca26145f703ea0ad150ca16150a05a17d9e61285e03aa949e41279c08630eab5505ec5b2a4a817a10249d30cc83962f787d921ac91e21a4987261a191269cf9e0eb891e9bea549267d0065e7499b3688e15010c04200981bd261e2be178a239259d8c240198bd172c96687285ca89b4967175a6fd230d00661948bb160aa6122cd00662148970278d71223d006601488b4019679219e0f6760853e847485b0c58c1a338482f341a831120d17ead8848220ba091206cfbea9948133128b291f5c18a99447c3272a9910f8d08a425a3d649a913e0f8479fa8789951e5d732315478f584993e238994d1d5c7561e3a17617b9e811e3c6121789ea91d5deee87285de89b4733605880261e459f167970a1cc474b31785ee184a16d1ccc7fe1f997811cbcc2247fa4fe9498a39193c94e222464b0308ae609b85f101dcd5a01d89cd18fc7a21e6a28517cc172081459f16797125c29721167c59e67587fa67f459f1fa970a677458f354852e8ce457f38a8696167425f097a715131c0fa798a0ae177a05912fe40a42e44bb175822619b859242a86ed124da862878c0630397dd121cc922794483ad8a0e111ecfb63eea4229c6445b428839b6a4801e9c5435f3b493050d5d2820bb414b0529dad0d4c1ce7e7419b066a5210bce38a0bbcca64b242db0ff9f79067c0ba363867a68c419b35b8f8d052c14a88741972d58445063c6921a8a225060c65224f811d057c49a194415346791c1052c52e856412f2c68a8e8f3a5b5029cd5e1248e51022c68a1bb4083142808101bc0328db4063236811d004c54aa0c40032da800272d8012018806ea1ea79219287721db875673b9c8e73e9d067379c967368d62aee406f73d806e73b8d4e0009cb60048772741876e1d59cde72587c2736406f73d800272d8062023801201b9cd611a8b6a2fa8bee2f4a4523608a5673c80a619293ae12b87727248756152812e7418f8a08b8089029cb6a0009cb691480622958d21022dcde73687de7328f6e1e69661018c0627374073a9f8dd5018c06273d9c660009cb6004876e725835a2f48bee0e5806e73585322da8bea1dc9d063e28f6e5f597222e1849673b974a9148072723860673e4063719800272d80121db9c960d68bd22fb839601b9cd614c8c862da8062723808a153971a1dc9d062e19cee9148a522ad408b73280b6017806e735823214c835a03d905201b9cd614c80120009cb61d590ae73640630009cb6719806e73585320048bea2fb8bd2192ab1e1db854e1d59c960e59cca1f79cda018835a42b80b61e69052463972e03d86de20340732f98bd229f8aaa2a0406f0009cb6022863e3228fd2737806e719800272d808a1909c8e017863e73885c62fb8bd21de9c960e583c60d6aa021d9850e14f9cda7329cf60bba3724299c9241c821a01c408b01b9c660009cb62fb8bd2029877a725814a1dca9727389c8e0f19cde0e5835a02296c5052c06e719800272d80a61de9c96) (ReplayFast.packedGroup 6 0x95393520fd9bc26d78bea6ed43f750b93529538fa6667a44615da44a2f7a48291783f63988bd62a28c5a54b843d316c6d222888062398996472a4fe470a5e642aa56e6df8bc60738ae127ccad62789afa27c8b534049b4127ce4466cc8cb2667942e9539ae64d49b220c68f2603a90aa99d8b522c1968642d821e31692da37e49e327c8c9e4459012278511750b935231a984a445900a6f551171b48806226899647192da470919e40288da6b193563188a7531ac8e62409bd52b5c0be7038ad696780be6c49ba64459c1231a913f02f82c6447e6662f88655445c0be5eb995ea5890f64c890e646889163c890063e78fe28819c0a4d58e626fe81ea7888b2e111870e3aa4ad702f8ad631ac8867024c27231a6d12b5cad602f9b1270397ae9119bfa667a54e50b9b6e6fa93522fac1ce2d4ccb2309a6762c189f642ca5e631a8b512b5c0bea2f80be6c49c0e5eb8bea0eea54e50b8fb25969bea4d480ea2b5909293fa6769189b6d2b5c1ea2b5a7a60738afe6fe8cda2f4a5b92b5c1ea3b58ad52fac0be7049b126e98bea02f8f2244581ea2369849445cf9e4d591a24c48b46912a2063f88bdaa8b4ab30c687ea23e8ab142ac8a2201a676238ab990b1c2c6a7850a7a2f908a423d00a4069c55422dc524039c59408c8120474fbb073ab7d037c41e5878bda7f581260cc937ea8682f648992ea01587be07b80dd37ec3aa22883d52b4c94e2b44d4b98283c9337c8aa04741970658cdd27cd00a5f649e34029c550dbc36e6e143e3a5481c60f8445b2808e8910dd0869a98bb102fe6ca9b3888602fa53262f95565548436278997a27c811e0ca8bee234945e3f38fd6a448bce29f8a2a1168409278e5326f383aa9559c562fb93522478fba0fa90e64688f9e6d0935659b811d10dc88602fa53271498be6f383aa55595521088436234997a4d4a5563f38fba7158a2a3c8891e70e83ea43d93228819b4102fc0be15da6ca9b388865f498be555955202f9c5212490227098b3e35293522789c3a3839a0e20280e668a997a332908a1c288d6ae4a91237e8a523228c9263d508b6f3811e2348a7e18c9b4141dd0d293f9325383ce0e1c587b5408c8866f380be2848d4a4089c3a2a38b1e2258ab61c2a89e6d08632047502322193524089c5141cd65a04740bf9b288d261280bd41bc1ca27d8b0697640bf23488866f3955255580be65e842a95593527158fce28a9c3a41b9c26408a6ce714506f22188d255495563f38a2a70e8faa3eb8c924d498be2cfaa962ad87b61c289a26d0811e0e6891a07388a67e24a2b2c7a3769dd8a29408e5567158f226d08ce78818e660738ce502fc3de02f84493fbca8a2ad4fbb0719b413c6c93a26a48973ac8aae2258ab511ec47aa9949670f2908e09448870668885054c152a50488741b8cce221a55663148879b389651f2c71694f44a706e84a619842b747882ed066cfba06682b61f242af0ca8b4e3c681b610782ad0adc8260ad8bc222146573d3a92e10f42af1c3a5860ab86553a9c45251842b74068c4e3f29202543900e55842af0ad82ae9e4a7c23a9419b1f2819a3ee4b331088fed27cc70a108a53d195e452195419b955819a0ca84229b389f259b8a73209811e05e863316185f5066cca6209819a29c8fca2fb93522cc833227ca65e439a3d64b6925e29d811e1c295e6ae488d63228c823eb8fd6517a8fa11a876619a8f5229487de2bf8b1e2cf86323008cd1066cc4e3b88b329fe8f3e0668fca2348f5d2cccca6209896a2fb95e64d4811e29d90ca8f5919e2cc9ae699799352cccc2e64799823e7890929dc3aa2cc47cb1f28a763ee4c9f4029b4929dc82629d84062214c6f2d38f1a06d870e6a0a7920ad44073cf8fca98f84623c08be2a4b84052fac8e62469c1129dca769b39b46401a57a6d24a7729da57a9b38fca2fb935223484623f3945ea448a563e58fae34f8f522fa834224e841a1f895e626aa69a8dc87ae0478e9e2bf91852faccce29c844aa58891694f90e61c291a24084a779b3a57a29d4b2b579811d1f2cfba20987ca2ca8887406843e5439012556443f57d88da9708ef63c48fa63318fca464aa669088bea95888862a4a5aa10f8c9d2cacbc22ca4b631faab792cac36e2098cce2568f029c98fc6047aa723e58c92ab68b2a11580fa17da12e16188e26c44b2b0ea8ca666581860f590ca467890a6c4900e6d2490b24293550dbc36e6db47cb3eea6ce95580be29d8b2a2348fce3eb8f963f58ef65178fca4d48ca60c687ca6d29562716866a1fe901e70b8b3eaa589e22948e9e71087163988a2268547cb0ea8ca62099006244955a6d18b621f2811e229818a31b93551f2c70a1f28a521258afe69b9a1129dca765f6506f626900e63193d2404914e630504799fa945048c12215b424b2d399960928aad2becafa00b50431b687f68a344076a68405406d0424039019410dc0e4019c1137ecb3e37e47d72c387d540fe6ee26b50370c588fe981502b93e8bfd406dc12))) (q (q (ReplayFast.packedGroup 6 0x3df4c5b3168f024e593929464ea73168f024e993a29464c5b316900e3a94ecb3f18fd6324889a3b24ea71018ea53b5ced29c04ea73038caa3c0a53a3f18fd6324889a3b59b6a6788b8e43889caaa49b79316cc5a1018ea53b5c2e61b9831a25287ea3b48bea42d8fc627292da3248ecba9a8ab93a9c96e3c0a72694ea3520438ea66d899da23b90ce1ff86d65cc4ea72528eba23ea4fe3a999e9316dbde0ea88a23ae93066e58ed23cf8c593a9d1ca27c4e279fd92ad366c90223b9afd316d9b694e8c5934de4522af4cd71fa87e65c942c336682c11eac7aa25d83a632a83d2434a4fe303912e25fa61d1cecf821df40db2ff8d0603642c33af8c0e32d8caa2d983763b68f9a4b18fe240c8e261ce82c24924cc73378fd20474cb32569225316dbde5f89c324389a1d083cf2e32da6120c8820d252cc0e25243f72328fd50f0c3f60f08bb70cc928e254c96e19543c30f0a5f20fd478f0e9a34e4448c550f0d6a22f0896e9678cd625b8bc20fd895204788aa9678bb61e38cc632aa34e44ca3d60b591c23e989f295183c22558ff63168c263a94c5b510847927cc6d627c4c272f78bfa98b4ad73098ad61e949535a88bc225b811e45c8cb22548c5a161843e11d846e011802a11a84724d894ca06f85de0629e76340c79a7a349532f0896e2544cb304783f60ca8bc225b841e05e895218c8c5b529843d254d4f610f47876d387861b0811d1e1cb7a6d386d20ab96b90bfc2fea57459f3e98462951a69d0fdc59e0fd896e291911e667859f0fd896e16787864bc82c51e1cbc20fd939a25b95ca10f459f16787862f08c591e1c952167c3f62f087861678cb26d983aa45d930532cc2e6303831a1faa5363d2a4fe6c091ca23c89961b4942e59d478757283f5167cbc222688a26d987ea3b2a6550fdcbc216783f62f0896e1e18f4e2918fa63fd88de1ea8bb7505843d1e1cbc28ef89521e387aa64f878665349532f088c6254993eaac87a9254c7ea974a6550fdc3f62f0896e109895232c939a10f49533d389520d08ff6326a58e2ed841932cc96e0fd84262f08cb225b83f61098d0131aca4610f43f72f083f6167d39a25ba59e10f43f70fd8bc21678f4e92088de1ea9416464459f0fd8bc21678c5b1e387aa64f87ea37c459f0fd8bc216788de1ea993e1faa5f6995459f25b844e31a8c590fdcbc225b83f64e6859e253843d167cbc24e6939e25b8c2610f43f72f0896e16788de25389520fd8cb31fa8cd50fdcbc237c9b666bb83aa22890ce4c192da3b491c6a3583f5167d99e0b98bc225b8b7a32c8d02167898a1fa899225f94ca533a00a8a8847a9da876e3448dfea614d032f0896e37c8cd7532843d32ccfbe0ee8b624668e8600b8c273ef8c25327c3429624c6b264897e8314c5b82f898283e4beb32a999277591692f5c8f28a44bb709c8455109c42611582721d04b63253a3792d4ccaa2d447438df894e2fe87412d4c3ca37e82e65e74adf2b7a0f52b8c6522ed4adf264a0c106bc1da45b81ad2accab25df4ad73a1802d2acc7e65c74a0b9df818127cc7e626549e38ff9125221c3a632a83d27859db10cfc33e922481b83088da0479e9e161a08d07cc1f22c8444728c8d010fdeb7a047433f975895509dc33e09d97d62b59b4665f88fe40da3d647083f61118a466e28b625969ac1111c33e221827644f83f70cf97d62b59b4609d997e23f955e55680be716908a999a59e2589bd22288f9e5169ac22368fce517a11219a8446335870e294433f09d8ad602f833e5bc97620e9900a5f690125f4a4463e9a54e5f1a6665ef81ae0768bde27d90ee41b8ff2976a49a4d48e622bf8ae29608a8a665828a225433f09d8ad6201833e0fd90126d0997a3e9903623fa3d6470ab7a40843f70cf89f22b5433f2b5880609d80be0cf83f644f8a46206965a999811e2f7ab7a470a3d640d9406464481b23c88fe64d43f702f949a9998bde464433f2018c9e0cf900a660965a40d88fe3e2811d0cfc80631a900a6f59982953a96234d924e8f5aa4203a91c26859352adea9b66b142772b580be0fd82765f59b46221833e5729c590cfd42e596a54e4d49ac23b59c2a22a8c2203a8ab29189b8909dc3f62b582762b7900a57297d909dc3f60ee8ad602f88062788a0a3ef894e4668b524048426291a37e5559b86115833e2fe881a23c874209c82763ac8dfe35da01e6834b530fd8ad62788b51282cad60fd89e227cc0be42349e3572942e596a54e4d4811e327900a70b89e29189b8d278c8f22d8a55a99d43f72b583f65f59bd227888872219c51278db462789c5a9119c3e667942e9539b8a4d48a0a70a49e36d18f9e50b93529539c2a03a86d2239984a9128bda2369ac24d5818a46990969e982422c181c28ec9c3d0fdcad627883f65e5976227c8adf40497d127cc8e6228a4465f1999e50ba54e5de93525ef87ee1b481ce27d8b0626591c2979a44a58a8add0fdc0be2b589e227c83f62b5901255480be10f43f7278a446667942e) (ReplayFast.packedGroup 6 0x8dd8a8e8eca5b604b89ea22586466a4437732a8375221c1ae95a884e01183c25b09b561b4a59e6f888a206b8caa5f98c0e2e389ca5b08b469539c3622188cf03a82e627d8b063b98966272a429213d42e06b43772e3a6ea09ac9ca09a4313233804650694125be994e3aea6ea23b8f9e0ea88a243390ca467885238b93062138ebe434922a4c28caa3038b8e3588cb63b683764b18f2a40c8fe2ad28d920c4923d233c0460f09be25f9ab86663478f24088ee6c0426b2a28aad06bc1ae40382691e1cb0a233473b2c98a9a9e5a86116ac73a1e044ab16b85aa34f80563d4a7ed068cf1212a41131c3811212581a2198426b011826a22880526f6426b06b900e09a46bb2408906649446723b890665343530e983aa653426b06b80460f08caa25b826a66183a624183525ae8452376a94643992da3159aca236965a258a1110d4c04606b826a66189060e983c225b8cb632a8b66376a59e6f689623e78f326b2a94246a90da4918ace37e426b0f0804609a81ae32a83429189bda0ea8f9e23b87865ae8dda1198bea6b28352432914a467884e1c9a8d63c488da55a956e2048a2a19a9c463d48e6607386b90d4c3c2011826a118a4626f681ae3e788ee1e196ba376846632a8bea6b288daa358f121e3956a55b8dfa2a481862048c9228a8ab67118e9639983512a4c3c20118caa06b826a9189bda23b87865ae8f9e3768bea6b288da2de8dfa06188123248fae2ad8abaac38b3e914865d1e3c3aa011956a55ba2a283083fe7da81ce711878e432919e214884e1a88726a9291291e3ccaa37e82222c7a2a91e1c0460f0826a9189bda0d08dda1e197de10782c229c478706b88ee3e783aa01190ce4c190ca3b4919ea3593566b2446701183c2376826a9189bda0ea87861b097de6b2a9564c1426b06b900e06b80466e488fa0f08caa25b84665aea59e09a998625784521e3a1122369ac909ac1ae011a59e6f69b9209a97de0f0896e11988fa0ca8a92236a912376895a1e1841a8a88702686a83a5904a933e780465ae88fa32a9aca2fa9b4d119c1ae0119b9232d8caa2d9a59e6f683aa3e78466661a34e43992da48e87c32b383d5119c1ae011a59e6f69b9209a97de0f0896e23e841e0ca82c26b28dda256817a9c842c31078ce109aceba0b041af01183c22a4826a0f08046717958256184629679be20ea81ae5b084665f987c26b4818aa348afe2c38b0a70d9c4e312a38227f8a9aaa5a5b630e8a811f0cc06560958632a87c1119cc0601183c232a82e62e384662728b0a221e37671341af0f080469679be209a9c5e25b8cb20cc8ee266388ea2588f320f080466b49b566f888ea0ea8c062de81ae2b182d635e88864328ed228ed19e28e41af2d39ad26d59be270d81ae7138a8e96d824aa27aa7618c4f331c388da8a889928b84ee30cc9be21079b5629c8ce31c388da2b74cb30f080469679be20ea97e643393064328ed2467a8d66b49b562398a3b4d58f963f143f72cd870e0fd8eaa2948a3909ac3c20118a9201183c209a96c26e69c5e30195825618caa9679be20ea8eba23897e632c9ad21f0c8da3f3a8d63248a2a3b49c4e2c28cd2a3492620618de21f08ab932cc0460f08caa06286dea3487962c38b0a1f99c367139a223129cad09ac3c2011826a2a4c89a228a3ae6f84a3b39ea86109ac3c20119b9a7178c06560958632aa59e6f883aa238826a663a34e0c890e68f58ce24b691c22bf83d60619b568e59a221c699961b9ca523248a92a188fc509ac0460f09b9a6f88eba5f9958225b841e09a82d67f59a226d5895a3f0426b01183c26e69be23ae97e610788e20ea8c06560958632a896e76ca4b63b492daa3591c66b489f2688aa1a32c40471b9a8ce975826a0f08b7a25b895e9f9983e3c0a7266688a3a0438e0637d80453b2cc9209240473f28fc69458c92011802a11a847209281be1d54a4b04992311eae34e18fd2d227c447f0b987a9119cc0632a8cd23e4931a4988ed227292da3b2426b0f086e63138ee209a821695a896e9c9a4e6668a63e60fa5d6aa1810e3cc8e0622a818a25684de1c8846611f890223e88ee6b5447f8a89ebaac7a89e1724467085896e1c8895aaa18caa1198a4a3df847e87c9eba18f80421d44f7f23c88e26c14f4b23e88ee6d84a4b6da9b7a0ea8b0ea34447f32a879e11f83aa2c39bbd119da1e6e59bde23887e611948cb2328721105c612793426b313a63e25b983e9c9810e22a99a209a983e98fa7263f29202011802a11a84724d0933a06f87e6177426b0ca896e1079736a1e8f4a256817a105825609a8a493d2e91e231826a2b74ea77938ade0628c5b1c0811d2fac3aa29d9016a5049bb1b886d2672494b25286d21b79a45252d6361b0964d041cdde9b581051ecdb9668784b66d446e797a8c59119c3aa1e742c332d8c0e2d986e60c6894a1fa8f2e23e8bea42c90b693fa56626e8d6295c930a378aade11982c21ec4c5b0f0a59e3a9900e3164f3f3268faa1029a9a2f88bfa)) (q (ReplayFast.packedGroup 6 0x167eaee018827616788a20ea85d2187e44600b8fa6667a9ce39f8e763f18ed24c19376a1845d30ea88a2911a54eabb806209d8caa011896e5a8811e1b7818a29d90d642585d21e587ee201938210f45d323888e66b79ae21749751167c59e18786835a88cdd167e44600b8f4e66793f6167461f911a54e01196a204786de187868226588de567a4811a0c7ee5dc461f047aaee018827632a91c2471a5e64b68cc631582e631d97565e3979207389f90d8e5f2967aaee01882762a68cde252861e9538361187c04659e964e28395a90d8c94a337811eabb806209d804618782e62018cc643492da93f91c60d887ea26580ea2399b2d187c18a32a8046302976e5e888e60ea8bea37e85861e58fa243290d243588021fb861b3da919e48a914676c88462e2861a18782ea0b7873635686812a6c8da2a4eaee6124a732538ad5283c8e6201a8c51fac7ea5e849ff27f8a0d296cd965ac42bf13e99a9069c1a60af41a323681a1233ccaa2334a4b2fb8b41163c0661634a3f0958c3928eccaa45a4a0702f989927ad01201140633d68061271ce7e39d8e8600b8d3d270dde239d8e7e2bc802e72249bf35f8bcd20ec17220e437b14583791c4c5c61c449a719e8a59259cd9a28f48f714390ad077c15a07748cf3038b8d221cd8a8b3485b87f9f721aba2d91fae6c26ef47ab5e888ea5bf478f2b286ae4b944c736b87dd065d00a011410f065996d011c78e0118062131810d1e3eaee04346bbaad99260739971174c0ea2c18251131e5f209d44673998fb90d4c6d2376424f2da8c360cc824e2cd8cc2937a9be2928ef234f8e7a2a6899a3a742bf2d3a419093ccc23d48a05043c10e8828062011819a714410f01885d2a26824e40380621e386ba09384660d4896e11385d201182766619bda05188a23e790e626992da46888521608f16a35811e03ea12284ba152257810e1e492c640cab4a0af83ca7f381861db84c5093c6ba1e385d2011806209d9c5e6639be2329831605188ea22890e6216824e4b68afe0b58dfa350818670d8b0296d9c4d1e3c5d2018878ea2641530ea8152ade478f011806209d896e174a9223c5a8d6047878e40395263179be237687aa1fa87fe6e69a220d088861158a71221c71a12147ab239ab7a28e91c11e3c046018827625b85d23c5a8d6047a50ea48956e55a9bda376a3ca3f186323248456665828a121cb4e3f18486294a515044c8da04446bb0118062a488275174c04601883f341f82750f0c96e10f4377494811d0cfc9c22718af9090e2f689286a27de406397a8061043cebe3b74063018837630ca63e0fc8242329a79a26f980e0b5896e9c9983e0cf810e22a913240383c10fcc24243183f240394210fce79a26f83f1090e20a174896e113983ea48833e090a98e257a0f9174e79a26f940a0fc43770118062101896e9c9983e043819a22a997a6e19a0e23d87a90c1c8f644e42430c18ab1018e5ea01841f3ac5a1f5018c1f20118062975900e090a20a5548c4e2e99201090cba625b84560908376aae94c20fc437725b9bce0db83426d0a72629c424325b84561748ba63f6879223e824260388860b587ea0dd88a2256983e84488da047aa860628d4a265437730c8f0253b90c1090c8fa3c08ba66f395525f488a29c9983e6afaa86683818a27c80e6473909609083763f145d32e993524d683f10c4df7a1aba2f5018c1f2011831201843770708f3d018c06288290c617486ba0dda79a26faaba0f043774318ca69e689be0dda7260ea88a2238983e0478cd6aa187951aecca6431980e0b5967a56aa4b6434a4fe1aeaaba59945d3431980e0b59bde5af97e2aaf9c3203a8c22174aaba6e545d322883aa23887ea94d91d642c90b693f8c6246792da47288520f28996174a7266b340632f080610c4c0460c4878d213cdb22ff478f689806107cd03a07c80461e3884e4038887882a79a26f93920fc484f01181f22138886403a7268d44887403878e603a79a0b58efe3f6896eaae8f4a60f8306256a8d6943811ea71a40a8f2899647192da0f281861d5484f01181f20c4878f25b878e101836d1e3d00e1e39556554a9825f4478f40388fa9759bce2288f02a35983e0479a0e27c91c295c8bb26d046bb306a5350f0cefe30c94d243043773bf8c3253f90c10c1c7ea1ff99d907cc04640e83060188c323c18fca3bf980eaaf8fc666b82d60c48c9219a999653f957654e81860ea8c124bf8b0240b954a2fc81f10c1d03a0c143133ecaaf10c1d14e431819a55441af6f79b521619acd018c19a715404706ba5f201881ae25b80462d18305011c3760c48046967979e3e788a206b80625be83a65da86ba32d8caa2de8b6661288da047935646a90da4918ace2d44313018847e96783110ddc06201183c2663847e5f9406306b884e967888695a80461e381ae32a8b7a612889a2598376569979e5da8f9e2fa80610ddc1ae9128c029538b46011837659d9b026ee9bc61b488cd259d84a9128bda9538b46) (ReplayFast.packedGroup 5 0xca82fe6a4804616787ee0d8459f2538fbe3fd8f420ee919a1718b62ac089c612885dd05bc94e327896e0438ad20b1810e0119a8e171896e1c882b28a4843a0629eb228f839a6a4816e9a1443b59188f259742b31b086de59141af0548c6217440df0b0810e6d486c255f957622a85c60b180469679bde25981ae0ea82b220087ee6879b96037a9e65af8c0a32a818a2fa8a763e890ca434861a43542b3171810e96781ae2599bde6d4832aade81524718c624b68a765af841e05e85f507bdfd60bd8126a86832a4df90661c6ab1201581ee0ac42c327a82c10f0cb0a6f2412312581228b742c30b182c266790720439ace6d49bde25988a2043957e55d8046236a9e60f096be10780de83d880268743c332a804630288da0ea88a204386d20f083d61e790ca4348802467922a3598702125818216a85821c988450f0c8da0438046061aa8a71281ce0b68802a759a1d0b6e2e20b6a0f50b0c2c60f0841e04782c22628ce10b0c41e1c382c2263a0bd0f0d0720b183c2109d6a204743c30ca810e011896e6b39b522569b966f789661fb88a220488da0f08c9a1ec841aa0ea2110f0dace5af87028d543636e594c229c4123048a1690b1c04640289ea04397e204383c25bd8fa60e982c65d183625d98f4e291a9ce1b088fe925979a39897ca16196950f0c046402810e10e89ea109810e5f8810e4e483c1109c59e043804627a896e5f8aa56109894e5df97661b08bd5167c2c6047443b27a999e5f843630b1810e5d1977e5d996f622a86c20c142c7011900a043804640496a25f8410f011900aabb80620438362904827611f843a0d8a4121678cde0478362043a4120b1896e0f7a6662f88bda960811e19581a65e883de1ea896e258976e16c85861b0a23a09ca3b27d681da5f342c7011896e043836290483de0b187365e88f861b0976d1cdc2c65e1459f2368b5e5a88fce1c3a8d64e993a23eb8b5510ec8c62a4430701187ee0c1436397c810e0f7896e33d410f065836225b8b5e50b8cda2f78be21678826187859e209aaee0188362960843a09d8b5e3368be22f7942e011896e5bf810e0b988063ae88ce4829942289aa12612875a804459f0d88b5e3368be22f7942e25b859e967861f195a9e1167c36250ba59e65443630d8a59e97c873616783aa228aaee018861e09d459f1cd859eabb806209d896e1e58eba4d0843d1e5c96e4ca843d1cdc59eabb806209d8fa60119596577880625e8df259445d31b78795))))) (q (q (ReplayFast.packedGroup 2 0x1fb83aa0548c621e741af06b810e011896e1fb85d3530843d06be20a06b88aa0439aea6bf9b4223883aa32a85d106bc8aa16783aa23981ad167c10e25b94ee10f42ff043896e062935a10f416f03782c20b182fe05b456f28f81629b8856d0bfc94e3ef8c9e1718ff62f7896e0438ad2) (ReplayFast.packedGroup 1 0x37816e107ab8e10781ee0ca841e476810e0119a8e171817a03ea10905bc0de0b082c605b999e04382b222a80460bf81ae591965e59c843a)) (ReplayFast.packedGroup 0 0x7bce2a02d8d961a581af130aa4639b416f23888f26bf40df0b082c6)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,2003299473230416388),(4,30913940105),(5,20218437193225),(11,105667),(16,23124058253),(17,31490589),(20,95805),(24,65307165),(27,32126883463),(28,11442150190387240),(29,22279759104525),(32,20217631886863),(34,5480285985354817551),(36,4758337853920645636),(41,7504661596676),(47,55673428),(54,4439367835573112470),(55,5602986718149144),(62,22859012653),(65,2165427133384499209),(66,13766481484425),(67,59015709),(68,3501243962126574737),(70,27019784839),(71,88108),(72,917765533603727851988106),(74,15970754441873),(75,15698295365320),(82,2143214871364120891942),(84,1126424509892446149149),(87,8070164137727145),(91,7894094072544823),(94,6556135951777430),(95,53303467),(96,12942928595004),(99,4294052922707957263),(101,33325597),(102,28479629341),(103,2165429058742013455),(104,60122285),(105,74379),(107,1164148211437266816518),(119,1838984329988415503),(121,2347050187581398027406),(123,4440864526978569),(124,14181755332240),(126,25954172462),(131,2290930479854796317),(144,4294053208595132463),(146,16040145293457),(147,1173115201814379175946385),(151,14180006304390),(153,3363796834507744630824),(154,54564421),(157,17070924277789),(165,10984747300048920),(170,3753551300797995144),(171,7471891966931601),(172,7891207854514733),(173,1985002158779802126),(174,18226795024424),(175,1840990801943611913),(177,20418148888),(182,6625596686757902),(184,4582425770739182734),(187,24202294082065),(188,19598089140753),(192,6626366291210285),(193,2291114748952093),(196,4294051273442876967),(207,62490254),(211,66972735),(212,8953903022629393),(213,1749969175347739153),(215,8626020377965593),(216,4041817272023040054),(217,7048439703020041),(218,8777913554014856),(219,7895893694523446),(221,109100),(222,2003299475244469769),(230,14179335478925),(232,941938772593326706727),(239,49099411),(240,2346454016418969318417),(243,9998206727893516),(248,458919541874389015863820),(251,4475091802676767),(252,17556792453149),(253,7296521745024145),(257,127671),(260,6697835649908895),(261,3392346054689053221),(265,130604),(269,2290928621338243601),(271,34275947682),(273,970258356408856613380),(278,8953285926556359),(280,124599),(281,11760318273576465),(286,17554119163042),(287,5849887816217),(288,6697973893906491),(289,8599650122679441),(292,17072550654041),(297,25279158917),(298,153668442904564456800869825455236),(302,3838469593898505),(303,6944263693226124),(305,8424963736947862),(306,5299826029448941067),(313,10281332988987913),(334,15966584508457),(336,12116681627693),(347,3176597485577641613),(351,10492576661261834),(354,4758338403678032390),(355,20080191621641),(356,20493046666767),(357,12186470390404),(358,10492578540574247),(359,8984809607296029),(360,1967302972621474314),(361,4087236379032089),(362,6131522409279303765),(367,17273598334602),(370,6697148184820781),(372,4601566138417594422),(375,11704359481389),(380,14179201261190),(383,12942928582701),(391,8988945692572822),(392,2696762075660490394116),(394,2165429059816541711),(396,11703801372205),(399,5172423625082165801),(402,16452051345033),(403,17548748612767),(416,34242591261),(429,1015689508846934176782),(430,8739901728104975),(441,14320948306082),(452,6803524564310557),(458,5119507910001701913),(459,7586881547922321928),(460,4473985939682913308),(462,8634423258219682),(464,34274623118),(465,6731298269631625),(466,8952249487279656),(469,6696735056362541),(481,6020227425048747537),(482,14181890072719),(483,3912760448536079),(492,4583551050282745895),(496,5121197242919696922),(498,50680480),(499,8175715634696237),(500,49901219),(501,4903334301244078609),(516,128173),(518,2207742798383727534127),(523,4006810747158736009),(526,6803526741991049),(530,32935873173),(531,4439967002313991318),(534,2198555525935958877231),(537,8175715096754217),(538,2290823413427354137),(539,16042559109282),(542,7825388855981739),(545,3912969836582952),(546,4582211426487399440),(547,8736599026449436),(549,14596499411120),(555,6767585917749904),(556,7894098247971868),(558,7518029098194597402),(559,17480431529006),(560,15410240183324),(562,6768412567359632),(573,13690644608068105),(578,5660817687215626781),(584,2127673134846066202),(586,6768205724679711),(591,12942928594989),(596,17548479114305),(601,8952248663048767),(609,8952248679317567),(614,1173300048544921586585750),(615,4474125585991627800),(617,2001853407536631311),(620,32124522121),(622,7892857121956369),(623,8633459297042585),(624,34290920098),(625,17556010027170),(628,6697630292060296),(629,4957074903077),(632,39354390053),(633,3104116989732395657),(634,25461277),(636,5766898775895071273),(639,27164774025),(641,28476211228),(642,8246087341131836),(645,17142607594649),(646,51192462),(647,1737062235410834150415),(648,1985002155293291025),(650,17276422682786),(654,23376048437785),(655,23123008137),(656,10071468406488602),(658,34279879825),(659,4294052796022945837),(660,60661936),(661,28503525016),(662,12885122293981735),(663,43514104329),(667,25091881586725),(669,9998691795745297),(670,600638190020214928398),(671,25281779883),(689,13833189533841),(695,12942925922876),(696,25279157412),(698,62496963),(701,6238580965450381),(709,62496457),(710,4584395473057770520),(712,27835048590),(714,50691116),(716,25952075417),(718,59093137),(731,12942929122444),(732,65886379),(733,4583551327048089663),(735,12944271300237),(741,23380213643801),(743,10703685445507112),(744,896327513966534466572),(749,34273571393),(750,14385500985993),(752,130809),(761,2069391931958013218845),(763,98961),(775,25279154316),(777,16996433733777),(784,25682068111),(790,46486060),(793,3418322745441809),(794,34275946146),(795,28499591313),(798,17555458446986),(801,12944407090330),(803,8213652825002658),(808,9998210889430041),(823,23102519837),(825,2291985805262741009),(827,2198555242800705986090),(830,6803526735174281),(832,1570968566154383873036),(834,3842386738301449),(835,3912961640909321),(838,25953136288),(840,970258039749513322505),(845,14596498868876),(846,27968486544),(857,8952246253683240),(860,16040144767620),(864,4584398364663119912),(873,34273581227),(886,17488091841070),(896,17281662946454),(899,52789929),(900,12942121713709),(905,12845321620296708),(912,8953903049638440),(913,3392698029271178791),(937,1737044015405801159185),(939,8986266843046050),(942,2995146326817305),(944,12806291751487),(946,17279917068433),(947,1144975072032787807147140),(949,54626421),(953,785430348292074779144),(955,8777019928705186),(962,65383065),(966,13288140005535),(967,12186476158605),(973,1750498385116020253),(981,3392698452326504980),(984,31998164625),(985,5660818100069358106),(987,3392551656247022117),(1005,6361902446186609169),(1010,195),(1017,127532),(1019,54597707),(1023,34288009911),(1024,12942927009837),(1030,8953901445333588),(1032,128044),(1033,4265291904989721),(1034,603152198860711980064916630),(1039,7894587757640856),(1040,1737168738505951826449),(1041,1173118887321046627345),(1042,34273317031),(1048,34279858830),(1052,95788),(1053,10035866611492881),(1055,130773),(1056,66953411),(1057,9857678891561489),(1063,9858297366852113),(1064,12942121703469),(1065,8953903061237844),(1070,12942391724172),(1071,4439367835569164935),(1088,7224818159113),(1097,48883848741),(1101,1737170469836129591343),(1107,66974370),(1118,9291426235685385),(1121,1750215465683399185),(1124,66972834),(1146,34273574542),(1148,27019522705),(1149,2002345645007969798),(1150,16452050296461),(1153,12942391724192),(1155,4758656093816885766),(1156,8812474077639838),(1157,11703823129102),(1158,14319463251088),(1172,109229),(1180,20080732949013),(1197,26213949583),(1213,8844221666646692),(1216,8741766837915785),(1236,28491950096),(1237,5660817893910927901),(1251,3500503231391666820),(1259,14521590422153),(1302,2199835731973388825),(1401,50691245),(1430,95917),(1435,50682528),(1448,130733),(1453,20080727443981),(1472,16449637537418),(1540,5920878852594716),(1677,2143215012239865051183),(1679,13689750181400079),(1698,5378642594998538279),(1699,4041640382981767737),(1785,1903624281370101055505),(1948,7261744984563337),(1954,10351221367918095),(1984,185145),(2000,3392699552119151118),(2053,6909078241572869),(2153,8776879538801800),(2177,13449173369910831),(2240,8425038898352776),(2264,21244223109),(2288,4903334301642531340),(2304,600638190227451559449),(2369,10067203499766801),(2450,109249),(2455,19661701529105),(2505,127661),(2511,11565311006345),(2524,13766481745545),(2530,53310635),(2543,3418735867608593),(2561,7642507659797),(2580,3391496124143770120),(2584,16867739141282),(2603,2347246865332329594010),(2629,15691842407049),(2642,49366676),(2643,7048441742037636),(2646,17549419966128),(2651,10068163423646225),(2652,16860072462989),(2653,5921439236297348),(2655,29175148210),(2656,8774262013637265),(2658,29173310630),(2660,23380216818244),(2661,7825802244214951),(2662,10877042236038),(2663,10877042234505),(2664,3500503713500957828),(2665,16860071664265),(2668,4583551739885551135),(2670,7893819194637855),(2672,8952236575325727),(2673,7893141671674417),(2674,4583551040603061791),(2675,34291178679),(2679,2069644979685981978665),(2680,8988945692585118),(2681,8952244241743956),(2682,4169151857939541654),(2683,917783781660757139721348),(2686,11497396838026),(2690,6885977045511994415),(2691,5660997938939976221),(2692,2347174807600317938838),(2693,51454604),(2694,22724817541),(2697,4582421288110028319),(2700,54366735),(2702,62480529),(2704,2182315153505402393),(2705,188199),(2710,20080727443977),(2716,13217241003549),(2717,31180792461),(2720,8811376986633357),(2722,106124),(2725,8530729728574626),(2728,65398985),(2729,53056140),(2740,34290130107),(2741,13838560604808),(2742,33737496747),(2745,30914203275),(2747,115413),(2753,8178604278108836),(2755,31455794831),(2760,11016496293518),(2761,14175577119369),(2765,3746602165178009931815),(2767,20080190573060),(2772,2069753352429886537745),(2780,31316856463),(2781,6837678436326022),(2782,5766898775356103197),(2783,11759150042456590),(2784,595841864647958121852769412),(2791,22349963628584),(2794,32810025081),(2795,12942120654893),(2801,2165429058339360262),(2805,7048716754164361),(2809,5992344015088137),(2811,16655124866103),(2812,11839114382980)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e39f9e7e68d6a45943e7089848a43f915635a806602288620efc9928bd404737f8e0a37b818205a8262034885e9c581fe31e8b2e0118e3e3f3404711ca77e251804626a8d3e54993d90edce3a0e3407301c8a5d0e3c62e9ab436f41389cd0d8c07e273426f030826d0d7c22e19ea7a21bb91b29e7431f032855a0c7432336d8e3a2b9a7c292c8a463a240934798a5d01ac06a35380929b5a7d90c7c0860a1a8650b5c016a918a59022c226022426f09b813d0b1d5ae5b180ea60741d761681d662042b30ac8cea62388fa61c42b362098a6244987509ad59a5e980ee5c4424f0939b0e07181da5a0424f578995a0739919075c58607a41cb06895c607695b5068c1c60729861065c196620891e629419724188ea623417b194a8fa9e28aa505bcd46af141538d68aae2ad809e27b8d1618e41270d08179044cb6628e826a31f410f03ea121037e122105a045018c06257f80f259f406303a80e667d40473d1874e4de401b0378cde27a801a04483160378046201810e25b81260188fa63d3811e2918ff6237a6068f591c2ade949e10f406304480de0068046201834a043806225b900a047847e55d957e09da59e6f7a9b2051a3d63c591c226586be1b784865af411327a81520448046043896e502900a31a9989054c112011810e4049922967816d044c0de0068046201834a0438062404900a0478126918999e37689666f7ab7a04491c63e592da4338151049c046404810e25ba59e05b949e10f812505bc0de0478046404810e06581a205b88e66d841a30068046201810e25bab7a472a4fe174801a011834a018a5920fc4197037811e011900a404801a201834a04380626f79b960448eba3e5815309d8f163f1412704381966d441132398151037c9ea006834a01880de11f8111037c0de11888da068810e011940a402998a5178fa604941d3849869682641a327a80de918999e006834a0438046018900aa359bde3b48f16228812b0ea930609d4127271a9cd037c046404801a03781960ea88a20d2810e01881266e5907ea35835e09d412700680de0d280623ae81134948275037c01a01188060d2810e018901240280de3e988da957827611fa8d63b4a6566d8836264e40df011900a404810e5969bdd014c45681d401b27a8046402801a1a08046043801a0b188a26f783be22a9ace01496be55f957604a83a622680dea7081a268781261bfa2de12c811204380466e5a4561fb832298aa34d068db520ef8fb255f957625b88021b2870e07483321cf846206883f6a449c4aa2b81da12aa8b67d941d36e5a456248412b00688aa037810e0ed9989006c2b20db810e6d482b20b180520e3801a5af957e55d812a1b081d66b3412b043838e04a9c560118c0a01496be0b182b2006871aa7083a60cc80de25b81d23da9db20b58c269678962a84a2c21d7a2a1075c112236a9120ce41d38a3a86a8a4412b88282c5006c10e6878046200810e5af957e55e957655c83a60cc9b52a7086ca29e899607581d207691c247191ca712a3d64b6927a47f83e62ef8bc62f2831e04a8f760939c5632a83d20b582ea2e18ac60069c324878b1228d424f2cd806209382d60f2818696d412b3718dca04a9c310e3c2b2037810e662836f2ed82c50c1e2628c1868e88742b3014836e0e380de043896ea6e82b210ea59e25585d20b18fa601187ee0c1a2e21af88da3fd8ffa0478c267a7876e172443b04383a6011843a6a3a9ba6ba99da1b28a7a07081da4189b8110ec10e0c196a2a7142b3043965e0c182b2109438f0db80520b1810e01180625af9b96915a9ca1fb83228d3830643a91821ee84b21af8dda1ec86c2049a2de6b3436f01480de043998a57a8046037810e64e87ee3e9896e64888f20db838e255994a8b888da64185869cba24d0e3d922231838e1b083b75a899050e3c71a8a3436f011810e037993a64888f21fb896e63786ca12d904a0db8956652a1f21e9870e7a7a1e6641436f231a201014c10e014836e228859e6f7436f0e380520b1836e0ed833225443b703780520e382c6043896e08584520e989862589b52a799bde844a50632a88da439811e4b68a750dbc0de043896e08584520b189563b0a11288288da0db83060ac811d0dbc3a6043896e6d89aea0db9a5e9418caa4448a750e3c052037810e662810e037994a228940e502896e085845201199221b4838e3e9a9ce2068e7e39d8e92a18aba90e3d94a64888e625b993a25591b5014c052037810e25b821611482c60ed83be231aa1a882a0f60e38332962998a55d957e6d4a9c2071a1127c681226a48ea50e3c0461fb80de043896e08584520b19b866e5993a6ba8c0a0e981c61b49f1a8308f6a3dc820a76ca11e92582d615a838d0edc10e26e80de25b8216114804601883b6291998a3769a1ea7083a6071880229e43b725b9a8e82f88ca83d40df011900a037412312588da1c08662194816a12581221ef84ce96c877d0bfddd20869f69037c9ea03742c30ed8419) (ReplayFast.packedGroup 6 0x8b8f021ea47b311c8e3a3bb47ab385a54ea1787961b3879f61a88c261b479760a856fa05982d08bc8b60058d9e08b847215b93323d7422f07980163a388b6367818211a854e15989aa26d822e0ff868334e8f5d15bce8e0d485661cc82390d4e3ae1b441e70058e8e1a08e0a57d86820058d9ea4487960d48cbe3368bd22f68fce38d8c923ec8e8a28281e62bb854e12e849615b43530d4a8551b4c18238e8a091a0c79e60486d21b295ad196c18238e8a0a24c865908ec68208e422f1b8822e56d479f616981a1b395bd1e5d5d2575900a56f474715e89aa1d189b51dbdb1a4019b151d6cddaa10474f291a7c1093c24e7c6473f332ab811cdc10e047473318d8d2d1bfcdae3a246ef096810d1b8c66e7d586667d246c374885d6739468b087867a7a4466f19b8a1d1a0c23e08c9edd19cdd1e175800112ccd9e35d8e15079e7c238ea78a079422f12c9dfe08b9d4d196c57236dab05195cdd2784a75518ec08ea2a434718d8b7d02ac3461f74017005846a3aa8ea235d80aa379861b2c7802e3d745f7365863902aceaa2cf8b1e0058ea235d80aa8aca2b68a3861a17d8e163618daa87b863a3f3a64a324840118ece1ea258aaa17186368a9a2363568696394929e4aca44eacd9df21439f6a0429dd1186c0aa8a38eaa2d38b3e2d180163a88d761868e166668daa3f595f687b8766a15a2822b7879a11484561cc832a1f7461b2c785f5147d52655f9516402956d06bcd9606b44039148ab90cbe6da2f6a74102aceaa3a8801611a8b1e00b80aa35d8de63d740ab0058ea235d8eaa2d38b3e2c78b4614789b626a85f6a448fd63f38c8a3208c920cb8aba02aa64a27b432f1de8d763858daa237802e11a809aa25876606a8636080844aa4e80560cb899a0e18402607982660897ea31995ad080c1fa0ff820117dc02e17d451f3aa8b4e2d1851e18695f6a1586e23599829186ceaa2c7802e0058ea217dcd7611a8c8d174c05e03f45cb2f68bde370a3f516ec172a7e459f03181360df89b50eec3ba889867a7e7455b582960e401960514ce22a8858b867f8451f57495be40495cd139c4ceadc802e08c9e927b29e4e14189921e2847a360423b74f823a00144cf11f9d3e0879d4d12ec65a2db44aba149d3d11fc22608c9e2910ec13e0508c4e42f44031009dae105c502779440314183f314ca2010f9ca2e22143bf7709e0a76b86661ba915a454911a9139a890c9d8da57e99ca670a7be671431f7799f7a8bc84ba892420333b867219b9f9d011e262780a32212e9f95005c016011a18e080831e87b84f68a3420308080460988c1d0c7c2020328c1e02180467429d0e00584ee060816a11c813604f8c4a2c5802e015832620b4203011a18e0059dd2149a28d011c01601182020c7a15a0ecc502868431f1468f6d080cea213ba825011c0160119d9a14ca1a1011c016147851a7794017005804677482023aa85c63078bba060426309fa0c1080ceaa307804601ae2b28ad8e1e8638d5e2aa8e5229ba2a5011ceaa0058c1e2aa80468caa1c612a9e0a8c58d5e047848a275910e28492b2496a79e01a9f9e0efa326374808b3dca2f501acc1e2a881823a88b1e01a404730780160608046171808a2ee9d99022c5c6307818217e8bba78140473078aa22aa8016060816a04781b60119cc272fa1c2766a1b63878d5a394929e4aca4864578b9e86c887a0229f3a9f5a15a0c78ea1022c402a6740470058c1e2aa83e60478aa20608ea22c78b3e0c7806a022826235784ce011929e122a4869f59f8d01ac02e06d81ba05a847201aa712030810a080805637b8dfe0ec98f50f9de0677e8a6e13343bf2aa831e8c5a226122867a43f91560ef86e90eec67e1a29f490b5cd8a365a21d098df9a8c4a7d691f8489022e2167d2848a1a290fe45586ea264a20101ad3ae71d40473878e69005ceaa005a18e8aca2b63878d5ea96910e4ac8e49005cc1e2a88aaa0118016047808a12a826286fa1b601a9f39098c5fa105a32201aa311005cc1e2a88aaa17181b6005a326871a31628b89d5011cc1e2a8804604784aa02282627ce82267ce868a2d395b5098c11e1058c1e04785fa10e868a08995b5022c11e72e8182307816a09883ba72f808a0b5a1590eec11e72e8182307816a17e9d1e022a2220b5c2d62b08399022e92a8fba9fa0ee8aa5011cc1e2a88aaa060816a17181b6005a32a871a31635784e644390fe4ac91563948e1a022a22601183e67e7408b7499d2a11fa30e21e85c1011cc1e011ab71005c5c60608c1e05a83f27309cbe870a1b63878d5a394929e4aca48645780160228b9e8569f3a156a1b10fcc5c60608c1e05a806618890fa44390fe92192b245580160228b9e0fc84ce7479d22888a30a156e9fa21e84031008179133cd5e459406b28b806912cc23e0899f9112ae32a17ea1c50b5c11e06084aa8ca82d638685b912ac5fa8718e1e0b5447f26086761ba43f70fda15910ec28e84844177da85fa7e643f787b85fa88843f3)) (q (ReplayFast.packedGroup 6 0xde8ef63c085123dc89c61fa88a2006968d27fd5f63f58f021d649d72ea89b9254c452aeb494b9b28b7d1d2c16a1a6414b052816a18b869b3f3a3ae16f414b052845ba5c8fd50dee21a8ba85128c6414b2cb837a3a4845a1c2811e01c894a1a6814a57d8749052c70a047895202e8a9a2a889d501cca3e6a4814a29c809e01c474b0de8e96116870a0478a263a48ade9de8fcea438c8a3248a2a2ae8aae0e68dae36c809e25281be29ea73e1fb8e11116d5f60de8b361c88e963a48fd63be81aa06e8fce2be8fca3248fae311845a27f8ad63d788f21d2445b311a1a678784592cdc37a3a488f226e4abb3d78fce9dda7090dec37a1c7870a0478b363a68b1e2ae839a2174b370de870a3a78aea1c7a77a3f58fce22d8f5e3248dea2ab809e3c58d710decb2e0de498f6c5801a619437b26387222cd8e9a171a7b62cf8fd63be8efe69a837a021813e0508fca3f3803a03180ce3138c8a3eb90292cdc98e3a78e062be4b2f0a2870e481498f57d898d2c4e45e22d9999263c98e1d64afb3f38fd63bf8c9269a8aad2aece9e2cf8aaa1e7abd62ae4af329aa7712bbcdb6a0f84e200c8a468db4ae78b59ec2184a1992b7dcfe73042830a08086a5345e37fb9fda178a01917cc0d217c49d73d688f2af1469b27586992b5cd2a36b8e02031a9a204d4ad32a687163a78b1e2aa83e61e7894a28b852666f9a060739601275c9a2384468f770868e77d408b2a6879e2a88a2e29791ee4a58dd63778d8a02240732a689521e78aa23638a2e01c48f323c89d68bb84f686f4acf34484e1088ddfe74f82227534acb3dc86292b1d29e4a9a44e8fe88fa2b1a172898852e1224ac72b1858e8719df27ce4ac78c99df27e548fb23e9e090f9c0d2097437b05283e60dea3128c58d0e77e437b052848a35a910e4ac852a2b1a32228b83792b1c8e28d7a2692aeca9a2548aba0de8a2e7814abb4408a6f29b9d991e7c79e8c44a5b8c8a26217b9ee11a6c69a2964ab3391a2012a9c9b23a48525111c05e1114aa33518d528704a9b253a3212a4c9522529a3628d86923549dc208a8a3234847371c3828a1cd469b1a69f4a1a39f551a6c6a61a6a1e129ec14a156822a29cdd9a7818a6f1789dc1296df8a88486928954a3785ca15a1a49f39275c9d623c4a27196a31d283e2621a7a30514ade0678292be78043e7870a1c686f9d9a0f9a1b5149c52686f9d9a14fa1a1149ca0e149852a7804a1f66e99d240399c9283e2ee14b9de5282e32689886a27e549fb3208c8a669a82ea0c80ca04f8332299a9e927ae25686c85e28c249d714484fe86849bb3908d81265e3e68d88d1212b499313784da344801e12b498f217898b23981d331081d1260e3127b685ee89645af4b084da13785aeab48d129d744fb3628921052c4fa052497b8c986ae7e549677e69e2a1849f39233e1b28c286127b548c323088ce184a32a1ab9f99255cc420374953100a221253e1be178a26113ec4fa13f8516766437b8caa322870a266781a2223548379252df9a251df3a1789f55248cd5214ba70e16348fb7709df275344fb86f9e0213ea21d074c1d281d48e723e88e6889868e89a48fb895a30e1a5a211042c10a2c9ab2523ce21e856852a88048e71aa869e87848e33878e4e4af8d5e86f48cf87186ae7ce48cb7a4861285648c37ba86ae78a465f19790b922ae1ba1849edd228de920889f49221e37236aa8327e69e0602c8aca08a91f5218e21a76b822a7d2485f217a22687886a27d2485f217818e1a59f9d217e26a1ab9f551e7e1b6178a259196e25e178a1b9100e15a178a1e1012cfaa22d8e31005c04a1968016012a54e3f38c923a3a4f622542ffa4498f5012cbaa01241e70bf9eb5068e2ae144a28d012d5f621784020799d0a74380161e78fd62fba85e0689eb612e8e3a0128eb22c78e8a36b8db21eda3ae0d185c29f0a5a600c80227da8b9a0868bfe774a0c20df8139012c01638e8fd635f822e3678049068cfd635f8bee079a2b208b801602687323f2a23638888628ab8eb23518b1e06881be3d78aaa1718db6394a2a644d92a6ac9a40e2979dd1068e23600c81627da91361a681a20738db613aa2a224e97fd218cfd635f8d9e3d7485f0d48015100d5f61fa41e710081e6196cb463ac44033f58f0219643478eb86d29e28346100482f619880361b900e616465b57d87ea2fba85e1e7865a1b38795196c7ea0798fd6005880235f865a9a648031e787ea2fb81e6005880212e881a36d8e821b8ab2615e481b3f2822e3d7431f0118f720c748031fa80160d48fce9b28496ab647ef0e1837e2ff404b3f3a6ca19a804a17047eba1586cb1b2901240398d11b2d8ca40298cd08bc46a11c8181079c1e6005822e2ea8bee22d8d9e385a54e1ea95f61b247bb60a981a40498251b2c7961b2a8551ead86a6169012619422f22d8016367822e060846a0aacfce3f2866908bc0163a381e608b85661cca3ae0aa422f00581e630781b634b41e7079a55622d80163678fd6) (ReplayFast.packedGroup 6 0x95400700181ae0098d7601d814a08b80160068eaa058820226a89b608e8b1e1e2423b11f83ba57e420350e89ba57f8b123ab84e5058c14a06b802601da89618d81d226a89b6080844a237809a0528eaa01d822e3f5a9123f28f161de8766a4e8bf605880562c7878aa4c41630588a9e1b88325001c1ae009807605280160069e06779825a3a3800609884aa08e95fe156835e26a89b63a1878a75342633678e8e35d822ea2586360989dc226a866607e8681096de06782867e3658e1e09684ba12a86ea0e891521e487a21e6925677d9dde39b88723f688bd096e89617186360ef41af06b8026096814a35d807608b8bee098c9ba3f58ef6271425b052aa3906bc14a774802601d822e06b8e8e09689aa26d82723a3a2aa3679dd2a25863609883fe4ad8ab9098df6a44d822a57e425b367822e005801a50e89ba3f58e76a1841af8a380b68aca2b63aa8e1e068a2a201f89b60969eb62c7878a7da821a1ab855a3f681ad096cb3e17d425722d82a9068ce1e3f786aa06b40cf2fb807d009c14a01d802601f89aa26d814a01d807e0608c1e08b80160068bee033894a06e8c1d03fd10e4ac8e5d033c8b605a8fce3f281be3d78a2a01285c6361878a0ee86ea456911a1309e8a02d9d4d009c182307822e774a28e01f89aa26d8fd68aca18e357806602d816a005801a35b80260338216096828e2868a523aa8e1638e9702284aa969dfa28203f8eb6209905240c92a9033cd5e05a81be1718d0a33f8e1e0afa2b61e697028a040270198026025a0060d6848e43e910623d91968a0880e3b18872afb407f57d89b901dc0ce01d807e0688b4e2ea814a12f41a309fa075033c14a01fa1ee0fc9dad01fc4f601d814a005801a0e4807e14285028bba1a28bca87a0688baa03341a3171821618d825689286e27dea82a16440cf12f829a83d407f2ea826212f829a83040770ec80760689dae0239cd2733814a87ba22208ba20214da21e35da87a171807e3d68e06050813e10e8f0a00f8f7a93ea79288a8e1a3558e4e4a992ce20d8eea3af85321d8a1fd01fcfd605283b201d81a276ba20287b8536887807e023859e1de80cd0b4c1420e18999033dfe21d9a87a171a1ee888822e005a9123c582d202fa7920baa21635680ce12e9e9220e9f4a397814e0878e25033c5c602386363f2a1e28d7929e91385924e39f4901fc07e11e9fe101fe87a1718d76052a22203386360c1a1e22948e224c08e168858a1201f40cf35d808e7349cce05284be29a814204f999a81d80ce1fb41a305280760fca1ed01dc3b2052836201d8416068850a140808e26d9d16746a2ee381814210e8f0a0e08f7a02fa792803a2fa2e1a2e5068dd0a743841602389b68a385128ab8e06050843a3c283823de80be9e4a2b901dc3620ec814a13d81a213c850a140a2ee12e808e1678d76a1e85c6a07801600689aa26d9eca8bc9d1620e9f7a19e821e07e86f2112915a0e1a40e2668a1229880768b941a30d884f605283b2068850a140a2ee052808e167a89635d85c618da81e26a89b68bc9d16892866638881fa11283860e08da2266a00e4c08a128b9807f356807e0db8e51068c1a28aca89618da23638885c635d808e26da28e12c8a524c08e168a98a123568e524a792a6913a40e4ae89ce7da807ea5d838280144f705284150d8cbaa0ec814a105836212f84f614285028bb808e35da87a29aa81e050813e66680ce74587ee83d44f710584f312f81a27429d0e0238d7629a814204f999a03387ee83044bf2948eb24c08abd0d8c14a0ec84160d884be14285028bb8307a2586360c189fd12fc362105a2b28a384b3144a2ae3a38a6a17da2b50d8c4162948eaa3ac930212ca89628485c618d84be140a24a8bca2e63888d5a83d8e5211583824a9a00e903836112fceb2a2586361718a128aca2a688d8d5a3888e524a9a40e273807e801847b1de8fd5105c47a141841511eddd2143a28d0ecc14a0eca1ee856851a88043b305283920eca18d0e4c4f613ca28d0dec0b617443070238e8e29a826e21741771aa86a6293a80e259414b05d870a0528fce8eba512ab684bd05dc1763f583061898d7e12b80221a6430757d89d605282723a688f109ccb823f34177052865e05d870e0c189d6047846a3f58d7e2708ef61ee89c600699ba2178272aeb430705d870e047814a1978fd6a448d7e1d98f02a458c860c195f61d687ea161801aa2e4307878a24a1439dc105dc176074d5f627541770de814a197846a3f5a91227f8d7e1de81d2023a9760308766a4e813e3bd8176271a45e1e98c4251841773128f02197846a147805605d873a082832a0e48c422398e962ad41d3052865e3f58d7e27f837a11a868e0748e923a5908211e8306228cc4281d41d307487a51a3c14a3f589fe0de88a23a48e963c087ea00683067a49dae8868236145d68e5a490065a243072628c421a385160c1498b847851676048a327f898a0dec14a197846a3f58d7e27f885e3a48e9668d8ab2))) (q (q (ReplayFast.packedGroup 6 0x1c6811e03f8072887a22213b8402878855e0269dae8809a923dc9f4a04384560d282d20638e96886886228c810501cc0061c6807102ac6429b8407303f80061c0807202a80c28c880f68eba92903ddee67479d221c0817e1c59f9a03d855e781821a0a586ae1a9a32a8c2887a7a740f71c084ee07ba2f1030c0061c080aa01c80fe13b80f6a03a3ee38680c215781720688d8e351816e02d8226310a0f5068c0b68c981a28c18177310a11d05ce3ee3869e027798d8e351816f3dc8655058c26277d40c3a03811e13b87ce293816e2a88d8e047a80e293a3ee386817213b80c208f82063dc8ac237492864958e7205d816103dc0aa01c80061c5870203f84ee096855e0ae8e967a7822202d82360a582de3638d460ba8f7237492864a5a486417a7d21e8879a0bf805e0de8a3203d834a115a1190bfdec221c9ed50badeca111a2e90b7df968bb86a68c1a11e21c84528b4864e8e4879a59796564039665088de027539de60888d8e35180ba3dc829637486a64a19df69218872923879a77742bb00180fe01c80aa096855e1c584ee0ae82de25e8d8e35183123dc8dd24a1a4869f4879a72188590b7c33e11c82960a38fd6115845235f877a0ca839646b85ca1d642bb7809d4e7799e0a35180ba3dc86aeaf1425b1c0811e13b87ce08f81ef047896602e8aa23638f72af18dd205d88c24a188ce7a7a48621ca48e1e68ae502ac0720018702047871603f84ee1978a5a15780aa8999e067b9a2f202d8f7207ba32a3a5a31e28c82ba48341ef1a581ee0a58fda062882d02ac0aa01c80061c0811e03f8a5a363865e15784ee3518202374928692181de9f4807a1e8a766310abad01ec07a7b241df74f85ee77040ab0018702047871601c89520f780fe2968d8e197855e13b80aa8999f9a7819ee608681dd080cf729d3807b17ba24901cc0061c0874a001870204780fe01e8f1e01c407b001871603f84ee02aa3228999f9a36380ba1a4a3de0a5912249691be25ca32e0808e968c7822a781a9a62a88079080e3223638e9e8ca8aaa38a8e6e8c48fda353820102ac0061c0811e1c580fe13b82de3a582ea15780aa02d810e115834a0b49a362ac8d8e3518f7237492864a5a486417a48e1e6825a28c8106162822a7dc87627bf40ab7809dc275380aa77942eb1c0811e1c584ee2a689461968d4601e8a6e2a4822a0a5407b02e8d8e1c0811e1c584ee0c08f72af18dd228d928a43f8e121158382178807aacf42df001871603f885e0b4d5f66688759080ebc63d6875903fc00603f820211c8e9a3a48dee2ba8ab9080c562888840231640ff00180fe31641e3086814e11584520d283de078917903fc0061c685c6001856203f865e11c82027b9856a78182d28fb817e3458d1e34c9d1e74882fd0b4c562259821a1c585623a48e0a23087aa006963903fc006316820203f82bf0a2a12103fc5c60018e9a3a480fd080c20200141e3078907a414429b0d284550a5d63a00695b50a3de4e0869f1908dc2367b7821a7e4423708d822a78a42633109d81096df921a4a25d08fe1a21849ec908eca720ed9e09089e2f6068a2e1080c56a15884ee1c687023a68e9204780fe22a8a4e387878e259816f05280b6068816325588cd052dd9a1849d3d03fcaea37ba77a2ae40c7031a38d001cbaa00140771b89135001d5f605280063a8807600589ba3f58bee15689aa0d4877a26d8f1608080bea0280fe1cc81621a29f967bf9f4a7e69f7a3638d460b98f723749f020a541638aca1ee8aba28e8019f6a7ad845e3638d463dc82ea0b780ba0538dd2511a69103fc6e2033e2b287ba2ae8a39f6a88d80ab3518ac9001c162001814a3aa8a6a2c480060528eaa29a807608b89ba2fb8fd622d8af20508e1666680ce349808e1d9a53e26a80aa108a3ae25a40cf22d8bee30780863f3859e9ed8c8a0b489b5001cbaa001407f25089a9011c6e282682028954007001814a3ac8b4e0018076052807e0119dae88780ce5828f7288040cf87b822681d9f4a9c7878a26a404701d807e95580ce052807600180fe01f855a08e80b608989b626a816e01182027e6416f08084cd011cfd635fa89218d8202011831e1b8816d08ec0fe01f9e067808d4626d89aa7798f720679d4e080e71e1e240cf0528076033807e06089aa57686d103fc0163f5807e8ac9dd28ab8d4603fa5561dea0061568d8e02d89b68a38f720d69a1a374abc668897223299296108905e638823a16240ff8ac8d463078182863894a17180fe16340cf001814a3a840072ea814a01d800676ba1ee0808e8e886823e3678e8e08b80ce4cf8ab9080cbaa0808bee001a2260528eaa888a1ee76b8076005801a3f5825a1dea2027f8835a098855a563a45e2c48bfa8e7426338782327a48aaaa25a21617186363569e0e878425b88883f6343a159080c14a01d822e005801a080807601f40072ea800508ec3a6411420337d8de650e8f5d001c00601d80cd06be45e26e40070018163367814a009c22e) (ReplayFast.packedGroup 6 0x14c0520af8052001805e1718642870808613b855615486fa8c8a2f2781858e3dc8066442910e417925a02a810647e9f9a02c8a2e2aaa31102cc0b2040834a115a121041e3228c78a3237740ab8c884fa8ca4087014805e899864287085c600180863a48db626c8e961eba3221389e068c79f9a02b858e019852e28c822aa1b40871c2864287085c67479d22001a32a021a3223a78d8a0229e066698282024e832a0b83322998d05022c52e2488f5a26e81ae3d39049021ce9a221a31d017c076001808636d84e21518716017408701480860478006022871602a8091022c05202180060588089024c7163a78b3e0a08ad2781405f014a1c2021a32204780060228e6226c8e9608ea31e14b8a320c08f72017a1221e78456027834a165810608a9f99022c11e3a78aaa1c884ee154808a7814087001846e36a8e9a024405300180520458085058c546116414f0cc8dbe36e81333808fcd045c7161c7870a02a811636d807613840ab02aa89200c8acd045c7163a78b3e0a0870a047871e2b48a6d033cd163d74087001808636d846e3a580ce8f9870202440cf1cd80863a5800626c805203384ee1518702047894e29b89460c0865a28c822a3dc81060a68e11033c0863a5800636d846e138803e2ae409b770809a782408701480063a7808613b854615487020478aaa0228a71021c0523a780060218b1e0f9409b1a78161021c0523a78292001809a19080ce02189fa3f340cf3a795f603340ff00184da1388f5291740cf17180ce2aa8b3e03f81168c9a26a8c58d463888ac6394411738781321a89f960459f3904ce172898811714b8d0903fc296287882e03b801a6c240f71498a1d033c8fa782914202dd2b2238409b0148e9e0a4872101dc01eafc407311b886d01ac00636a846e09540533a48027001a3723a68daa11b833e2ae40072ea8005003c1b60474007003a222014a1ee005801a00184ee009806a12e9e9218180728878d4601da20220e8f727d2a81a45691560e7927e09940770038006014806a15e8073888a1ee7a48606307801600684ee1599dae08c80cd01ac026003a2220148016006800613b809a01a8eb20a18572020807287ba1e21759f4a01d87c61644027014800e87b80160068006026802612e8c1e7a485668878eb23a8a2021928f727d2821e2d3968d009c18602680e2003a222014a1ee005801a00184ee009a21e3ac8d462bf828603d80b6880a1e23dc85d6388968e705a07611581326fc82ee49d909a091866e91940cf1bd915649f804502dc16a18d8699011ce5633c8e5d003c0462fb80b60148eb200384ba3a88c1e01180ce02389b62c7802e2cf822e3f5a6ca3f383463c3866a8db8c8a3208db236b80321fb8139033c0b605340bb13381e502dc00637b80520038c1e35d881901ac0520018566060816a02189b609f81be159a9123f3965a3228c8205e400f01180520268cfa0268052001806a3ac857200386362ee400f0118052001809a005801a01a857213b80b617181aa1d1800d02dc0523ac8b1e00b8b3e26d8ea2021822e0478a3e9b880ce01d803205986721b0813aaa08e360df80b6344816d02dc05226a8ea23fa81fa01489aa3a8822e3f5a6ca0aa8766131896901ac0860118052005801a00184ee159818226d89aa05a883a06f85c602d8e8e2aa806a0ee81fa1ba844a45683828fea0161889f3a269a1c502dc18208b8eaa5c086d221d893634e844a0458382a7b409b01480060098579020c16a18da6e1011c0820118b4e09c4083014804630784ba08b801600184ee0208eb23a88afe38e809a19280b694e8ed235f8b1e00ba4fa3e3a59a30c845683080fe02e821e7c640bb006968a56693520b98f9102dcea212e8eb21928e62005801a2cf8b1e02d80ba03f821e7e59f7a3dc9c166fc82b670040ff7b89ee678aa74e351819d02ed68a5a3900657d969102de2b28a3a2ae7da8d463dc80ba5a3abc60739c01026c05203f808300180520118dfe37b822e1868271011c04606d804601480823ac828605340831d2800637f8dee0478046014822e1bb8081024e90e2ae40832868f5d011c052005801a00184ee00980f602685c618d804600380739c7ab25003c07603386ea4569152446a44e01c9a3e7e69f96a118d8e00384c101ce2620209f55011ceb2005801a01c8aaa02480b619d866601140b702d86ea4569156446927e4a684c29e7a321024e2b288da2ae8a98d463888091026c02603d809a01481be6a4816a01d82d105be8623f5414f01480ff15e800503dc05215c8005030c01600686d21d0824d01cddd27819dc219986ea4569152455911a913927ea11800e9e784c1009c00637b8026014c0061c58051017ca2eae78a5d014c07288880fe8878d4600184ee1c6870204780c22329e9215785ee76ba2028788f72014805e7d2a80e88982d63749292465882225f88a2884405f017814e086917a415905a41a9196208801a06440530d28051030c0061c0874a0018702)) (q (ReplayFast.packedGroup 6 0x2c1a59e62288da047815261a81ce161806b7729e727d74053006a44a2f780524dc900a46496e1014c01a9128bde01a932e464805101ac806967801a9128bde953809a028806a4f29191028d3c6464409b201a59e953805a402801a62e806b2c188da03aa44a30a8b46953811e05486de01a8ab62ab818627282521cb909101aca9677aa5de01a405b0068059024d00a5b8408f3e78851022d66a00695b9021d95600697f901ed67e00695c101cdc1e21a9bad01bc91e2469919017c05e9f89b75017c92a017406b34d85dd019c3160e98caa0b9a4aa664405f9d8993100fc03e947405b40298b1014c01a40295d500fd0d2437922a044403309d8a0500bc02e03980ee5f0402f5a680f2569402700686c9008dbf64019bf1005c0164f5401f705801a63240170069511004c336ac8400b145801a1fa40070048bee001801e36d8012002846e017802626a801612e802212682a9008ca8624c9e9d005c00a0058012001801e3ac8db611b8032a568b1e00b802100cc05e020800a00180260078db611b84ea00f80760578f5d009c00a0058eb2001801e36d84e22c7803e137801211ba95a008401701780061538d760078e8e36d8012002846e26aa83e24e8681004c00a0048eb22d3801e00c8e8600280123ac800636d801600680260c8805247a874201b84e9009c01e00c8e86009800a0048eb20018db6005801a06084ba47e805247a84ea125807500cc03200280126a0403300280123ac8006007805a0c8802636d8016006805e152808202e934e00c405f007800a0d4405b001800a007818236d846e3f58d7e0aa4027001801e36d846e0098e8639d802e05b4053114824d00cc7b21454027002800600780123ac8db611b84e200f8b1e008c0ce3a24013001801e00280261538c1e0608d2e06d801e0098e0a008800a001854e06086d200487423a1845203040230018db611b8021009c006a08803e0078db601c4023147886d007c00a01a8ea1004c74e92c400b0088006004a3461c0871a1c5811e00283b62a1a80e7a7a39200c400b0088006154855613b80128d1801e870a3228bc9e068ca80662a88009007c00600885563a7871a004801e2c785f1007c00600480221c0801e3698792155811e1c5871a15484ee8d1833e0148a4e1f3823e0528d463628f723749292465805a71b8025016c7ea006968e207829a0a34053001801200884d211b80ce0e3403311480dd007c0221c08012001803200784e900cc01200180221c0805d009c456037402300c8006004a34600883b62a98db626c8aee9f187ae3a580867b984e27818ac21c29f9a9ea870e02b80d60168c960788409008c02202380221c38051008c0221c28079008c0328ca8006004a3468709d1e748872217180268c88e9e362808a7818092032a83221f8dbe36e805a0d0809a036802229985c205087ee8cf405b114a12100cc006004a34601e870a00c8aa636d8aee26e84e200f87b100cc07a01680a200480a631e803203f40a703880121c28026001a346149a72626e40a300480068eb92c1016c01201e870a1c38026001809201685ba8f98d1e918ab0d016c07a004862e00985c6001a346016a832028405b01e870a1c3801200980923a785c6001a3463478dbe36e84d602a809a008805a170a392114a0468498e1e029409b04f8136299809902ac07a004862e00985c6001a346028dd3e7669e0a02880b644340a30048026001a34614996b5024c006004a346a0ea82e13685ae71e9e0a71d9d4e035a99603d86b277d82e21158c4e14989b9023cb4e3a7408736daae660e407b0018012017801e138405f347a3ae16d40530048006a08801f00c8699004c006014865e151807a007870e1c280120018052197a266021a3227479d221518e9e0179e06074853e8bc405f032863a023809204f401f001805219785460178db6007405f0478052001865e151a40a260801289980868c8a32a3a7805e1c7829e2d6827a7819f9a28b86a26c2801a617405f00180521978546264801289980863a7a32a047a40a260a3227b987220178ffe7818a2e0289f9a034a3e62658d1224e84ae9d980221a78fde0818b266cb40a31a8821a2cf963d021c5463a48e9a8caa31ea2c85c6221407b36d84e200f8e96001846e2ae40130018012014865e1518db6138803e11b8fd635f8f5d004c0120018052197870e047a8b23a782a20434013001807a014865e1518026004870a02181c203881d227f80a214fa2f6892869e21982da11440a38c98176283408707489fe282853e09040130018052197854602180ca18e808e04f8c4a004814ea0b409b0cc8131021c07a17180260149e0274f9dc20558086770852a4a7a44e026a845021de0a23e91424ac92bd01ec0520478006197802601781de2968546021899201e801f138801e51784ad01ec79225b811e197a40a2608a2e3518d1236184ae0288f5601e82020d688167c08dcd021c05200188ae197405f11ba91aa458d12345816d) (ReplayFast.packedGroup 6 0x5a8632a10408723488da07a88c62268f021018fc6257805e0288f9684b90e622e80f900fc3aa32981ea32b95e25bb996a4618f9e2bf8b0e00f8086276819901bc3aa02e88d223681ea23181a601b8a4a970843e03585b21dc803a4fe94965418e62084858624581da7cd9f6217e86b501bc06e03aa20a0668fca0ea80ba32988d223681ea231803222680de03f80f606183d6432a3d64678c2e6dda8422588586245a66e21181c20768726043a5be2c840f72d388da23188d26658b8203da35a3f1875e1dc9e7621089621d540ff0ea8ca63e7891e03d81860f590ca46793561d640f72d98b4e32b99962e0aa162a28fc6272924a3b4922aa6440eb8828f026689c723b28fc5037c0ba23493fa65a900665980db313920101bc8c6234806e3f68bc203680734e2843d01bc06e02e88c62348072432a3d6028840603780da5ee40df234900603f97b5028cc2e01780e901ccb4e32988d222680725ee80de4018f025ed406f2d380ba23488da07a96ee01c90ca434919e48a80a20668f1641f8fc665a8f96646806e4d540eb43c977502ec0ea03d80ba23188d2535803200a810102ec8c603d88d203a94d600c80ba04040f703a83aa03d811266788d223681ea231a5c210f875e1dc846e11ca77a4d294b25259e76177818a1618d01044e20a23488da07a8032226819a00a800a062a8d22c28b0e008810e8dda382693aa89043dc064019c0100acfca88288da3138f0266892023f18e0637d802a9de89ee94440f703a841e47ca20a23488da07a88c600c8fca2d3815218c949610fa982a1040eb23488c603a94d610f80ea23488c603d808a00c978a3069bb2a2e983e10199e66d684366bd40f723488c603a94d600c80f6040c43ea2e40f723488c603a94da53580ef3c08b4e0698fc63268b823ea81b26a682fa2bd9a8103ac0ea03d80ee040810723688d22268106970907e3b48129041cca607a969229d91862c390d22bf9bf648a80a22769c11040c0ee03d80ea036cb4e01c90d248a80a2036907e06640db2d38fca23488da07a88c600c95227048f161218fc62e0aadaa10828a18c40730ea8ca622683d601c81863c580d903bc0f603a889a03b90ca4678f0223488da07aa5c21018fc66c79b763e5890903dc0ea32988d223681ea4018f9e03d80fe5a3810229d40ff3e790063f680fd040d0ca467aa0e6c640ff234951a00c851e0ea8ca623681ea32b88c62268b4e069803e4068f163f184862e085be0a286326c640f703a8fda32988d223681ea22680f603b90d24b6a4fe498a42603f983e234803258e8a1e42784066b640ff2bf8f0223188d23f294961018fc62568b823ea81b26a6aa7648940ef0ea8ca603b40f73e783aa329aa0e46a90da03bc3d2991807103ac8d2231938a03a843e5ee40eb32988d223681ea22690065ed8f0203a959a29d92da49882eeaa897a503acf9e32980de432919ea839759037c3aa0f5818649b40db2e08fc5035cfa648487a5034cf9e95283ae43991a23d940cf4f6801a54540cb602801a65a40c3565978e030a74a4b240c35c395961f5978d02ed4d6536a98102dc41282740b3a4a82c216c40af23b806d02ad00656940a723a863e935409323a86d61ffa40101cc19a0ea872901ae08ea27a8a215040670628b0aa34405b0bc8a75014c0520b180ee5b540530d280e60b1403397c80529608b3a1108c3e00c805a5b7801a5ed405b00c80522ce8bde9608442016801a4e291920148b4a93d8b3a30f805a09d8b6600ca582110a54e10b8c02231801a5e996ee5ee80669518fc604b875e5ea89f601a820e5dd406b258a97d019cc922e0824aa9d405b014a5821108b3a2f780324dc919202496d100cc0522ce8c3e2d2a4f600c80a62ce8c3e2f7a58210b844222688da231811e016801a32a82e665980720d3912d016cb3a30f8be22f7a58210b8442628988a601814643991a2016861e634405b960842e2ce8c3e60183ae11098a23e78f6661a40330148b3a30f8be22f7a58210b84422d2a4f6231803209d861e231a582110842e226805a01985a5016ccaa0068b4a651996a0ea8cb63e7803d00cc052231a5821108b3a30f8be22f7842e2d2a4f601680322d9861e960842e11097f60c58cba95398926208b3a300819662990f23c88f9e43a90f648d932227d8fe201a9895016cb3a2f88bde960842e1108b4a93da54e02a861e016900a4fa93e6623aa4260b871a1b9889502acb3a2f7a58210b93aa402919260240a709d98c101ace620cb405397a8051019cf6a0194053234a54e9128b4615d8bda30a921a0148a8e8ddaa8a8ec889602781f619181bd014cb469128c2a2f7a54e226805200c806a96780a64e2959a5ed97a65ea978a46497ba0269759029c2e6028922e4378ca20f283aa0619b9e6e88abe272966a27d80ea2c18ee5028ca3a2e589ca3b5406b62496d256f989603a8b0696788da054985a07581ce01a409b3c88ce5014cb469128c2a953801a01498ae57496de62d80ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3ed92c9037ccce00b842259b80dd03ec88a59d40c39f2964d016ccce008966e001811e01688a603040f71fd99f103bcf3a75440e32cc802d037c02a04740ab2ca802b234802901fcf2e249aa0900bc02e01f96a2333801a0088ca69c980aa306a8d63b48f1609d82e62e48f9248b8afe437a3ae3f3a8ba2e083aa97f40d306d827101fc0b601f40ab5ed90065ee407f008a3ae006802e07a802233380a20018057229a8b900bc02e1c5805612595e624d805d015c02200b871601f8cce2fb983e26a893607e805602a80d2047818a1b1802a03b8e0e6ef40d30088cce016800502ac02260f8bee02a80d24018bee69ea73a1b180ee3839bb9034ccce00a811d02ac02202a80c3401967502accce401802a58c40573338056038974d015c99e333900600a974900bc0c21c2802e9558bee9c9a8d600f8ed23c580be035805632982e62e580de48b8bae96499e24c99665015c70a035a7262fb972656a976e5f997861b384b61fda1e900bc0c200b8936579402f030a8d63c580be2d98ed21c2803e9c980563298cae00b82e62e590063e4922248b8afe2eb90de03483aa3e783ce49081863fb402f030870a00f95e607ea7260158fda33280aa9c98ccea358f163bd8fda00890062c6939a4e7972212d86ce00b80eb3f387b63ebaa9500bc142314802e71aa99676940d7a0fa8863a8405701580c3967811e3338022035871e030900603a86be955802a53f967a67c818a03b880a6ef8712268a64a03d8fd602f830e9db40f71c78fce01a8b3ea448b82106807609740eb047a556038c02a5e840d70308c160088cce03580e2047807e2fb8f1a26a88de07e802a6da967a67c831a1fe8f2612da73242140e304780229558bee3c697a25c995aa5e188a641040d740180c304780d603089420088cce9b380e1030c11e0308c1a035893a07e802233380ea00188a69b380f503ac0223338bee9b3802a59d40c304780223298cce2fb8006229979e71c80c1035c0d6047802233380a295580e300188a66f840d79d180e203580ea0478c1a0088cce9b380062299b0203dd9ee10d9b65035e74603887d203a811e0088cce00188a602899ee6c080d601a9bc503bc2ee9d2a3c103ac71e03a811e0088cce00a40eb9b39675038c022333800604788a69b3979d037da226d59b9a5b087f212d831a1b380e669b901e7698afe2c29c36713a382786a975035ce6628840d3034967502ac0aa56a40d36d9909e67b40cf0a1810901ac06a3f340bb008a7f102dc02257d40a70088a55028c0222ea409f1548281024c022517408f00c9849022c0221e04087008877d01cc022a52406f00885a901acfca28a406700884a5017c0224bd8811016d67a2299635015c42a1c1403f0088f1900ac8a6001402300c802223188d2005843e00c80222318056234989e236805a00f802a1b2403f263988662798ce23b984e5b68456034803e600405b23480320088056627805a5b680ea1b2405b00c8022231805662188da61388d26278016033889a1b2983e03b98260249801015c8d2236801a07a802200c80568829c0a32a88c66ea805a5a28a76432919e0ea8016226898e161805e246808d016c1a623688c616c88d2006802200c80568829c0a32a8b662319baa23681ea005889a263858618c841e6588cba245805a017c43e706405b0ea8f9e02391aa43687c2491405700c802223488c6005843e00c8022234898e00697b22319baa23681ea00580ce7068f9e246aa0e51691a2658931200f845603b9c163c88fe28818e623d89bfd00fc58602d86320498959008c056008801a40493de23488c610f803d015cbc200fc8da0478022403801a23188d200c889a1b293e64fa988e3c0983e60b803e0ac987e27c87e602991ca474980a93fa4be01596e28829c72a6098c662ca6825754057306831a421837257580e203c98b266d8e062d6836900fc022006803210186c9008c02223493be231843e234802200f8056629900600a98a1015c02223480564ef88c610f4057234802200c87ea234803200f845600888da231983e56f81ea60686da075872201a403f2348022231803e4ef843d00fc02200f88d200c80ea1fa403f23480224ef88c610f802223488c66208032629803e5fd844e0eb808640198a100fc8d200893be4f0803203b87e9008c8d223681ea23180322268ca602e802265183a600f8452022818a0f590ca4b6a3d6498805a5e28056044405b0bb9b9e0e9a96e800aa326e8403f23488c600894d610f88c6234802200f803203aa8b900fc8d22318022535843e02e8032234844e00888da07a88c6069a8ba3c084063f1895e01785be03ea12d008c0ba234803201b8452008803e015c8c6234a5c21dd9462a7891920cca92d00fc02201b83aa04440230088fda01b88d22318bc20418071008c0ba00c88d201b84520ea8ca623681ea226803e0218056276800a0168021015c3aa07a819a015810e0198009015cfca07aa376aa2a77a01d80420278056) (ReplayFast.packedGroup 6 0x23484b9029c03e04780a62f9879504ac04a2f941276f688a663240a711280a61e5410f049810e8b24127173860289e405b2dd80a601680f9048d6da00a9799043c5ea88f40ff3f280fd041cfcaadd40f73f2a86103acfcaaa540df3f28ecd030c0c287585da89e40c318385ea86040af02baa2665a40b300884b902ac0aa6459b062419af502ac0aa23fa83502ad9522409945029e20a012407f6eb801a622407701da1561a89f3101dc6ae1a59f35019c07e23480660cc803e0478fd601d8d7e1de80a602aa8769678766a2889d226884b902ac03e1dea69a1c5893217f87667a78ea2a1e854ea629231029cfd635f846aa44803ea43a8921d98fce1c58c8a320866a04984d2a62407733388d200180662cc8bee95e803e04780a6a4380769dea99a9b28fce01aa89e3eb8a16882804a04a81ca7d0860e17a9f35029e59e00f811e2348a7e428407f019803e0478cce346802200189b61c5807ea27a8a2029860e1829e61029de36185a05901fcfd626f8e11019e6ce019a59e95e803e047807e24e834202c893a1f483420248bee008803e01a8fce3f28c9a19a8fd61068f520e687da1d990a101fccce2fb802200f811e04a844a99280a601a8a7e072820a48540679928049017d002a27893d00fcbee00f405b037987e243980900fe6ce0238066596870a59b95e6a35a5563c5805e0f7810e00f842207e8116124805a7179b9210d80c202a405ba358f1601780be1c288d603d95e607e803e019810e955805a634987a01f8121035d5d201296b9019c08e1c2965a030870a017803ea358f1602fa5563b4966e019856e00b810640999d9019c70a017803e03588d603d966e57983fa108a8d63bd8f16024870aa0788d63f28fce3d780ea3228c520508da214e405f1c288d603da556a4495e659b965a112896a0cc833aa358ef63c580921c2965a2358fca03a8fce019805e3d794661d98f5294487de135ab75049cc923f298f60498f522138ea104ad80a2239801049cc8a3208da219a408fabb808d048c06a62d41175f796fa01696dd044d7e201696e1043d5d200b96b9042d5d601296bd041c422016971d03bcc4603b41030b990760f340ff322866a36c873d03ed88e22c988903dc46a11c8651037c91e24497f102ada1a00b9829022c022001404b9b280de047a8d63bd870a02a9006008808a01280be9558fca017846a01a80ea57988de9ef9b3e6f2835670840df02a808a0e9804a3298cce062802a4018022333a55698c94fe0f8806a0f040ab955808a0e9a6ce01280be00b80aa0478022a44870aa0780923f28fce0178c8a324846a63d806a5798a521ae88de2bfa68902ac08a0e9a6ce0128ca6333818a00a9b0253e9be253d83e24118b0a6ee80de6f1408b9b2a55603d808a401802e333896a02a995103dc08a4018022012821600b8cce95e84625089426654992a00a811e1c2966e579a912112833a04898e61b3942650880ea01a996e9d49975022e55603d8cce00ba6ce653802a02240f70088cce00ba6ce653802a047a9121c2941e505804a08580be3018ca659b89aa112833a04898e2a358ef61c2992650794160088fce01780ea01aa45265ca51206180f5030c496017408b047896a579404b967a556012a6ce2fb80f9012c02257d808a9b383aa02f8cce00a811e57988de008a8d63bd870a2fb80c201290064da936e03f96aa07683ea8f5925e9ee8b0203a969d03fd36a036c02201a404b2fb80225b093624d980da8f5925e9ee8afe3aa8eb20128fcd036d3620088a4201a96a5022c0229b3802e2fb95ee40195f657c402f9678cce00b808a016801a535810100be5d6022805a036801a6eca5ce00b40db9678fda022805a00b8cce00694d653680daa2e40df0088b168dd8a8e3a089de1ce82a501fcb0a0738e669ee925e979930a2b68c7201f408b037805a0068cce038808a54690065a89521022c0de3c08089037c02e88280dd038c022a9c8005037c05a3338022001aa7203880fe03795f600b8c4aa358ef602482163d6802201695263f38b3e03a8c923eb866a2ad8702aa58a0206e81aa3a78ad62a040df00895f60168cce0088006a9c80e203f90063058f5a0ea8ca6006901a6fd8b0e0bb925e4989266467a5e637891fe01a80dd03fc0e23d6805a3338022001aa72209802e5a882ae00240f72c281ce1b38ba1038c05a3338022001aa72329801a038a726a359c0e3bd8c0603d951e03a806a3f38b3e1af9c022e09b1a2c281860738ba103dc01a9c980223339bf20bb925e97996a201a9c1e70084661db40e30168cce0088006a9c801a00b805a9c9968e1078c6d037c0226fd9c066c789f694b81ce1e19a02adf8c72125870201b86521988726160818621586862e8408b11d846a022405b955802e108966e04780de038a50a008a53e1c48716016900603d9b69016c02e108966e047a50a2fba6ce016818a00889ae07ea53e1c580de038832a6d999ee12d80fe6eeaad6279a82e78e40ff3298b0e)) (q (ReplayFast.packedGroup 6 0x2b8800e0a28fb20108012025801602e4013008800a2b8828a0108012268814e3f5800e3ec8c9a9b395f600580ba05aa5321038059005c0220028ae20a281220048fd60038fae03d89a29b395f6019808e0088f52053813e3ec80060498f720308daa1f88342261401300280222ea95f6015400f0088fcd002c08e0088fce3ea8fae3f595f60029072004865e03980be003803e005806a00d81f202187523c480dd00dc022001845202ba12e7efa04a00da09d005c02200f803a11d801602a8baa054400b0238012002802201c8069002c0223f38fae3208c8a3f595f641c865e03980be00381862b8803e01186fe3a289622568d1234a83423168e9603fa70a2e69a6a03b8c4a1fa8026429800a26e8136a2e80520ea8101011c02257d907200f8962011898e00b8801011c02200f95f641c895a258865e01380120038ae201180621a886960018c5a2cf806e01d804a7bea8067d3404b00880060338c42027838a012409f76ea806756407701d8c4280c406f1ef8085018c02257d8aaa0398c5a2cf8e9a018a1ce876a1de04b8e224a792a6913a40e2979da209b809e7d192ba8584063008803e3168006018806e8cd406344992a68fe927280ba022163848a75984fe0279fe9011c02200480060189ffe862a27e49c910e4ac8045018c022001865e2aa95f600480e62b88c5a2cf8e9a018a18285ea1863518e1e39692a69038a5e765826e0278075018c03e316806289e806f3f987ea00989ba00ba9de04d40633578e1e396a8064a99ffa7fca3fa122858e13f9d5e0279fdd013c0223f38faa3eb8fd657d9072004865e003803e9c2804e3a7896201887ea009802e04c801603a404f008a7763f58ae2197803e3168e9e25685221e4804e874a17e85786961d680636038e0669a404f008800600f804e89ca33288b86963f98759013cd5e013929e4a9a486913a3fa49c9ff67f9a026166857e36584c9013d1260188e5900dc9e249c401302380f20088fe657d801200f8f161da87ea00990a61d6907200b951204d9c1a6ea8caa302806a3c8806e6ff81464884013008865e0048036041803e003808e11480e601380f205a811a212404f0088ae2197800e02380228dd804e9c28fcd013c0223f98c5a57d803e11486be2cf90723f589621da848203e801a0584037008847600e865e003808e02f842641c80a9004c08e00895f600882ca0b38c8600d865e02f800e00f80aa01382060568011013c0220138069056c2f611540ab008803e11481fe258848202aa09e812a12e7c78e2205685a105acf160c2415f546801a4f740af008815e02b40f30088fd501ec07e229889e6284063387a275014d6d200b97b1012c052018804a01e801a03c82c5058d9466eb99e659a9b9e4c39ba1057c97600141330578131015c08e00187ea009a3ae015415fad48b0e6f9402b00a9691055c01a00a95d5012c156012808e568404b00a95aa41f804a5624157566801a562402b00a8fda02380a2002402b9b3a542055808e3c5804a00a803d055d5d2023a85900ac02a9b29671054c02e1fa40c731480c5037c462037414f05489e900cc03205340c30308a99054c15217a85da872415385d860e89b414f0478fcd052cd1e0aa40d32d380d1051d30a881412b04a8e89014c216018801a01441436fc801a62b4063018826904fc30204fa16e183a25104fc5da17aa1ad04dd8a200b9c1504cd68a00b95bd02bc0ae02a412f356a35d04acdee8c0411f1718b71017c5c601740e317180e1041c106047403f00f811d034c0d20474123171a779045c5c629f4113171a6e1010c5c6010410b190811d039c1ba04740d718b811d02fc1aa04740a700fa54235fa892a1d877a04b810a02980be2689e4a74c835a78b40bf029808e04f810a04c812e00fa5423c580be35fa892a1d8f021d9877a234811e95588821c7811203580e604a411374e9d3674b88320b980f9039c03e04780d6039804a2299671029c08e04f810a04c812e00fa54235fa892a1d8f021d9877a234813695589ae220871e044842227480a601689927b39d421439e95044c03e047903e0f781120459006048413704c812e00fa54235fa8922348136047413f042813204b803e9508d7ea24a8761d9877a23480067939ea67b09eca78c9d3e94c89a211084320d6a5562209ed620f97a256596ea953892e0d9410b234810a023800504dc9a2aeb410b023803e04785e604c812e9508d7ea1d8f021d9877a234810a75c9d5e76f89a20f1a556771888220a80f9042c03e04785e604c812e9508f163c087661de88d204d813e268a55622080d601288a6062871e59c40d71e5871e03980d6a16810904febe67ea413700f811e17981329508d7ea1d8f021de81360e29faa82583c65b796da5b187f601996cd04dc13204b803e9508f161d988d204789a2220871e04d804a22983d904dc8d200fa5423c087662688882955811e185a24603e4133234a3ae00fa8a104bc03e9b2a8a200fa54235fa892) (ReplayFast.packedGroup 4 0xcc002548401f0009b1d006c002706400b408800a0358b81005c00200987eaa48a8ba0388375003cc92003401302d80120238025004c002004968e023808a967807a0084013000801205780d9004c0026c6808e04d996607182161148012005820a2c29f222cf80026c68016628808e04d99660048b0a0fb9c1e0018c120d58f3601f8a466dc401700098b60069c01004c0020074007001808e0044007023800200180a2050900602d9bf5004c006404900e000801a4f198b24538141001c0026fb801a62a4003001a3f200f800e0478012029803200f80020598111000c032020808e0008042005876603c40430238fb200040331c5800600f803202c402300880d100ec02222d40170088891001e6ca000c00600080a5001c02200f805e008803e0458015000c0223f5803e3f38f162fb8716383805e914a51202080020088012029849e128803e11a8bee99287ca9a6806a3838fd600d878a519800637b85ea173810e3a8a29e7dba2c636d8f72353862a87e4003008801600480a612784a211a800257d8fce2fba64a9b387ca01a814a38380363208dee3a886fe36c812a1fb80c604e403700882a9005c0121c580a5004c0220028e12008865e008800a))) (ReplayFast.packedGroup 3 0x2380a296780b600a80b600980b60008afe03c800600e8d7e0028eb1001cafe004803200380362ad802e294400302d80060088001001c0f200980463bd801200c800e005801a014801e036803e0268006aa98b3e03a87b600bc10a002401f009801202480323478035005c04a00480160168c0a32a8026401802e334804e497a3d6997801d00cc032401804100ac04a0098056011400302d81560008029016c002429405700080e1014c002263404f00080c9012c0021fa4047000a8b9010c002544403f0009bfd)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1058:=zu 20 0 [22,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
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
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2969:=zl 57 0 [56,59,61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  intro h16 h64 h78 h87 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u118 := (R u126 (R u120 (R u102 (zu 53 1 [55,61,37] (by decide)) 102) 120) 126)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s37089 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zl 62 1 [60,58,54,46,30] (by decide)),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨Z764,(zp true [14,38] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1431,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1431,Z1431⟩,⟨Z2242,(zp true [31,38,59] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z165,(zb 17 2 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z165⟩,⟨Z994,(zp true [28,62] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1581,(zp true [14,21,41] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z348,(zb 35 3 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z348⟩,⟨Z1110,(zp true [7,19,35] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,31,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2669,(zp false [3,29,51] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R u90 Z501 90),(m.conC 1 (by decide)),(R (R (zp false [27,51,53] [] 0 0 (by decide)) u92 92) u118 118),(R u90 Z501 90)⟩,⟨(R u120 Z1240 120),(zp true [11,19,21] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2054,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z2054,Z2054⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [6,9,39] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 5 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z823,(zp true [19,59] [16] 1 0 (by decide)),Z823,Z823⟩,⟨Z1479,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1479,Z1479⟩,⟨bk107.2.1.2.2.1.2,(zp true [38,41,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z192,(zb 20 5 (by decide)),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z192⟩,⟨Z1014,(zp true [38,47] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨Z1608,(zp true [14,26,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2522,(zp false [3,5,30] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z374 u16 16),(zb 42 5 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),(R Z374 u16 16)⟩,⟨Z1133,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1133,Z1133⟩,⟨Z1863,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,26] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1283 90),(zp true [11,21,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u102 Z2088 102),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨bk107.2.2.2.1.1,(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 6 4 (by decide)),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨(R Z904 u26 26),(zp true [21,59] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1513,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1513,Z1513⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z244,(zb 26 2 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z244⟩,⟨Z1042,(zp true [59,62] [16] 1 0 (by decide)),Z1042,Z1042⟩,⟨(R u64 Z1634 64),(zp true [14,41,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z391,(zb 48 4 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z391⟩,⟨Z1156,(zp true [7,31,38] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1888,(zp true [21,31,35] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2819 120),(zp false [5,17,30] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z602,(zp true [11,26] [16] 1 0 (by decide)),Z602,Z602⟩,⟨(R (R u90 Z1355 90) u92 92),(zp true [11,26,59] [] 0 0 (by decide)),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2174,(zp true [26,38,47] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 11 4 (by decide)),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.2⟩,⟨Z959,(zp true [26,47] [16] 1 0 (by decide)),Z959,Z959⟩,⟨(R u90 Z1550 90),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,29] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z300,(zb 31 0 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),Z300⟩,⟨(R Z1094 u87 87),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2626,(zp false [3,20,29] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(m.conC 9 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk1.2.2.2.2.1.1⟩,⟨Z1203,(zp true [7,59,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1996,(zp true [21,41,59] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1398,(zp true [11,35,59] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.1.2.2.1.2.1,(zp true [28,38,41] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u126 Z3191 126),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z774,(zp true [14,59] [16] 0 0 (by decide)),Z774,Z774⟩,⟨(R Z1435 u26 26),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z173,(zb 18 0 (by decide)),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z173⟩,⟨Z998,(zp true [31,47] [16] 1 0 (by decide)),Z998,Z998⟩,⟨Z1585,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1585,Z1585⟩,⟨bk113.1.1.1.2.1,(R (zp false [23,53] [46] 0 1 (by decide)) u118 118),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(zb 38 2 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1114,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z1114,Z1114⟩,⟨Z1837,(zp true [19,41,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2674,(zp false [3,33,39] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zb 62 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),bk43.1.1.1.2.1.1⟩,⟨Z1244,(zp true [11,19,31] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R (R Z2073 u38 38) u56 56),(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),(R (R Z2073 u38 38) u56 56),(R (R Z2073 u38 38) u56 56)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 3 0 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨(R Z827 u78 78),(zp true [21,26] [16] 1 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1490,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨Z2294,(zp true [41,47,59] [] 0 0 (by decide)),Z2294,Z2294⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 23 0 (by decide)),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u118 118),bk1.2.2.1.1.2.1⟩,⟨Z1021,(zp true [41,47] [16] 1 0 (by decide)),Z1021,Z1021⟩,⟨Z1617,(zp true [14,28,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 44 4 (by decide)),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z379 u16 16)⟩,⟨(R Z1143 u118 118),(zp true [7,26,28] [] 0 0 (by decide)),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1875,(zp true [21,26,35] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R (R Z2757 u38 38) u56 56),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z568,(zp true [7,41] [16] 1 0 (by decide)),Z568,Z568⟩,⟨Z1306,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨(R u120 Z2092 120),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 7 2 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.1⟩,⟨(R Z908 u26 26),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1517,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨bk109.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R Z269 u38 38),(zb 27 1 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),(R Z269 u38 38)⟩,⟨Z1058,(zp true [7,11,21] [] 0 0 (by decide)),Z1058,Z1058⟩,⟨(R u64 Z1643 64),(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z395,(zb 51 3 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z395⟩,⟨Z1160,(zp true [7,31,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp true [21,31,59] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u120 Z2873 120),(zp false [5,18,29] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [11,47] [16] 1 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1360,(zp true [11,28,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2178,(zp true [26,47,59] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [6,29,39] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 13 2 (by decide)),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.1.2⟩,⟨Z971,(zp true [26,62] [16] 1 0 (by decide)),Z971,Z971⟩,⟨(R u126 (R u90 Z1558 90) 126),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨(R Z2457 u16 16),(zp false [18,29] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z314,(zb 31 4 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),Z314⟩,⟨Z1098,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1755,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1755,Z1755⟩,⟨(R Z2650 u56 56),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z455,(zb 57 3 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z455⟩,⟨Z1209,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z2017,(zp true [21,59,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2946,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1407 u92 92),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 0 1 (by decide)),(zp false [9,33,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z809,(zp true [14,62] [16] 1 0 (by decide)),Z809,Z809⟩,⟨(R Z1439 u26 26),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk43.2.1.1.2.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z181,(zb 18 5 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u118 118),Z181⟩,⟨Z1002,(zp true [31,62] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1589,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z357,(zb 41 0 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),Z357⟩,⟨Z1121,(zp true [7,21,35] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z1849,(zp true [19,59,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 5 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),bk43.1.1.1.2.2.1⟩,⟨(R Z1248 u87 87),(zp true [11,19,59] [] 0 0 (by decide)),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u102 Z2079 102),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 3 5 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,31] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1497,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1497,Z1497⟩,⟨bk45.2.1.1.1.1,(zp false [20] [40,46] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 24 0 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1028,(zp true [41,62] [16] 1 0 (by decide)),Z1028,Z1028⟩,⟨(R Z1622 u87 87),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z383,(zb 47 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z383⟩,⟨(R Z1147 u118 118),(zp true [7,26,59] [] 0 0 (by decide)),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1879,(zp true [21,26,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2787,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,59] [16] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1341 90),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2102,(zp true [26,28,47] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨Z3061,(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),Z3061,Z3061⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 9 2 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨(R u90 Z924 90),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1522,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1522,Z1522⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z276,(zb 28 1 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z276⟩,⟨Z1067,(zp true [7,11,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1659,(zp true [19,21,35] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.2.1.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z399,(zb 53 1 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z399⟩,⟨Z1164,(zp true [7,38,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u102 Z1973 102),(zp true [21,35,47] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z618,(zp true [11,62] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1365,(zp true [11,28,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2202 u110 110),(zp true [28,31,38] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z141,(zb 14 0 (by decide)),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z141⟩,⟨(R Z985 u87 87),(zp true [28,38] [32] 0 1 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1573,(zp true [14,19,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R (R Z2484 u110 110) u128 128),(zp false [20,29] [40] 1 0 (by decide)),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z322,(zb 33 1 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),Z322⟩,⟨Z1102,(zp true [7,14,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R u102 Z1770 102),(zp true [19,26,62] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2654 u56 56),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z470,(zb 59 0 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z470⟩,⟨Z1218,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z2022,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Z2022,Z2022⟩,⟨(R Z2970 u26 26),(zp false [5,29,51] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1411 u92 92),(zp true [11,47,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.1.1,(zp true [28,59,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3237,(zp false [9,18,29] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 3 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨Z813,(zp true [19,26] [16] 1 0 (by decide)),Z813,Z813⟩,⟨Z1471,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1471,Z1471⟩,⟨bk107.2.1.2.2.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z187,(zb 20 1 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z187⟩,⟨Z1006,(zp true [35,47] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1599,(zp true [14,26,31] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z365,(zb 42 0 (by decide)),(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),Z365⟩,⟨Z1126,(zp true [7,21,59] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1856,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1856,Z1856⟩,⟨bk113.2.2.2.1.1,(zp false [5,9,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),bk107.1.1.1.1.2.2⟩,⟨(R Z1276 u26 26),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2084,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z2084,Z2084⟩,⟨bk107.2.2.2.2.1.1,(zp false [6,17,18] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 5 3 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [21,41] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1503,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 24 4 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R Z1037 u92 92),(zp true [47,62] [16] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1626,(zp true [14,38,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z387,(m.conC 10 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),Z387⟩,⟨Z1152,(zp true [7,28,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1884,(zp true [21,28,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2810 u56 56),(zp false [5,17,23] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1351 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [26,31,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3070 64),(zp false [6,24,29] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 11 0 (by decide)),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨Z936,(zp true [26,31] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R (R Z1541 u26 26) u62 62),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u118 118),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R u102 Z286 102),(zb 29 1 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),(R u102 Z286 102)⟩,⟨(R Z1089 u87 87),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp true [19,21,59] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.2.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z404,(zb 53 5 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u118 118),Z404⟩,⟨Z1168,(zp true [7,41,59] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R (R u102 Z1991 102) u110 110),(zp true [21,38,47] [] 0 0 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1383,(zp true [11,31,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R Z2206 u110 110),(zp true [28,31,62] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨Z161,(zb 14 4 (by decide)),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z161⟩,⟨Z990,(zp true [28,47] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1577,(zp true [14,21,28] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.1.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z335,(zb 33 5 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),Z335⟩,⟨Z1106,(zp true [7,14,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1784,(zp true [19,28,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2663,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R Z483 u26 26),(zb 59 3 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z483 u26 26)⟩,⟨(R Z1225 u56 56),(zp true [11,14,41] [] 0 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2046,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z2046,Z2046⟩,⟨(R u126 Z2978 126),(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z750,(zp true [14,21] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1421,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk107.1.2.1.2.2.2,(zp true [31,35,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3258 u128 128),(zp false [9,20,33] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),(zp false [9,23,29] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z767,(zp true [14,41] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1432,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk43.2.1.2.1.2.2,(zp true [31,38,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z166,(zb 17 3 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z166⟩,⟨Z995,(zp true [31,38] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1582,(zp true [14,21,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z349 u87 87),(zb 35 5 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R Z349 u87 87)⟩,⟨Z1111,(zp true [7,19,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk107.1.1.2.2.2.2,(zp true [19,35,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2671 120),(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u90 Z505 90),(m.conC 7 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),(R u90 Z505 90)⟩,⟨Z1241,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z1241,Z1241⟩,⟨Z2056,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z2056,Z2056⟩,⟨Z2986,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 7 (by decide)),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨(R Z824 u78 78),(zp true [19,59] [32] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1487,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨bk107.2.1.1.2.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z193,(zb 21 3 (by decide)),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z193⟩,⟨Z1016,(zp true [38,59] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1610,(zp true [14,28,31] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zb 44 0 (by decide)),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R Z375 u16 16)⟩,⟨Z1135,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1135,Z1135⟩,⟨Z1866,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1866,Z1866⟩,⟨(R Z2731 u118 118),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,28] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1284 90),(zp true [11,21,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 (R u102 Z2089 102) 120),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 6 5 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨(R Z905 u26 26),(zp true [21,59] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1514,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,39] [46] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(zb 26 3 (by decide)),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z247⟩,⟨Z1044,(zp true [59,62] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1636,(zp true [14,47,59] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2575,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z392,(zb 51 0 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z392⟩,⟨Z1157,(zp true [7,31,41] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1889,(zp true [21,31,38] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2821 120),(zp false [5,17,51] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z609,(zp true [11,28] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R (R u90 Z1356 90) u92 92),(zp true [11,26,62] [] 0 0 (by decide)),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2175,(zp true [26,41,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 11 5 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨Z960,(zp true [26,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R u126 (R u90 Z1552 90) 126),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z308,(zb 31 1 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z308⟩,⟨Z1095,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2628,(zp false [3,20,30] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 57 0 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),bk65.2.2.2.2.2.1⟩,⟨Z1204,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2003,(zp true [21,41,62] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,24,53] [] 0 0 (by decide)) u118 118),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z688,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1400,(zp true [11,38,41] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,38,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u64 (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u56 56) u62 62) 64),(zp false [9,29,33] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z775,(zp true [14,59] [16] 1 0 (by decide)),Z775,Z775⟩,⟨(R Z1436 u26 26),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(zp true [31,47,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z175,(zb 18 1 (by decide)),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z175⟩,⟨Z999,(zp true [31,47] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1586,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z353,(zb 38 3 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z353⟩,⟨Z1115,(zp true [7,21,26] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1840,(zp true [19,41,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2678,(zp false [3,39,51] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R u120 Z1245 120),(zp true [11,19,35] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u102 Z2076 102),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 3 1 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨(R Z829 u78 78),(zp true [21,26] [32] 0 1 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1492,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1492,Z1492⟩,⟨bk45.1.2.2.2.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 23 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1022,(zp true [41,47] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨(R Z1619 u87 87),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z380,(zb 44 5 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z380⟩,⟨(R Z1144 u118 118),(zp true [7,26,31] [] 0 0 (by decide)),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1876,(zp true [21,26,38] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z573,(zp true [7,41] [32] 0 1 (by decide)),Z573,Z573⟩,⟨(R u90 Z1338 90),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2093,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2093,Z2093⟩,⟨Z3047,(zp false [6,20,29] [] 0 0 (by decide)),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 7 3 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.2.2.1.2.1⟩,⟨(R u90 Z920 90),(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1518,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨bk109.1.2.1.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R Z270 u38 38),(zb 27 3 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),(R Z270 u38 38)⟩,⟨Z1063,(zp true [7,11,28] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R Z1646 u16 16),(zp true [19,21,26] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z396,(zb 51 4 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z396⟩,⟨Z1161,(zp true [7,35,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp true [21,31,62] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u120 Z2876 120),(zp false [5,18,30] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,47] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1361,(zp true [11,28,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2179,(zp true [26,47,62] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3105,(zp false [6,29,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 13 3 (by decide)),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),bk65.2.1.1.1.2.1⟩,⟨Z982,(zp true [28,31] [16] 1 0 (by decide)),Z982,Z982⟩,⟨(R u126 Z1560 126),(zp true [14,19,21] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨Z2479,(zp false [20,23] [40] 1 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z317,(zb 31 5 (by decide)),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),Z317⟩,⟨Z1099,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨(R Z1756 u38 38),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2651 u56 56),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,(zb 57 4 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u118 118),Z459⟩,⟨Z1212,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨Z2018,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z2018,Z2018⟩,⟨Z2949,(zp false [5,29,30] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1408 u92 92),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.1.2.2.2.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 1 (by decide)),(zp false [9,39,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z810,(zp true [14,62] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1466,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨bk43.2.2.1.1.1,(zp true [35,41,47] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z184,(zb 19 2 (by decide)),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z184⟩,⟨Z1003,(zp true [31,62] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1590,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z359,(zb 41 1 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z359⟩,⟨Z1122,(zp true [7,21,38] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1850,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1850,Z1850⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 63 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1254,(zp true [11,19,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u120 Z2081 120),(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 5 0 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,31] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1498,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1498,Z1498⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 24 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1031,(zp true [41,62] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨(R Z1623 u87 87),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,9,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z384,(zb 47 2 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),Z384⟩,⟨Z1149,(zp true [7,26,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1881,(zp true [21,26,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2807,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1342 90),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,28,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3063 64),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 9 3 (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨(R u90 Z926 90),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1527,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1527,Z1527⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R u102 Z277 102),(zb 28 3 (by decide)),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R u102 Z277 102)⟩,⟨Z1068,(zp true [7,11,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1665,(zp true [19,21,38] [] 0 0 (by decide)),Z1665,Z1665⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z401,(zb 53 2 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z401⟩,⟨Z1165,(zp true [7,38,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R u102 Z1976 102),(zp true [21,35,59] [] 0 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 (R Z2889 u118 118) 120),(zp false [5,20,29] [] 0 0 (by decide)),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1367,(zp true [11,31,35] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨(R Z2203 u110 110),(zp true [28,31,41] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨Z158,(zb 14 1 (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z158⟩,⟨Z986,(zp true [28,41] [16] 1 0 (by decide)),Z986,Z986⟩,⟨Z1574,(zp true [14,19,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R (R Z2485 u110 110) u128 128),(zp false [20,29] [46] 0 1 (by decide)),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z323,(zb 33 2 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),Z323⟩,⟨Z1103,(zp true [7,14,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u102 Z1774 102),(zp true [19,28,31] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u120 Z2659 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z472,(zb 59 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z472⟩,⟨Z1222,(zp true [11,14,21] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2032,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z2032,Z2032⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,(zp true [11,59,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.1.2.1,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3250,(zp false [9,18,39] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 0 4 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨Z820,(zp true [19,31] [16] 1 0 (by decide)),Z820,Z820⟩,⟨Z1474,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1474,Z1474⟩,⟨bk107.2.1.2.1.1,(zp true [35,59,62] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z188,(zb 20 2 (by decide)),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z188⟩,⟨Z1007,(zp true [35,59] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1601,(zp true [14,26,41] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z366,(zb 42 2 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z366⟩,⟨Z1127,(zp true [7,21,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1858,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1858,Z1858⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),bk107.1.1.2.1.1⟩,⟨(R Z1278 u26 26),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2085 120),(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨bk107.2.2.2.2.1.2,(zp false [6,17,20] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 5 4 (by decide)),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [21,41] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1506,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨bk45.1.2.1.2.1,(zp false [3,29] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 24 5 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R Z1039 u92 92),(zp true [47,62] [16] 1 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u64 Z1629 64),(zp true [14,38,62] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z388,(zb 47 5 (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),Z388⟩,⟨Z1153,(zp true [7,28,59] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1885,(zp true [21,28,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2815 120),(zp false [5,17,24] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,14] [16] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1352 90),(zp true [11,26,31] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [26,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3076,(zp false [6,24,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 11 1 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨Z941,(zp true [26,38] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨(R u102 Z289 102),(zb 29 2 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),(R u102 Z289 102)⟩,⟨(R Z1090 u87 87),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(zp true [19,21,62] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z405,(zb 54 0 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z405⟩,⟨Z1172,(zp true [7,41,62] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(zp true [21,38,59] [] 0 0 (by decide)),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨Z2893,(zp false [5,23,29] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1384,(zp true [11,31,59] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.1.2.2.2.2.2,(zp true [28,35,41] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z162,(zb 14 5 (by decide)),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z162⟩,⟨Z991,(zp true [28,59] [16] 1 0 (by decide)),Z991,Z991⟩,⟨Z1578,(zp true [14,21,31] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z341,(zb 35 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z341⟩,⟨Z1107,(zp true [7,19,21] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,31,35] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2665 120),(zp false [3,29,30] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u90 Z488 90),(zb 59 4 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u90 Z488 90)⟩,⟨(R Z1227 u56 56),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2047,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z2047,Z2047⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z753,(zp true [14,28] [16] 1 0 (by decide)),Z753,Z753⟩,⟨Z1422,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3260 u128 128),(zp false [9,20,39] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),(zp false [9,23,30] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z772,(zp true [14,47] [16] 1 0 (by decide)),Z772,Z772⟩,⟨Z1433,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1433,Z1433⟩,⟨bk43.2.1.2.2.1.1,(zp true [31,41,47] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z167,(zb 17 4 (by decide)),(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92) u118 118),Z167⟩,⟨Z996,(zp true [31,38] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1583,(zp true [14,21,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.1.1.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(zb 38 0 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R Z350 u87 87)⟩,⟨Z1112,(zp true [7,19,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk107.1.1.2.2.2.1,(zp true [19,35,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2672 120),(zp false [3,29,54] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z507 u78 78),(zb 62 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),(R Z507 u78 78)⟩,⟨(R u120 Z1242 120),(zp true [11,19,26] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2058,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z2058,Z2058⟩,⟨(R u90 Z2988 90),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 11 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨(R Z825 u78 78),(zp true [19,59] [32] 0 1 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1488,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk107.2.1.1.2.2.1,(zp true [38,47,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z194,(zb 22 0 (by decide)),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u118 118),Z194⟩,⟨Z1018,(zp true [38,62] [16] 1 0 (by decide)),Z1018,Z1018⟩,⟨Z1611,(zp true [14,28,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 44 1 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R Z377 u16 16)⟩,⟨Z1138,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z1138,Z1138⟩,⟨Z1867,(zp true [21,26,28] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z565,(zp true [7,31] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R u90 Z1286 90),(zp true [11,21,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u102 Z2090 102),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 7 0 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.1⟩,⟨Z906,(zp true [21,62] [16] 1 0 (by decide)),Z906,Z906⟩,⟨Z1515,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk109.1.2.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z261,(zb 26 4 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z261⟩,⟨Z1045,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z1045,Z1045⟩,⟨(R u64 Z1638 64),(zp true [14,47,62] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z393,(zb 51 1 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),Z393⟩,⟨Z1158,(zp true [7,31,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1890,(zp true [21,31,41] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2839 u87 87),(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [11,31] [16] 1 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [11,28,31] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2176,(zp true [26,41,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R Z3102 u92 92),(zp false [6,29,30] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 13 0 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.1⟩,⟨Z962,(zp true [26,59] [16] 1 0 (by decide)),Z962,Z962⟩,⟨(R u126 Z1554 126),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z309,(zb 31 2 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),Z309⟩,⟨Z1096,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1731,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1731,Z1731⟩,⟨Z2648,(zp false [3,20,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 57 1 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),bk65.2.2.2.2.2.2⟩,⟨Z1206,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z2006,(zp true [21,47,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1403,(zp true [11,38,47] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.1.2.1.2,(zp true [28,38,62] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 0 0 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u118 118),(R u1 Z18 1)⟩,⟨Z776,(zp true [14,59] [32] 0 0 (by decide)),Z776,Z776⟩,⟨(R Z1437 u26 26),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp true [31,47,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z176,(zb 18 2 (by decide)),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z176⟩,⟨Z1000,(zp true [31,59] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨Z1587,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1587,Z1587⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z354,(zb 38 5 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),Z354⟩,⟨Z1116,(zp true [7,21,28] [] 0 0 (by decide)),Z1116,Z1116⟩,⟨Z1841,(zp true [19,47,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2681,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R u120 Z1246 120),(zp true [11,19,41] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u102 Z2077 102),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2999,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,(zb 3 3 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),Z35⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,28] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1493,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1493,Z1493⟩,⟨bk45.1.2.2.2.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 23 2 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1025,(zp true [41,59] [16] 1 0 (by decide)),Z1025,Z1025⟩,⟨(R Z1620 u87 87),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,9,18] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z381,(m.conC 4 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z381⟩,⟨(R Z1145 u118 118),(zp true [7,26,41] [] 0 0 (by decide)),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1877,(zp true [21,26,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R (R Z2759 u38 38) u62 62),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z579,(zp true [7,47] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R u90 Z1339 90),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u120 Z2094 120),(zp true [26,28,31] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3052,(zp false [6,20,30] [] 0 0 (by decide)),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 7 5 (by decide)),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.2⟩,⟨Z922,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),Z922,Z922⟩,⟨Z1519,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨bk109.2.1.2.1.1,(zp false [9,39] [40] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R Z272 u38 38),(zb 27 5 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),(R Z272 u38 38)⟩,⟨Z1064,(zp true [7,11,31] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1653,(zp true [19,21,28] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk49.2.1.1.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z397,(zb 51 5 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z397⟩,⟨Z1162,(zp true [7,35,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,35,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2885 120),(zp false [5,20,23] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [11,59] [16] 1 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1362,(zp true [11,28,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2195,(zp true [26,59,62] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 13 4 (by decide)),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.2⟩,⟨(R Z983 u87 87),(zp true [28,31] [32] 0 1 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u126 (R u90 Z1563 90) 126),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [20,24] [40] 1 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z320,(m.conC 11 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z320⟩,⟨Z1100,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z1100,Z1100⟩,⟨(R u102 Z1768 102),(zp true [19,26,47] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2652,(zp false [3,23,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z463,(zb 57 5 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z463⟩,⟨Z1213,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z2020,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z2020,Z2020⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [5,29,33] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1409 u92 92),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp true [28,47,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3211,(zp false [9,17,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 0 2 (by decide)),(zp false [9,39,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z811,(zp true [19,21] [16] 1 0 (by decide)),Z811,Z811⟩,⟨Z1467,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.2,(zp true [35,41,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z185,(zb 19 3 (by decide)),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z185⟩,⟨Z1004,(zp true [35,38] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1591,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨bk113.1.1.2.1.1,(zp false [29,54] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z360,(zb 41 2 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z360⟩,⟨Z1123,(zp true [7,21,41] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1852,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1852,Z1852⟩,⟨bk49.2.2.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,11] [16] 1 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),bk107.1.1.1.1.1⟩,⟨Z1270,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1270,Z1270⟩,⟨Z2082,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z2082,Z2082⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 5 1 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,35] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1500,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1500,Z1500⟩,⟨bk45.1.2.2.1.1,(zp false [3,23] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 24 2 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1034,(zp true [47,59] [16] 1 0 (by decide)),Z1034,Z1034⟩,⟨(R Z1624 u87 87),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z385,(zb 47 3 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z385⟩,⟨Z1150,(zp true [7,28,31] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1882,(zp true [21,28,31] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2808 u56 56),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,62] [16] 1 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1343 90),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [26,28,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3065 64),(zp false [6,23,29] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 9 4 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨(R u90 Z927 90),(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1533,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1533,Z1533⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨(R u102 Z283 102),(zb 28 4 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u102 Z283 102)⟩,⟨Z1076,(zp true [7,11,62] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R (R Z1673 u92 92) u128 128),(zp true [19,21,41] [] 0 0 (by decide)),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z402,(zb 53 3 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z402⟩,⟨Z1166,(zp true [7,38,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u102 Z1982 102),(zp true [21,35,62] [] 0 0 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(zp false [5,20,30] [] 0 0 (by decide)),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1381,(zp true [11,31,38] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R Z2204 u110 110),(zp true [28,31,47] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨Z159,(zb 14 2 (by decide)),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z159⟩,⟨(R Z988 u87 87),(zp true [28,41] [32] 0 1 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1575,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1575,Z1575⟩,⟨(R Z2486 u128 128),(zp false [20,30] [40] 1 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z328,(zb 33 3 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z328⟩,⟨Z1104,(zp true [7,14,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u102 Z1776 102),(zp true [19,28,47] [] 0 0 (by decide)),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u120 Z2660 120),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z477,(zb 59 2 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z477⟩,⟨(R Z1223 u56 56),(zp true [11,14,28] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2043,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z2043,Z2043⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [5,29,54] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk107.1.2.2.1.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3252,(zp false [9,18,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 4 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨Z821,(zp true [19,31] [32] 0 1 (by decide)),Z821,Z821⟩,⟨Z1475,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1475,Z1475⟩,⟨bk107.2.1.2.2.2.1,(zp true [38,41,47] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z189,(zb 20 3 (by decide)),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u118 118),Z189⟩,⟨Z1008,(zp true [35,62] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨Z1604,(zp true [14,26,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,5,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z369,(zb 42 3 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z369⟩,⟨Z1129,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z1129,Z1129⟩,⟨Z1859,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,19] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1279 u26 26),(zp true [11,21,35] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u102 Z2086 102),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 6 0 (by decide)),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.2⟩,⟨Z883,(zp true [21,47] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1507,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,29] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 26 0 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R Z1040 u92 92),(zp true [47,62] [32] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1630,(zp true [14,41,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z389,(zb 48 0 (by decide)),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),Z389⟩,⟨Z1154,(zp true [7,28,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1886,(zp true [21,28,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2816 120),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z593,(zp true [11,21] [16] 1 0 (by decide)),Z593,Z593⟩,⟨(R u90 Z1353 90),(zp true [11,26,41] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(zp true [26,35,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3080,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 11 2 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.2⟩,⟨Z957,(zp true [26,41] [16] 1 0 (by decide)),Z957,Z957⟩,⟨(R u90 Z1546 90),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R u102 Z292 102),(zb 29 3 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),(R u102 Z292 102)⟩,⟨(R Z1091 u87 87),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z406,(m.conC 3 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z406⟩,⟨Z1173,(zp true [7,47,59] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(zp true [21,38,62] [] 0 0 (by decide)),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨bk49.2.2.2.1.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1385,(zp true [11,31,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,35,59] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z163,(zb 17 0 (by decide)),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z163⟩,⟨Z992,(zp true [28,59] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1579,(zp true [14,21,35] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z344,(zb 35 1 (by decide)),(R (zp false [18,23,53] [] 0 0 (by decide)) u118 118),Z344⟩,⟨Z1108,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z1108,Z1108⟩,⟨bk43.1.1.2.2.1.1,(zp true [19,31,47] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2666 120),(zp false [3,29,33] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u90 Z495 90),(zb 59 5 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u90 Z495 90)⟩,⟨Z1238,(zp true [11,14,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2048,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z2048,Z2048⟩,⟨(R u126 Z2983 126),(zp false [6,9,18] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z756,(zp true [14,31] [16] 1 0 (by decide)),Z756,Z756⟩,⟨Z1423,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,38,41] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3261 u128 128),(zp false [9,20,51] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨Z773,(zp true [14,47] [32] 0 1 (by decide)),Z773,Z773⟩,⟨(R Z1434 u26 26),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.2.1.1,(zp true [31,41,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z172,(zb 17 5 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z172⟩,⟨Z997,(zp true [31,41] [16] 1 0 (by decide)),Z997,Z997⟩,⟨Z1584,(zp true [14,21,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(zp false [23,29] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z351 u87 87),(zb 38 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z351 u87 87)⟩,⟨Z1113,(zp true [7,19,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1833,(zp true [19,41,47] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2673 120),(zp false [3,30,39] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z512,(m.conC 6 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z512⟩,⟨(R u120 Z1243 120),(zp true [11,19,28] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2067,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z2067,Z2067⟩,⟨(R u126 Z2989 126),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 6 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨(R Z826 u78 78),(zp true [19,62] [16] 1 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1489,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk107.2.2.1.1.1,(zp true [38,59,62] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 22 3 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.1.2⟩,⟨Z1019,(zp true [38,62] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1614,(zp true [14,28,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 44 2 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R Z378 u16 16)⟩,⟨Z1142,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z1142,Z1142⟩,⟨Z1870,(zp true [21,26,31] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z567,(zp true [7,31] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1293,(zp true [11,21,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [6,18,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 7 1 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.2⟩,⟨(R Z907 u26 26),(zp true [21,62] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1516,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z268,(zb 27 0 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),Z268⟩,⟨Z1056,(zp true [7,11,19] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨(R u64 Z1640 64),(zp true [14,59,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z394,(zb 51 2 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z394⟩,⟨Z1159,(zp true [7,31,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp true [21,31,47] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u120 Z2872 120),(zp false [5,18,20] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z613,(zp true [11,38] [32] 0 1 (by decide)),Z613,Z613⟩,⟨(R (R u90 Z1359 90) u92 92),(zp true [11,28,35] [] 0 0 (by decide)),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨Z2177,(zp true [26,41,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [6,29,33] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 13 1 (by decide)),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.1⟩,⟨Z970,(zp true [26,59] [32] 0 1 (by decide)),Z970,Z970⟩,⟨(R u90 Z1556 90),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨Z2435,(zp false [18,29] [40] 1 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z310,(zb 31 3 (by decide)),(zp false [17,33,54] [] 0 0 (by decide)),Z310⟩,⟨Z1097,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨(R Z1754 u38 38),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2649 u56 56),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 2 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.1.2⟩,⟨Z1207,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2008,(zp true [21,47,62] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨Z2942,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1404,(zp true [11,38,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u43 Z2225 43),(zp true [28,41,47] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 0 (by decide)),(zp false [9,30,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z808,(zp true [14,59] [32] 0 1 (by decide)),Z808,Z808⟩,⟨Z1438,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1438,Z1438⟩,⟨bk43.2.1.1.2.2.2,(zp true [31,59,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z178,(zb 18 4 (by decide)),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z178⟩,⟨Z1001,(zp true [31,59] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1588,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1588,Z1588⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z356,(zb 39 5 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z356⟩,⟨Z1119,(zp true [7,21,31] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z1847,(zp true [19,47,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.2.1.1,(zb 62 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),bk43.1.1.2.1.1⟩,⟨(R u120 Z1247 120),(zp true [11,19,47] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 (R u102 Z2078 102) 120),(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 3 4 (by decide)),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,28] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1494,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1494,Z1494⟩,⟨bk45.1.2.2.2.1,(zp true [47,59,62] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 23 5 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1027,(zp true [41,59] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1621,(zp true [14,31,41] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z382,(zb 47 0 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z382⟩,⟨(R Z1146 u118 118),(zp true [7,26,47] [] 0 0 (by decide)),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1878,(zp true [21,26,47] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z581,(zp true [7,47] [32] 0 1 (by decide)),Z581,Z581⟩,⟨(R u90 Z1340 90),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u120 Z2095 120),(zp true [26,28,41] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3056,(zp false [6,20,39] [] 0 0 (by decide)),Z3056,Z3056⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 9 0 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨(R u90 Z923 90),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1521,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1521,Z1521⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R Z273 u38 38),(zb 28 0 (by decide)),(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),(R Z273 u38 38)⟩,⟨Z1065,(zp true [7,11,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1654,(zp true [19,21,31] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z398,(zb 53 0 (by decide)),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z398⟩,⟨Z1163,(zp true [7,35,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,35,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(zp false [5,20,24] [] 0 0 (by decide)),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [11,59] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1364,(zp true [11,28,59] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨Z2201,(zp true [28,31,35] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z139,(zb 13 5 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z139⟩,⟨(R Z984 u87 87),(zp true [28,35] [32] 0 1 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1572,(zp true [14,19,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R Z2483 u110 110),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z321,(zb 33 0 (by decide)),(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),Z321⟩,⟨Z1101,(zp true [7,14,28] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R u102 Z1769 102),(zp true [19,26,59] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2653 u56 56),(zp false [3,24,29] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z466,(m.conC 2 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),Z466⟩,⟨Z1215,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨Z2021,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),Z2021,Z2021⟩,⟨(R (R Z2969 u26 26) u62 62),(zp false [5,29,39] [] 0 0 (by decide)),(R (R Z2969 u26 26) u62 62),(R (R Z2969 u26 26) u62 62)⟩⟩,⟨⟨Z724,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R Z1410 u92 92),(zp true [11,47,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.1.1.1,(zp true [28,47,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3220 64),(zp false [9,18,20] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 2 (by decide)),(zp false [9,51,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z812,(zp true [19,21] [32] 0 1 (by decide)),Z812,Z812⟩,⟨Z1468,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z186,(zb 20 0 (by decide)),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),Z186⟩,⟨Z1005,(zp true [35,41] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1592,(zp true [14,26,28] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.1.1,(zp false [3,5,9] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z363,(zb 41 5 (by decide)),(R (zp false [18,39,53] [] 0 0 (by decide)) u118 118),Z363⟩,⟨Z1124,(zp true [7,21,47] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1853,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1853,Z1853⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (zp false [29,53,57] [] 0 0 (by decide)) u118 118),bk107.1.1.1.1.2.1⟩,⟨(R Z1275 u26 26),(zp true [11,21,26] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 Z2083 120),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 5 2 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [21,35] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1501,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1501,Z1501⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 24 3 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.1⟩,⟨(R Z1036 u92 92),(zp true [47,59] [32] 0 1 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1625,(zp true [14,35,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z386,(zb 47 4 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),Z386⟩,⟨Z1151,(zp true [7,28,41] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1883,(zp true [21,28,35] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2809 u56 56),(zp false [5,17,20] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z589,(zp true [7,62] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u90 Z1350 90),(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [26,31,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3067,(R (zp false [6,23,53] [] 0 0 (by decide)) u118 118),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z88,(zb 9 5 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),Z88⟩,⟨Z932,(zp true [26,28] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R Z1540 u26 26),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z285,(zb 29 0 (by decide)),(R (R (zp false [17,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z285⟩,⟨Z1077,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [19,21,47] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z403,(zb 53 4 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z403⟩,⟨Z1167,(zp true [7,41,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(zp true [21,38,41] [] 0 0 (by decide)),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1382,(zp true [11,31,41] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2205,(zp true [28,31,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨Z160,(zb 14 3 (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z160⟩,⟨Z989,(zp true [28,47] [16] 1 0 (by decide)),Z989,Z989⟩,⟨Z1576,(zp true [14,21,26] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z331,(zb 33 4 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),Z331⟩,⟨Z1105,(zp true [7,14,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1781,(zp true [19,28,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u120 Z2661 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z480 u26 26),(m.conC 8 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z480 u26 26)⟩,⟨(R Z1224 u56 56),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2044,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z2044,Z2044⟩,⟨(R u126 Z2973 126),(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [14,21] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1420,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨bk107.1.2.2.1.1,(zp true [31,35,47] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3255,(zp false [9,20,29] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 0 5 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨Z822,(zp true [19,47] [16] 1 0 (by decide)),Z822,Z822⟩,⟨Z1477,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk107.2.1.2.2.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z190,(zb 20 4 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z190⟩,⟨Z1009,(zp true [38,41] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1605,(zp true [14,26,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(zp false [3,5,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z372,(zb 42 4 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z372⟩,⟨Z1132,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z1132,Z1132⟩,⟨Z1862,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,19] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1281 90),(zp true [11,21,38] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 6 1 (by decide)),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk1.1.2.2.2.1.1⟩,⟨Z895,(zp true [21,47] [32] 0 1 (by decide)),Z895,Z895⟩,⟨Z1510,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1510,Z1510⟩,⟨(R u45 Z2312 45),(zp false [3,39] [40] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 26 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R Z1041 u92 92),(zp true [47,62] [32] 0 1 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u64 Z1632 64),(zp true [14,41,59] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z390,(zb 48 1 (by decide)),(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),Z390⟩,⟨Z1155,(zp true [7,31,35] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1887,(zp true [21,28,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2818 120),(zp false [5,17,29] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z596,(zp true [11,21] [32] 0 1 (by decide)),Z596,Z596⟩,⟨(R (R u90 Z1354 90) u92 92),(zp true [11,26,47] [] 0 0 (by decide)),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2172,(zp true [26,38,41] [] 0 0 (by decide)),Z2172,Z2172⟩,⟨(R Z3099 u128 128),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 11 3 (by decide)),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.2.1.1.2.2.1⟩,⟨Z958,(zp true [26,41] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u126 Z1549 126),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,29] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 5 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1093,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,20,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 54 5 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),bk1.2.2.2.2.1.2⟩,⟨Z1201,(zp true [7,47,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(zp true [21,41,47] [] 0 0 (by decide)),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1397,(zp true [11,35,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.2.2.1.1,(zp true [28,35,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z164,(zb 17 1 (by decide)),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z164⟩,⟨Z993,(zp true [28,62] [16] 1 0 (by decide)),Z993,Z993⟩,⟨Z1580,(zp true [14,21,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [20,53] [46] 0 1 (by decide)) u118 118),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(zb 35 2 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1109,(zp true [7,19,31] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,31,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2667 120),(zp false [3,29,39] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u90 Z499 90),(m.conC 0 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R u90 Z499 90)⟩,⟨Z1239,(zp true [11,14,62] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2049,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z2049,Z2049⟩,⟨(R u126 Z2984 126),(zp false [6,9,29] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z758,(zp true [14,31] [32] 0 1 (by decide)),Z758,Z758⟩,⟨Z1430,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1430,Z1430⟩,⟨(R u107 Z2241 107),(zp true [31,38,47] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3262 u128 128),(zp false [9,20,54] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
