import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s33964 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 219447) (lf 14316489177130) (lf 3589)) (node (lf 20492642436106) (lf 17479207775248) (lf 20492642436106) (lf 20492642436106)) (node (lf 61709003) (lf 7895894745720904) (lf 61709003) (lf 61709003)) (node (lf 29153899) (lf 6697143594672136) (lf 29153899) (lf 29153899))) (node (node (lf 4758337232222555140) (lf 207203) (lf 16383181627452) (lf 4758337232222555140)) (node (lf 63013041) (lf 7050088977301528) (lf 63013041) (lf 63013041)) (node (lf 15187876369) (lf 15348102357004) (lf 15187876369) (lf 15187876369)) (node (lf 32409246417) (lf 6908250365648908) (lf 32409246417) (lf 32409246417))) (node (node (lf 11415071251) (lf 12528862129176) (lf 11415071251) (lf 11415071251)) (node (lf 50688695) (lf 8739489411272734) (lf 50688695) (lf 50688695)) (node (lf 23374361) (lf 15348109172774) (lf 23374361) (lf 23374361)) (node (lf 16271600185) (lf 16377289169956) (lf 16271600185) (lf 16271600185))) (node (node (lf 42018956) (lf 17480969944128) (lf 42018956) (lf 42018956)) (node (lf 36419) (lf 7261748993757238) (lf 36419) (lf 36419)) (node (lf 118467) (lf 67223100) (lf 118467) (lf 118467)) (node (lf 201607) (lf 7330466055086116) (lf 201607) (lf 201607)))) (node (node (node (lf 99987) (lf 222127) (lf 14317294483504) (lf 99987)) (node (lf 16015885) (lf 14183613110288) (lf 16015885) (lf 16015885)) (node (lf 31864494795) (lf 8740320219015244) (lf 31864494795) (lf 31864494795)) (node (lf 62248653) (lf 16236078462984) (lf 62248653) (lf 62248653))) (node (node (lf 53288587) (lf 213361) (lf 17623379136592) (lf 53288587)) (node (lf 64320179) (lf 7473126079240216) (lf 64320179) (lf 64320179)) (node (lf 8459670569720008) (lf 34418269198) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 32407659185) (lf 7331837223405580) (lf 32407659185) (lf 32407659185))) (node (node (lf 109205) (lf 13426109218846) (lf 109205) (lf 109205)) (node (lf 49898666) (lf 14043220831272) (lf 49898666) (lf 49898666)) (node (lf 65385113) (lf 16246161070122) (lf 65385113) (lf 65385113)) (node (lf 8777846451450040) (lf 16790411339818) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 30241275545) (lf 17070935568468) (lf 30241275545) (lf 30241275545)) (node (lf 8036082504795268) (lf 8951011183467574) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64344805) (lf 34420670056) (lf 64344805) (lf 64344805)) (node (lf 199949) (lf 15964957603876) (lf 199949) (lf 199949)))) (node (node (node (lf 51712645) (lf 211277) (lf 8599304093605936) (lf 51712645)) (node (lf 62743207) (lf 17072526508048) (lf 62743207) (lf 62743207)) (node (lf 6020685853485732934) (lf 8952252160589908) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12886153764588622) (lf 10189288777740) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 9505144613903882) (lf 219513) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 8470687271) (lf 8953343619162136) (lf 8470687271) (lf 8470687271)) (node (lf 32939281045) (lf 28369829950) (lf 32939281045) (lf 32939281045)) (node (lf 25579782202468) (lf 11289068849166) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 48053911) (lf 13218609922102) (lf 48053911) (lf 48053911)) (node (lf 97975) (lf 14595394670632) (lf 97975) (lf 97975)) (node (lf 24422989) (lf 14527773057072) (lf 24422989) (lf 24422989)) (node (lf 6885977045520137278) (lf 31985818684) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10280713976038404) (lf 16513104883728) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 14114132551) (lf 8739493974675520) (lf 14114132551) (lf 14114132551)) (node (lf 64869095) (lf 7328538151626760) (lf 64869095) (lf 64869095)) (node (lf 214297) (lf 8601226628356132) (lf 214297) (lf 214297)))) (node (node (node (lf 52236935) (lf 217429) (lf 7331843128985656) (lf 52236935)) (node (lf 16380783056014) (lf 13764315336728) (lf 16380783056014) (lf 16380783056014)) (node (lf 107089) (lf 29966235656) (lf 107089) (lf 107089)) (node (lf 123505) (lf 6907425731921932) (lf 123505) (lf 123505))) (node (node (lf 6581131785) (lf 25786598928) (lf 6581131785) (lf 6581131785)) (node (lf 8668436978551958) (lf 7893827524258846) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126681) (lf 28362962980) (lf 126681) (lf 126681)) (node (lf 33354359) (lf 8385995078131732) (lf 33354359) (lf 33354359))) (node (node (lf 24872563337) (lf 17479207775267) (lf 24872563337) (lf 24872563337)) (node (lf 21998972989488) (lf 17070915889192) (lf 21998972989488) (lf 21998972989488)) (node (lf 34553045665) (lf 15972897443896) (lf 34553045665) (lf 34553045665)) (node (lf 34560926433) (lf 6696460157996068) (lf 34560926433) (lf 34560926433))) (node (node (lf 6587436553) (lf 26862440464) (lf 6587436553) (lf 6587436553)) (node (lf 28104297097) (lf 8741143242129472) (lf 28104297097) (lf 28104297097)) (node (lf 6489131342348980264) (lf 8314800089090056) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 202023) (lf 15965226039334) (lf 202023) (lf 202023))))) (node (node (node (node (lf 4650039322884967428) (lf 198973) (lf 34404333610) (lf 4650039322884967428)) (node (lf 16015915) (lf 14594320924688) (lf 16015915) (lf 16015915)) (node (lf 8247326714725514) (lf 8459669337063496) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62248651) (lf 8315624722817032) (lf 62248651) (lf 62248651))) (node (node (lf 20437077124) (lf 202089) (lf 16386402865212) (lf 20437077124)) (node (lf 10774259140674578) (lf 7894513913724952) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 15192072721) (lf 28361956366) (lf 15192072721) (lf 15192072721)) (node (lf 32409244337) (lf 8597100238495756) (lf 32409244337) (lf 32409244337))) (node (node (lf 18977855382532) (lf 13214558224408) (lf 18977855382532) (lf 18977855382532)) (node (lf 33470902967) (lf 8950870523287582) (lf 33470902967) (lf 33470902967)) (node (lf 31765065) (lf 34415135782) (lf 31765065) (lf 31765065)) (node (lf 13237654830231608) (lf 22322116646) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 10069198377858062) (lf 17481633430600) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 100933) (lf 8739492632498230) (lf 100933) (lf 100933)) (node (lf 8530729332999330) (lf 16247776925758) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 205711) (lf 8597103459721252) (lf 205711) (lf 205711)))) (node (node (node (lf 5509637) (lf 204101) (lf 16791205083184) (lf 5509637)) (node (lf 28604965) (lf 17069842143248) (lf 28604965) (lf 28604965)) (node (lf 31863445133) (lf 8953350598484044) (lf 31863445133) (lf 31863445133)) (node (lf 62245581) (lf 17617723096072) (lf 62245581) (lf 62245581))) (node (node (lf 10339228165) (lf 219505) (lf 10339228165) (lf 10339228165)) (node (lf 48581269) (lf 7473263518194712) (lf 48581269) (lf 48581269)) (node (lf 16522794081480) (lf 15348104454164) (lf 16522794081480) (lf 16522794081480)) (node (lf 9023792654426288) (lf 17620140072972) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 6565383) (lf 14594742986782) (lf 6565383) (lf 6565383)) (node (lf 17062723127) (lf 16517131430952) (lf 17062723127) (lf 17062723127)) (node (lf 47643) (lf 16795916888106) (lf 47643) (lf 47643)) (node (lf 33355371) (lf 34405957680) (lf 33355371) (lf 33355371))) (node (node (lf 59081377) (lf 17484863044704) (lf 59081377) (lf 59081377)) (node (lf 20746823) (lf 8951423500331062) (lf 20746823) (lf 20746823)) (node (lf 62245573) (lf 34422236782) (lf 62245573) (lf 62245573)) (node (lf 206095) (lf 34402760740) (lf 206095) (lf 206095)))) (node (node (node (lf 43330181) (lf 218445) (lf 8390122004863024) (lf 43330181)) (node (lf 50157223) (lf 17488066179088) (lf 50157223) (lf 50157223)) (node (lf 6020685853350202382) (lf 8742247048732768) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63299303) (lf 11703822603276) (lf 63299303) (lf 63299303))) (node (node (lf 54337163) (lf 213919) (lf 54337163) (lf 54337163)) (node (lf 5588619149531696150) (lf 13765120643102) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 16796195850388) (lf 31197053032) (lf 16796195850388) (lf 16796195850388)) (node (lf 65399539) (lf 7330463102296078) (lf 65399539) (lf 65399539))) (node (node (lf 7656974857) (lf 13768341882422) (lf 7656974857) (lf 7656974857)) (node (lf 130751) (lf 17481623703592) (lf 130751) (lf 130751)) (node (lf 48671) (lf 16246162642992) (lf 48671) (lf 48671)) (node (lf 17626476174558) (lf 34409627710) (lf 17626476174558) (lf 17626476174558))) (node (node (lf 10351222039006754) (lf 12528165338128) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 10890807817) (lf 8458293873776704) (lf 10890807817) (lf 10890807817)) (node (lf 64868007) (lf 21510518792) (lf 64868007) (lf 64868007)) (node (lf 210207) (lf 6486041387098150) (lf 210207) (lf 210207)))) (node (node (node (lf 43855495) (lf 217431) (lf 17620151607352) (lf 43855495)) (node (lf 17064489) (lf 16513104891928) (lf 17064489) (lf 17064489)) (node (lf 10892384785) (lf 14527762571272) (lf 10892384785) (lf 10892384785)) (node (lf 15195755057) (lf 8596275604768780) (lf 15195755057) (lf 15195755057))) (node (node (lf 9573450028423176) (lf 27431573520) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 8739122713) (lf 7050089782607902) (lf 8739122713) (lf 8739122713)) (node (lf 108183) (lf 15350793013284) (lf 108183) (lf 108183)) (node (lf 65400563) (lf 34398566420) (lf 65400563) (lf 65400563))) (node (node (lf 6484940155332744) (lf 13769707917376) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 34544647857) (lf 17074673999912) (lf 34544647857) (lf 34544647857)) (node (lf 17622443335840) (lf 29980392508) (lf 17622443335840) (lf 17622443335840)) (node (lf 67498689) (lf 8314941286140964) (lf 67498689) (lf 67498689))) (node (node (lf 14103629321) (lf 30089957392) (lf 14103629321) (lf 14103629321)) (node (lf 31327621769) (lf 8953898743689280) (lf 31327621769) (lf 31327621769)) (node (lf 32407670473) (lf 11425702497288) (lf 32407670473) (lf 32407670473)) (node (lf 199979) (lf 8319477040074790) (lf 199979) (lf 199979))))) (node (node (node (node (lf 83589) (lf 205119) (lf 12668021796912) (lf 83589)) (node (lf 11291149) (lf 17480549957648) (lf 11291149) (lf 11291149)) (node (lf 14651005453) (lf 8953350061613128) (lf 14651005453) (lf 14651005453)) (node (lf 61707947) (lf 12662653087752) (lf 61707947) (lf 61707947))) (node (node (lf 26883461764) (lf 200045) (lf 34421659708) (lf 26883461764)) (node (lf 63794867) (lf 7191376222523416) (lf 63794867) (lf 63794867)) (node (lf 30253883085) (lf 15347297571854) (lf 30253883085) (lf 30253883085)) (node (lf 34557254377) (lf 8316175015505932) (lf 34557254377) (lf 34557254377))) (node (node (lf 76435) (lf 14182424550424) (lf 76435) (lf 76435)) (node (lf 65368729) (lf 8740314044999710) (lf 65368729) (lf 65368729)) (node (lf 56994505) (lf 14523744937002) (lf 56994505) (lf 56994505)) (node (lf 34559355625) (lf 12117486886954) (lf 34559355625) (lf 34559355625))) (node (node (lf 15281267228310) (lf 17482170301516) (lf 15281267228310) (lf 15281267228310)) (node (lf 5840188786643076100) (lf 7895342573983798) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576901) (lf 14527778299972) (lf 27576901) (lf 27576901)) (node (lf 215971) (lf 6908803342692388) (lf 215971) (lf 215971)))) (node (node (node (lf 9705989) (lf 201031) (lf 17617733581872) (lf 9705989)) (node (lf 10562739783616524) (lf 16520352668688) (lf 10562739783616524) (lf 10562739783616524)) (node (lf 31863442061) (lf 8951426721556558) (lf 31863442061) (lf 31863442061)) (node (lf 15195756111) (lf 8317823746088968) (lf 15195756111) (lf 15195756111))) (node (node (lf 53811845) (lf 205173) (lf 53811845) (lf 53811845)) (node (lf 24742807700) (lf 7895888303269912) (lf 24742807700) (lf 24742807700)) (node (lf 108227) (lf 28364587050) (lf 108227) (lf 108227)) (node (lf 30729779) (lf 12665895809038) (lf 30729779) (lf 30729779))) (node (node (lf 14433815) (lf 17480961031198) (lf 14433815) (lf 14433815)) (node (lf 50691767) (lf 14044563013672) (lf 50691767) (lf 50691767)) (node (lf 63051) (lf 14524551819312) (lf 63051) (lf 63051)) (node (lf 131308) (lf 16242534570040) (lf 131308) (lf 131308))) (node (node (lf 20003) (lf 20411592720) (lf 20003) (lf 20003)) (node (lf 60658375) (lf 8742241411588150) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 9638996088840) (lf 60132005) (lf 60132005)) (node (lf 220433) (lf 8317002870458404) (lf 220433) (lf 220433)))) (node (node (node (lf 3936775) (lf 215375) (lf 16241715607602) (lf 3936775)) (node (lf 62750379) (lf 7188490004479000) (lf 62750379) (lf 62750379)) (node (lf 32132931215) (lf 29972566024) (lf 32132931215) (lf 32132931215)) (node (lf 34288293583) (lf 16239308101644) (lf 34288293583) (lf 34288293583))) (node (node (lf 54345359) (lf 217471) (lf 54345359) (lf 54345359)) (node (lf 25684176551) (lf 15414394376222) (lf 25684176551) (lf 25684176551)) (node (lf 48663) (lf 67217056) (lf 48663) (lf 48663)) (node (lf 65399509) (lf 16236883769358) (lf 65399509) (lf 65399509))) (node (node (lf 9857679021583368) (lf 14592978742307) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 34275683999) (lf 16520084232232) (lf 34275683999) (lf 34275683999)) (node (lf 114335) (lf 16795918460976) (lf 114335) (lf 114335)) (node (lf 17556546632894) (lf 16383194750032) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 48057991) (lf 14177439071248) (lf 48057991) (lf 48057991)) (node (lf 5912387943877872708) (lf 8458431312731200) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021223) (lf 5851894024521736) (lf 16270021223) (lf 16270021223)) (node (lf 220447) (lf 8315628749348902) (lf 220447) (lf 220447)))) (node (node (node (lf 3359904263) (lf 213345) (lf 34409577532) (lf 3359904263)) (node (lf 29655601) (lf 7049401782529048) (lf 29655601) (lf 29655601)) (node (lf 15192072783) (lf 34415120392) (lf 15192072783) (lf 15192072783)) (node (lf 15195218481) (lf 6204150601765900) (lf 15195218481) (lf 15195218481))) (node (node (lf 9575653213214728) (lf 30115938320) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 16255315481) (lf 8457464676646942) (lf 16255315481) (lf 16255315481)) (node (lf 126663) (lf 16246159497252) (lf 126663) (lf 126663)) (node (lf 66973427) (lf 12116681580580) (lf 66973427) (lf 66973427))) (node (node (lf 7612490269928584) (lf 15419385626688) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 34544644769) (lf 7190830493237302) (lf 34544644769) (lf 34544644769)) (node (lf 54887) (lf 31193878588) (lf 54887) (lf 54887)) (node (lf 34559353569) (lf 11704338502692) (lf 34559353569) (lf 34559353569))) (node (node (lf 7661177353) (lf 13218583964688) (lf 7661177353) (lf 7661177353)) (node (lf 8177095005538440) (lf 8458294947518536) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33483510473) (lf 17614501858312) (lf 33483510473) (lf 33483510473)) (node (lf 203057) (lf 8174891796815914) (lf 203057) (lf 203057))))) (node (node (node (node (lf 83591) (lf 215361) (lf 8386548592046128) (lf 83591)) (node (lf 28595725) (lf 15420031537168) (lf 28595725) (lf 28595725)) (node (lf 5984585725245949964) (lf 8458432923343948) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29678157) (lf 17616917786632) (lf 29678157) (lf 29678157))) (node (node (lf 37558923) (lf 203119) (lf 17620153180222) (lf 37558923)) (node (lf 63794867) (lf 8458013627158552) (lf 63794867) (lf 63794867)) (node (lf 32405562063) (lf 15349981936654) (lf 32405562063) (lf 32405562063)) (node (lf 34557254321) (lf 15961736378380) (lf 34557254321) (lf 34557254321))) (node (node (lf 55915157) (lf 26213896222) (lf 55915157) (lf 55915157)) (node (lf 49898666) (lf 8742238190362654) (lf 49898666) (lf 49898666)) (node (lf 65389273) (lf 14526160865322) (lf 65389273) (lf 65389273)) (node (lf 34559349433) (lf 13491876431914) (lf 34559349433) (lf 34559349433))) (node (node (lf 42286745) (lf 17070130262094) (lf 42286745) (lf 42286745)) (node (lf 30791799493) (lf 7473267544726582) (lf 30791799493) (lf 30791799493)) (node (lf 30722629) (lf 15972903735376) (lf 30722629) (lf 30722629)) (node (lf 201993) (lf 17616925126692) (lf 201993) (lf 201993)))) (node (node (node (lf 18106885) (lf 214345) (lf 8387373225773104) (lf 18106885)) (node (lf 46487183) (lf 16521157978128) (lf 46487183) (lf 46487183)) (node (lf 16245364197516) (lf 8953350866919502) (lf 16245364197516) (lf 16245364197516)) (node (lf 12886153900119142) (lf 6202226456402956) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 4165213703) (lf 213369) (lf 4165213703) (lf 4165213703)) (node (lf 32797444244) (lf 8459662894612504) (lf 32797444244) (lf 32797444244)) (node (lf 15725791765) (lf 28368257080) (lf 15725791765) (lf 15725791765)) (node (lf 16937804211378) (lf 15964430716942) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 48050839) (lf 26220194856) (lf 48050839) (lf 48050839)) (node (lf 50691767) (lf 17068231524392) (lf 50691767) (lf 50691767)) (node (lf 108235) (lf 14525357128752) (lf 108235) (lf 108235)) (node (lf 13449173917031518) (lf 26348652604) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 85667) (lf 14039194284048) (lf 85667) (lf 85667)) (node (lf 60657287) (lf 7261750335934528) (lf 60657287) (lf 60657287)) (node (lf 27577895) (lf 6202225919532040) (lf 27577895) (lf 27577895)) (node (lf 206101) (lf 17620146364452) (lf 206101) (lf 206101)))) (node (node (node (lf 18632199) (lf 206161) (lf 15967641958456) (lf 18632199)) (node (lf 62738063) (lf 8736602387921944) (lf 62738063) (lf 62738063)) (node (lf 7825252091006094) (lf 14523467587592) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 66969319) (lf 6203738284902412) (lf 66969319) (lf 66969319))) (node (node (lf 10876100109) (lf 26212315152) (lf 10876100109) (lf 10876100109)) (node (lf 33199842983) (lf 6767927609027614) (lf 33199842983) (lf 33199842983)) (node (lf 6165082517612825622) (lf 15347303339044) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 125669) (lf 21513664532) (lf 125669) (lf 125669))) (node (node (lf 24870465161) (lf 16517144830006) (lf 24870465161) (lf 24870465161)) (node (lf 8740698673) (lf 16520352668712) (lf 8740698673) (lf 8740698673)) (node (lf 24202299619416) (lf 29978818616) (lf 24202299619416) (lf 24202299619416)) (node (lf 67501761) (lf 16386952846444) (lf 67501761) (lf 67501761))) (node (node (lf 7661178405) (lf 17063668104208) (lf 7661178405) (lf 7661178405)) (node (lf 31327621831) (lf 8458843629594688) (lf 31327621831) (lf 31327621831)) (node (lf 15194165801) (lf 11288263542792) (lf 15194165801) (lf 15194165801)) (node (lf 207141) (lf 8175441015762982) (lf 207141) (lf 207141)))) (node (node (node (lf 9808650761) (lf 220075) (lf 16381571008572) (lf 9808650761)) (node (lf 15179469329) (lf 7893826718952472) (lf 15179469329) (lf 15179469329)) (node (lf 15187876425) (lf 15346491738124) (lf 15187876425) (lf 15187876425)) (node (lf 12955629020815408) (lf 17615039779852) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 39660179) (lf 33337176080) (lf 39660179) (lf 39660179)) (node (lf 16255308313) (lf 7261745772531742) (lf 16255308313) (lf 16255308313)) (node (lf 111193) (lf 34415134756) (lf 111193) (lf 111193)) (node (lf 64868023) (lf 13491071125540) (lf 64868023) (lf 64868023))) (node (node (lf 42281613) (lf 16518897262656) (lf 42281613) (lf 42281613)) (node (lf 17618139967648) (lf 8457467897872438) (lf 17618139967648) (lf 17618139967648)) (node (lf 120549) (lf 32002333756) (lf 120549) (lf 120549)) (node (lf 9059871722946752) (lf 6486041118662692) (lf 9059871722946752) (lf 9059871722946752))) (node (node (lf 14107828777) (lf 14592978742288) (lf 14107828777) (lf 14107828777)) (node (lf 104011) (lf 7895482428857416) (lf 104011) (lf 104011)) (node (lf 17073763371208) (lf 7330049980126216) (lf 17073763371208) (lf 17073763371208)) (node (lf 205107) (lf 12667216490538) (lf 205107) (lf 205107)))))) (node (node (node (node (node (lf 9733) (lf 198969) (lf 15965762910250) (lf 9733)) (node (lf 87691) (lf 13769684058128) (lf 87691) (lf 87691)) (node (lf 53843595) (lf 8458844703336520) (lf 53843595) (lf 53843595)) (node (lf 28628523) (lf 6908249828777992) (lf 28628523) (lf 28628523))) (node (node (lf 4758337233296296964) (lf 209251) (lf 16795500060732) (lf 4758337233296296964)) (node (lf 91699) (lf 7190826466705432) (lf 91699) (lf 91699)) (node (lf 15192072777) (lf 28356671500) (lf 15192072777) (lf 15192072777)) (node (lf 32409246385) (lf 7330462833860620) (lf 32409246385) (lf 32409246385))) (node (node (lf 11415071237) (lf 13424765463576) (lf 11415071237) (lf 11415071237)) (node (lf 48590489) (lf 8950595645378590) (lf 48590489) (lf 48590489)) (node (lf 25473609) (lf 15349182918694) (lf 25473609) (lf 25473609)) (node (lf 16271069753) (lf 16789606033444) (lf 16271069753) (lf 16271069753))) (node (node (lf 81439) (lf 14183098522696) (lf 81439) (lf 81439)) (node (lf 101059) (lf 7472855227863094) (lf 101059) (lf 101059)) (node (lf 124651) (lf 14526166108222) (lf 124651) (lf 124651)) (node (lf 201987) (lf 8174890991509540) (lf 201987) (lf 201987)))) (node (node (node (lf 6836920372497540) (lf 198981) (lf 15966568216624) (lf 6836920372497540)) (node (lf 28604977) (lf 14595931543568) (lf 28604977) (lf 28604977)) (node (lf 28105348749) (lf 8951426453121100) (lf 28105348749) (lf 28105348749)) (node (lf 63298277) (lf 16373517940744) (lf 63298277) (lf 63298277))) (node (node (lf 53302923) (lf 215409) (lf 17623916009552) (lf 53302923)) (node (lf 47008405) (lf 7895338547451928) (lf 47008405) (lf 47008405)) (node (lf 15421268400328) (lf 15346493835284) (lf 15421268400328) (lf 15421268400328)) (node (lf 34557239985) (lf 8316999649232908) (lf 34557239985) (lf 34557239985))) (node (node (lf 55913093) (lf 13770109259806) (lf 55913093) (lf 55913093)) (node (lf 82870333) (lf 14180660309032) (lf 82870333) (lf 82870333)) (node (lf 47699) (lf 16247771682858) (lf 47699) (lf 47699)) (node (lf 9024343482937528) (lf 12668048011312) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 30249665183) (lf 16522781974624) (lf 30249665183) (lf 30249665183)) (node (lf 8036632260609156) (lf 7895892329801782) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196997) (lf 16799286225004) (lf 61196997) (lf 61196997)) (node (lf 203021) (lf 16239836559396) (lf 203021) (lf 203021)))) (node (node (node (lf 39131781) (lf 212301) (lf 17620149510192) (lf 39131781)) (node (lf 50160271) (lf 17484844941328) (lf 50160271) (lf 50160271)) (node (lf 6020121941324106766) (lf 8742245438120020) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409245391) (lf 8313701114325004) (lf 32409245391) (lf 32409245391))) (node (node (lf 9505144613903878) (lf 221561) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 7664848407) (lf 8953893374980120) (lf 7664848407) (lf 7664848407)) (node (lf 16796599297220) (lf 29980442686) (lf 16796599297220) (lf 16796599297220)) (node (lf 25579378755668) (lf 17614234994702) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 48049799) (lf 13426115510326) (lf 48049799) (lf 48049799)) (node (lf 50163359) (lf 15420031537192) (lf 50163359) (lf 50163359)) (node (lf 49759) (lf 15352406777904) (lf 49759) (lf 49759)) (node (lf 34560929519) (lf 32791128124) (lf 34560929519) (lf 34560929519))) (node (node (lf 30644978820) (lf 17062862794768) (lf 30644978820) (lf 30644978820)) (node (lf 10890808841) (lf 8950600208781376) (lf 10890808841) (lf 10890808841)) (node (lf 61198023) (lf 11291504691208) (lf 61198023) (lf 61198023)) (node (lf 217369) (lf 17623904475172) (lf 217369) (lf 217369)))) (node (node (node (lf 39657095) (lf 221525) (lf 17618540988472) (lf 39657095)) (node (lf 16380783053966) (lf 14039194292248) (lf 16380783053966) (lf 16380783053966)) (node (lf 10892384841) (lf 15349980363784) (lf 10892384841) (lf 10892384841)) (node (lf 15195757161) (lf 7329638200133644) (lf 15195757161) (lf 15195757161))) (node (node (lf 10876099081) (lf 25812566032) (lf 10876099081) (lf 10876099081)) (node (lf 8668436843023510) (lf 8456777481874462) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111255) (lf 29973575716) (lf 111255) (lf 111255)) (node (lf 31780407) (lf 7331013663420436) (lf 31780407) (lf 31780407))) (node (node (lf 29167530633) (lf 17479207781942) (lf 29167530633) (lf 29167530633)) (node (lf 25954185905) (lf 16522768597032) (lf 25954185905) (lf 25954185905)) (node (lf 17622443339984) (lf 16385214307384) (lf 17622443339984) (lf 17622443339984)) (node (lf 34560926401) (lf 6907566392101924) (lf 34560926401) (lf 34560926401))) (node (node (lf 14105727527) (lf 27400359952) (lf 14105727527) (lf 14105727527)) (node (lf 31325522569) (lf 8952249476235328) (lf 31325522569) (lf 31325522569)) (node (lf 6489412817325690920) (lf 17614233421832) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 204071) (lf 16240104994854) (lf 204071) (lf 204071))))) (node (node (node (node (lf 69253) (lf 199997) (lf 8319477576945706) (lf 69253)) (node (lf 12867085) (lf 15418957791248) (lf 12867085) (lf 12867085)) (node (lf 105037) (lf 8741144315871304) (lf 105037) (lf 105037)) (node (lf 62248619) (lf 8385993467518984) (lf 62248619) (lf 62248619))) (node (node (lf 13764332424324) (lf 204137) (lf 34420609084) (lf 13764332424324)) (node (lf 21043474088978) (lf 8457463871340568) (lf 21043474088978) (lf 21043474088978)) (node (lf 6056784125626454032) (lf 29972569102) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34557255377) (lf 17615845089292) (lf 34557255377) (lf 34557255377))) (node (node (lf 18977856170500) (lf 13426107645976) (lf 18977856170500) (lf 18977856170500)) (node (lf 33468804761) (lf 7895476791712798) (lf 33468804761) (lf 33468804761)) (node (lf 23368217) (lf 34418281510) (lf 23368217) (lf 23368217)) (node (lf 13237654827085880) (lf 15965240741926) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 10069198377856014) (lf 14595952257100) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 11428729413) (lf 8950598866604086) (lf 11428729413) (lf 11428729413)) (node (lf 117349) (lf 16385215880254) (lf 117349) (lf 117349)) (node (lf 206083) (lf 17615851380772) (lf 206083) (lf 206083)))) (node (node (node (lf 9703941) (lf 206149) (lf 34405906480) (lf 9703941)) (node (lf 28592653) (lf 17482160576528) (lf 28592653) (lf 28592653)) (node (lf 31864494789) (lf 8953900354302028) (lf 31864494789) (lf 31864494789)) (node (lf 16524545476812) (lf 7331836686534664) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 20193805) (lf 199029) (lf 20193805) (lf 20193805)) (node (lf 64320165) (lf 7895475986406424) (lf 64320165) (lf 64320165)) (node (lf 16522794080456) (lf 28363014180) (lf 16522794080456) (lf 16522794080456)) (node (lf 9023792653377712) (lf 8601223407130636) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 14430743) (lf 15419376713758) (lf 14430743) (lf 14430743)) (node (lf 17062723103) (lf 17066889341992) (lf 17062723103) (lf 17062723103)) (node (lf 42571) (lf 34415137834) (lf 42571) (lf 42571)) (node (lf 67496685) (lf 23932729394) (lf 67496685) (lf 67496685))) (node (node (lf 30249665177) (lf 17074693664880) (lf 30249665177) (lf 30249665177)) (node (lf 20745735) (lf 8459666921144374) (lf 20745735) (lf 20745735)) (node (lf 62245541) (lf 34422242926) (lf 62245541) (lf 62245541)) (node (lf 211217) (lf 8316590553594916) (lf 211217) (lf 211217)))) (node (node (node (lf 51718789) (lf 221517) (lf 8601228238968880) (lf 51718789)) (node (lf 44912271) (lf 10878088920088) (lf 44912271) (lf 44912271)) (node (lf 28105873095) (lf 8953353282838624) (lf 28105873095) (lf 28105873095)) (node (lf 34288819919) (lf 12116139466764) (lf 34288819919) (lf 34288819919))) (node (node (lf 41754247) (lf 210303) (lf 41754247) (lf 41754247)) (node (lf 5588619561984085014) (lf 14039999598622) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45639) (lf 31733923948) (lf 45639) (lf 45639)) (node (lf 64349909) (lf 13488094214158) (lf 64349909) (lf 64349909))) (node (node (lf 9855475836790792) (lf 14180660309027) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 66944671) (lf 14183613110312) (lf 66944671) (lf 66944671)) (node (lf 115423) (lf 16247773255728) (lf 115423) (lf 115423)) (node (lf 17626476166334) (lf 16244145182788) (lf 17626476166334) (lf 17626476166334))) (node (node (lf 10351220159693830) (lf 13215362726928) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14116229701) (lf 8950875086690368) (lf 14116229701) (lf 14116229701)) (node (lf 60657319) (lf 14315161690120) (lf 60657319) (lf 60657319)) (node (lf 215327) (lf 12116923801638) (lf 215327) (lf 215327)))) (node (node (node (lf 52252295) (lf 218455) (lf 8319479455993912) (lf 52252295)) (node (lf 12866065) (lf 17062862802968) (lf 12866065) (lf 12866065)) (node (lf 13040393801) (lf 14311929716744) (lf 13040393801) (lf 13040393801)) (node (lf 15195742769) (lf 17614234470412) (lf 15195742769) (lf 15195742769))) (node (node (lf 9575649051678728) (lf 28496930832) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 16257413687) (lf 7261196016713758) (lf 16257413687) (lf 16257413687)) (node (lf 114375) (lf 14527769911332) (lf 114375) (lf 114375)) (node (lf 66974455) (lf 17618531551252) (lf 66974455) (lf 66974455))) (node (node (lf 7610840062175368) (lf 13769684059712) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 34544647841) (lf 17486992433192) (lf 34544647841) (lf 34544647841)) (node (lf 52837) (lf 29981968444) (lf 52837) (lf 52837)) (node (lf 67494625) (lf 17614509198372) (lf 67494625) (lf 67494625))) (node (node (lf 7663276581) (lf 32241635344) (lf 7663276581) (lf 7663276581)) (node (lf 31329718921) (lf 7262026287585352) (lf 31329718921) (lf 31329718921)) (node (lf 33481412297) (lf 7329775102217224) (lf 33481412297) (lf 33481412297)) (node (lf 208171) (lf 6486041923969066) (lf 208171) (lf 208171))))) (node (node (node (node (lf 99973) (lf 209815) (lf 7331017421516848) (lf 99973)) (node (lf 28595749) (lf 14045636759568) (lf 28595749) (lf 28595749)) (node (lf 14649952781) (lf 8953899817431112) (lf 14649952781) (lf 14649952781)) (node (lf 16386972554410) (lf 7331012052807688) (lf 16386972554410) (lf 16386972554410))) (node (node (lf 3938827) (lf 207213) (lf 34422185020) (lf 3938827)) (node (lf 91795) (lf 7261744967225368) (lf 91795) (lf 91795)) (node (lf 32401366733) (lf 14523469160462) (lf 32401366733) (lf 32401366733)) (node (lf 32408720081) (lf 13075507345420) (lf 32408720081) (lf 32408720081))) (node (node (lf 55913107) (lf 16514591809560) (lf 55913107) (lf 55913107)) (node (lf 33470902937) (lf 8459663699918878) (lf 33470902937) (lf 33470902937)) (node (lf 65385173) (lf 14524550246442) (lf 65385173) (lf 65385173)) (node (lf 34559355609) (lf 12254925841450) (lf 34559355609) (lf 34559355609))) (node (node (lf 15281267228302) (lf 17482178690124) (lf 15281267228302) (lf 15281267228302)) (node (lf 5840189336398889988) (lf 8458292531599414) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27576869) (lf 16797534316612) (lf 27576869) (lf 27576869)) (node (lf 222127) (lf 7331015810904100) (lf 222127) (lf 222127)))) (node (node (node (lf 18094597) (lf 206151) (lf 7331842055243824) (lf 18094597)) (node (lf 10562741394229260) (lf 17070110579728) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 16245767640260) (lf 8459670142369870) (lf 16245767640260) (lf 16245767640260)) (node (lf 17075330663) (lf 8388192490790920) (lf 17075330663) (lf 17075330663))) (node (node (lf 27417449604) (lf 207221) (lf 27417449604) (lf 27417449604)) (node (lf 32797451428) (lf 8458838260885528) (lf 32797451428) (lf 32797451428)) (node (lf 124627) (lf 29975199786) (lf 124627) (lf 124627)) (node (lf 64875251) (lf 21512091662) (lf 64875251) (lf 64875251))) (node (node (lf 40185491) (lf 24441802787) (lf 40185491) (lf 40185491)) (node (lf 99007) (lf 14182002491432) (lf 99007) (lf 99007)) (node (lf 38427) (lf 15349185540144) (lf 38427) (lf 38427)) (node (lf 125164) (lf 16379973524536) (lf 125164) (lf 125164))) (node (node (lf 22051) (lf 12527360028688) (lf 22051) (lf 22051)) (node (lf 52792967) (lf 8953347645694006) (lf 52792967) (lf 52792967)) (node (lf 118375) (lf 7327988395808776) (lf 118375) (lf 118375)) (node (lf 198933) (lf 17618535745572) (lf 198933) (lf 198933)))) (node (node (node (lf 10228231) (lf 216399) (lf 34406430770) (lf 10228231)) (node (lf 62740111) (lf 7258858749180952) (lf 62740111) (lf 62740111)) (node (lf 27836386959) (lf 15346490689544) (lf 27836386959) (lf 27836386959)) (node (lf 66969323) (lf 16376747056140) (lf 66969323) (lf 66969323))) (node (node (lf 14177456166022) (lf 219519) (lf 14177456166022) (lf 14177456166022)) (node (lf 24878337687) (lf 16513910198302) (lf 24878337687) (lf 24878337687)) (node (lf 60999) (lf 67223200) (lf 60999) (lf 60999)) (node (lf 127733) (lf 34396993550) (lf 127733) (lf 127733))) (node (node (lf 9857679021582344) (lf 14592978748982) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 66944671) (lf 17069842143272) (lf 66944671) (lf 66944671)) (node (lf 115297) (lf 16797529073712) (lf 115297) (lf 115297)) (node (lf 67501817) (lf 34414346320) (lf 67501817) (lf 67501817))) (node (node (lf 60649127) (lf 14589757504528) (lf 60649127) (lf 60649127)) (node (lf 5911824443228325896) (lf 8739906291539008) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16270021221) (lf 5992631513925640) (lf 16270021221) (lf 16270021221)) (node (lf 198949) (lf 17615851905062) (lf 198949) (lf 198949)))) (node (node (node (lf 3359904261) (lf 215393) (lf 14319978842172) (lf 3359904261)) (node (lf 29647377) (lf 7190139271932952) (lf 29647377) (lf 29647377)) (node (lf 13040393745) (lf 34418266120) (lf 13040393745) (lf 13040393745)) (node (lf 15194169905) (lf 6485625580573708) (lf 15194169905) (lf 15194169905))) (node (node (lf 75283) (lf 32255041552) (lf 75283) (lf 75283)) (node (lf 8739115545) (lf 8738939655454750) (lf 8739115545) (lf 8739115545)) (node (lf 102039) (lf 16247770109988) (lf 102039) (lf 102039)) (node (lf 64874167) (lf 12666437398564) (lf 64874167) (lf 64874167))) (node (node (lf 7612490269927560) (lf 16518473613347) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 34544640673) (lf 7261199237939254) (lf 34544640673) (lf 34544640673)) (node (lf 58983) (lf 31197024316) (lf 58983) (lf 58983)) (node (lf 34559353537) (lf 7330053738222628) (lf 34559353537) (lf 34559353537))) (node (node (lf 14107824677) (lf 13768341875728) (lf 14107824677) (lf 14107824677)) (node (lf 8177644761352328) (lf 8739769926326344) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8742248285587656) (lf 6204150064894984) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 207153) (lf 8315629286219818) (lf 207153) (lf 207153))))) (node (node (node (node (lf 99975) (lf 217409) (lf 17616928272432) (lf 99975)) (node (lf 16015909) (lf 16519547359248) (lf 16015909) (lf 16015909)) (node (lf 5984586550283113484) (lf 8951014136257612) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12814822679300172) (lf 13487288907784) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 44898955) (lf 205711) (lf 8177094309748804) (lf 44898955)) (node (lf 63792787) (lf 8739488605966360) (lf 63792787) (lf 63792787)) (node (lf 30253882057) (lf 15352397864974) (lf 30253882057) (lf 30253882057)) (node (lf 32408707761) (lf 16236615333900) (lf 32408707761) (lf 32408707761))) (node (node (lf 40184453) (lf 12528863702046) (lf 40184453) (lf 40184453)) (node (lf 97458) (lf 8953344424468510) (lf 97458) (lf 97458)) (node (lf 59093657) (lf 14527771484202) (lf 59093657) (lf 59093657)) (node (lf 33481405113) (lf 14316510158890) (lf 33481405113) (lf 33481405113))) (node (node (lf 50676383) (lf 17482447125582) (lf 50676383) (lf 50676383)) (node (lf 28641168005) (lf 7895480012938294) (lf 28641168005) (lf 28641168005)) (node (lf 30722597) (lf 16385220598864) (lf 30722597) (lf 30722597)) (node (lf 206089) (lf 13078728570916) (lf 206089) (lf 206089)))) (node (node (node (lf 37032581) (lf 216393) (lf 17618538891312) (lf 37032581)) (node (lf 62743211) (lf 17070915889168) (lf 62743211) (lf 62743211)) (node (lf 16245767637132) (lf 8953900622737486) (lf 16245767637132) (lf 16245767637132)) (node (lf 12885191691914318) (lf 9776971914252) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 10611335695) (lf 214393) (lf 10611335695) (lf 10611335695)) (node (lf 93751) (lf 8741137873420312) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 29978869816) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 125557) (lf 16239308625934) (lf 125557) (lf 125557))) (node (node (lf 41758355) (lf 30115938344) (lf 41758355) (lf 41758355)) (node (lf 25954184863) (lf 17480549957672) (lf 25954184863) (lf 25954184863)) (node (lf 58303690) (lf 15349990849584) (lf 58303690) (lf 58303690)) (node (lf 13449173917023294) (lf 27959271484) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 87715) (lf 14176633761808) (lf 87715) (lf 87715)) (node (lf 102985) (lf 7472856570040384) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 9776435043336) (lf 29150759) (lf 29150759)) (node (lf 208149) (lf 8319476771639332) (lf 208149) (lf 208149)))) (node (node (node (lf 37556871) (lf 211285) (lf 16242520913976) (lf 37556871)) (node (lf 62750351) (lf 8947708622027800) (lf 62750351) (lf 62750351)) (node (lf 8389164252632206) (lf 15348101308424) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 62770895) (lf 6485213263710220) (lf 62770895) (lf 62770895))) (node (node (lf 6581132809) (lf 26213891088) (lf 6581132809) (lf 6581132809)) (node (lf 6697699689188502) (lf 7049402587835422) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111315) (lf 14523474927652) (lf 111315) (lf 111315)) (node (lf 125653) (lf 12114507882516) (lf 125653) (lf 125653))) (node (node (lf 21649238665) (lf 16518894641206) (lf 21649238665) (lf 21649238665)) (node (lf 8740696625) (lf 17070110579752) (lf 8740696625) (lf 8740696625)) (node (lf 24202299619408) (lf 15349992946744) (lf 24202299619408) (lf 24202299619408)) (node (lf 34560930545) (lf 6203878945082404) (lf 34560930545) (lf 34560930545))) (node (node (lf 5513169417) (lf 17475986537488) (lf 5513169417) (lf 5513169417)) (node (lf 28104298121) (lf 8740318608402496) (lf 28104298121) (lf 28104298121)) (node (lf 16267907625) (lf 6907425195051016) (lf 16267907625) (lf 16267907625)) (node (lf 208165) (lf 8316178505166886) (lf 208165) (lf 208165)))) (node (node (node (lf 9808654857) (lf 221537) (lf 34411153468) (lf 9808654857)) (node (lf 15183667729) (lf 8456776676568088) (lf 15183667729) (lf 15183667729)) (node (lf 10891858449) (lf 14522663326732) (lf 10891858449) (lf 10891858449)) (node (lf 12955628752379952) (lf 6486037897437196) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 47000211) (lf 34134096912) (lf 47000211) (lf 47000211)) (node (lf 10981929802813464) (lf 7472852006637598) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 25473621) (lf 34418280484) (lf 25473621) (lf 25473621)) (node (lf 8953906156129462) (lf 14315704852516) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 82068) (lf 17068653080640) (lf 82068) (lf 82068)) (node (lf 17618139963552) (lf 8738942876680246) (lf 17618139963552) (lf 17618139963552)) (node (lf 124645) (lf 67151420) (lf 124645) (lf 124645)) (node (lf 197891) (lf 12116655366180) (lf 197891) (lf 197891))) (node (node (lf 14105727497) (lf 15417615608848) (lf 14105727497) (lf 14105727497)) (node (lf 20748875) (lf 8458432386473032) (lf 20748875) (lf 20748875)) (node (lf 17074703682760) (lf 17615038731272) (lf 17074703682760) (lf 17074703682760)) (node (lf 207155) (lf 8316179042037802) (lf 207155) (lf 207155)))))) (node (node (node (node (node (lf 5639) (lf 201017) (lf 16240641865770) (lf 5639)) (node (lf 120491) (lf 14044563013648) (lf 120491) (lf 120491)) (node (lf 61710027) (lf 8740319682144328) (lf 61710027) (lf 61710027)) (node (lf 29152811) (lf 7330462296989704) (lf 29152811) (lf 29152811))) (node (node (lf 27017941639) (lf 199017) (lf 34414305340) (lf 27017941639)) (node (lf 21035421025298) (lf 7261195211407384) (lf 21035421025298) (lf 21035421025298)) (node (lf 13040390673) (lf 29967284236) (lf 13040390673) (lf 13040390673)) (node (lf 34557255401) (lf 8174887770284044) (lf 34557255401) (lf 34557255401))) (node (node (lf 18969802318852) (lf 13214557423128) (lf 18969802318852) (lf 18969802318852)) (node (lf 65368759) (lf 7473126884546590) (lf 65368759) (lf 65368759)) (node (lf 31769177) (lf 15349988228134) (lf 31769177) (lf 31769177)) (node (lf 13237654830239832) (lf 11704633152550) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 10069194215795726) (lf 15420049113160) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 102083) (lf 7895067696074806) (lf 102083) (lf 102083)) (node (lf 120515) (lf 15352410447934) (lf 120515) (lf 120515)) (node (lf 203659) (lf 8315628480913444) (lf 203659) (lf 203659)))) (node (node (node (lf 68101) (lf 200005) (lf 16241447172144) (lf 68101)) (node (lf 28598797) (lf 15420568410128) (lf 28598797) (lf 28598797)) (node (lf 31863445189) (lf 8459669873934412) (lf 31863445189) (lf 31863445189)) (node (lf 32408718029) (lf 34395420680) (lf 32408718029) (lf 32408718029))) (node (node (lf 72205) (lf 216433) (lf 17624184446032) (lf 72205)) (node (lf 64317093) (lf 8458288505067544) (lf 64317093) (lf 64317093)) (node (lf 16520780028104) (lf 14522665423892) (lf 16520780028104) (lf 16520780028104)) (node (lf 9023792654438576) (lf 17618529454092) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 77335) (lf 14044987168798) (lf 77335) (lf 77335)) (node (lf 97855) (lf 14592978742312) (lf 97855) (lf 97855)) (node (lf 47691) (lf 16383600024618) (lf 47691) (lf 47691)) (node (lf 9024343214502072) (lf 23664293936) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 50676377) (lf 16522790363232) (lf 50676377) (lf 50676377)) (node (lf 8036632797480068) (lf 8458842287417398) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196965) (lf 34421712492) (lf 61196965) (lf 61196965)) (node (lf 197903) (lf 16377276037156) (lf 197903) (lf 197903)))) (node (node (node (lf 43326085) (lf 215373) (lf 8319478382252080) (lf 43326085)) (node (lf 62750385) (lf 17074673999888) (lf 62750385) (lf 62750385)) (node (lf 6020685853485732878) (lf 8953351672225876) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63299307) (lf 11291505739788) (lf 63299307) (lf 63299307))) (node (node (lf 41754251) (lf 199555) (lf 41754251) (lf 41754251)) (node (lf 15986880039) (lf 12528165343262) (lf 15986880039) (lf 15986880039)) (node (lf 14872050501780) (lf 28374548560) (lf 14872050501780) (lf 14872050501780)) (node (lf 25579782195284) (lf 11701385712654) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 78361) (lf 13768341875747) (lf 78361) (lf 78361)) (node (lf 66944695) (lf 16519547359272) (lf 66944695) (lf 66944695)) (node (lf 48719) (lf 15971284734000) (lf 48719) (lf 48719)) (node (lf 34560929471) (lf 67190844) (lf 34560929471) (lf 34560929471))) (node (node (lf 85543) (lf 17475181228048) (lf 85543) (lf 85543)) (node (lf 14112034313) (lf 7473131447949376) (lf 14112034313) (lf 14112034313)) (node (lf 61197991) (lf 11703821554696) (lf 61197991) (lf 61197991)) (node (lf 218393) (lf 17624172911652) (lf 218393) (lf 218393)))) (node (node (node (lf 43851399) (lf 210263) (lf 8317830188539960) (lf 43851399)) (node (lf 16380781481102) (lf 14588952203288) (lf 16380781481102) (lf 16380781481102)) (node (lf 13040393805) (lf 15350785673224) (lf 13040393805) (lf 13040393805)) (node (lf 15195757137) (lf 8174063136557068) (lf 15195757137) (lf 15195757137))) (node (node (lf 10884489741) (lf 25787400208) (lf 10884489741) (lf 10884489741)) (node (lf 94777) (lf 8738252460682270) (lf 94777) (lf 94777)) (node (lf 108231) (lf 14525353983012) (lf 108231) (lf 108231)) (node (lf 33353331) (lf 14313536387092) (lf 33353331) (lf 33353331))) (node (node (lf 29173826201) (lf 17480967322678) (lf 29173826201) (lf 29173826201)) (node (lf 25954185889) (lf 17072526508072) (lf 25954185889) (lf 25954185889)) (node (lf 15491735330976) (lf 34415145016) (lf 15491735330976) (lf 15491735330976)) (node (lf 67498737) (lf 7329778860313636) (lf 67498737) (lf 67498737))) (node (node (lf 7661178377) (lf 27669319696) (lf 7661178377) (lf 7661178377)) (node (lf 31329723081) (lf 8742242753765440) (lf 31329723081) (lf 31329723081)) (node (lf 6489413298765205544) (lf 6203875186985992) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 207143) (lf 34403285030) (lf 207143) (lf 207143))))) (node (node (node (node (lf 71301) (lf 203069) (lf 8601227433662506) (lf 71301)) (node (lf 28598827) (lf 16518473613328) (lf 28598827) (lf 28598827)) (node (lf 14651005509) (lf 8952250549977160) (lf 14651005509) (lf 14651005509)) (node (lf 62772939) (lf 17615844040712) (lf 62772939) (lf 62772939))) (node (node (lf 26879528068) (lf 207209) (lf 16386939738172) (lf 26879528068)) (node (lf 93875) (lf 8738938850148376) (lf 93875) (lf 93875)) (node (lf 6056785156821784592) (lf 15346492262414) (lf 6056785156821784592) (lf 6056785156821784592)) (node (lf 34557255345) (lf 12663189958668) (lf 34557255345) (lf 34557255345))) (node (node (lf 40184467) (lf 13765812719640) (lf 40184467) (lf 40184467)) (node (lf 50688665) (lf 8458426749328414) (lf 50688665) (lf 50688665)) (node (lf 31765017) (lf 14523476500522) (lf 31765017) (lf 31765017)) (node (lf 13237654558650424) (lf 16240118650918) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 5155429569463331854) (lf 14595960645708) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 10353936901) (lf 7262023871666230) (lf 10353936901) (lf 10353936901)) (node (lf 28627557) (lf 34415148094) (lf 28627557) (lf 28627557)) (node (lf 207763) (lf 12666411184164) (lf 207763) (lf 207763)))) (node (node (node (lf 18092549) (lf 209221) (lf 7331429738380336) (lf 18092549)) (node (lf 28604941) (lf 14596199980048) (lf 28604941) (lf 28604941)) (node (lf 28105345677) (lf 8458845508642894) (lf 28105345677) (lf 28105345677)) (node (lf 122479) (lf 17618528405512) (lf 122479) (lf 122479))) (node (node (lf 9434636550935556) (lf 200053) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 64320149) (lf 8458425944022040) (lf 64320149) (lf 64320149)) (node (lf 43603) (lf 29973626916) (lf 43603) (lf 43603)) (node (lf 9023792384942256) (lf 11291506264078) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 8138259) (lf 16518888349726) (lf 8138259) (lf 8138259)) (node (lf 17062194719) (lf 17479207775272) (lf 17062194719) (lf 17062194719)) (node (lf 63059) (lf 34418283562) (lf 63059) (lf 63059)) (node (lf 67234028) (lf 24738035768) (lf 67234028) (lf 67234028))) (node (node (lf 15418974878872) (lf 17488084270200) (lf 15418974878872) (lf 15418974878872)) (node (lf 5876288089845695494) (lf 8741141899952182) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64342725) (lf 5005819820644360) (lf 64342725) (lf 64342725)) (node (lf 215313) (lf 7331840444631076) (lf 215313) (lf 215313)))) (node (node (node (lf 51726981) (lf 210255) (lf 17623907620912) (lf 51726981)) (node (lf 62740135) (lf 6766277536267288) (lf 62740135) (lf 62740135)) (node (lf 32132931275) (lf 8953903038656608) (lf 32132931275) (lf 32132931275)) (node (lf 66970351) (lf 12665895284748) (lf 66970351) (lf 66970351))) (node (node (lf 27824823943) (lf 211867) (lf 27824823943) (lf 27824823943)) (node (lf 5588619561848556566) (lf 14177439076382) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 61017) (lf 31999213678) (lf 61017) (lf 61017)) (node (lf 125683) (lf 14312731080718) (lf 125683) (lf 125683))) (node (node (lf 9857674860046344) (lf 14180660315702) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50163359) (lf 14595931543592) (lf 50163359) (lf 50163359)) (node (lf 114383) (lf 16383601597488) (lf 114383) (lf 114383)) (node (lf 17626474069182) (lf 15970877886544) (lf 17626474069182) (lf 17626474069182))) (node (node (lf 5299825683971458054) (lf 13765120637968) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14112033289) (lf 7473268886903872) (lf 14112033289) (lf 14112033289)) (node (lf 8671741968485542) (lf 16239307053064) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 217375) (lf 7330466323521574) (lf 217375) (lf 217375)))) (node (node (node (lf 6977933276680327) (lf 207763) (lf 17623909718072) (lf 6977933276680327)) (node (lf 29647401) (lf 17475181236248) (lf 29647401) (lf 29647401)) (node (lf 15187877449) (lf 15352396292104) (lf 15187877449) (lf 15187877449)) (node (lf 15195230801) (lf 6203875723856908) (lf 15195230801) (lf 15195230801))) (node (node (lf 9575653213215756) (lf 28505319440) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 7664849433) (lf 7472302250819614) (lf 7664849433) (lf 7664849433)) (node (lf 126687) (lf 15352403632164) (lf 126687) (lf 126687)) (node (lf 65400551) (lf 11429486808100) (lf 65400551) (lf 65400551))) (node (node (lf 7612490269928596) (lf 14182435036224) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 25952608929) (lf 17488066179112) (lf 25952608929) (lf 25952608929)) (node (lf 54885) (lf 28374507580) (lf 54885) (lf 54885)) (node (lf 67494593) (lf 6204153822991396) (lf 67494593) (lf 67494593))) (node (node (lf 6587435529) (lf 33317474320) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701663940) (lf 7473132521691208) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32407669449) (lf 8174200038640648) (lf 32407669449) (lf 32407669449)) (node (lf 212269) (lf 12117460672554) (lf 212269) (lf 212269))))) (node (node (node (node (lf 71303) (lf 211265) (lf 8175442357940272) (lf 71303)) (node (lf 16012813) (lf 14183076237328) (lf 16012813) (lf 16012813)) (node (lf 5984586550283113540) (lf 7473270497516620) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 121453) (lf 8175436989231112) (lf 121453) (lf 121453))) (node (node (lf 11278859) (lf 197999) (lf 34423760956) (lf 11278859)) (node (lf 124595) (lf 7472851201331224) (lf 124595) (lf 124595)) (node (lf 30253883081) (lf 15348102881294) (lf 30253883081) (lf 30253883081)) (node (lf 32408720049) (lf 13487825778700) (lf 32408720049) (lf 32408720049))) (node (node (lf 40184453) (lf 16518886776856) (lf 40184453) (lf 40184453)) (node (lf 17068248624280) (lf 8741138678726686) (lf 17068248624280) (lf 17068248624280)) (node (lf 56994457) (lf 28364535850) (lf 56994457) (lf 56994457)) (node (lf 33484559065) (lf 12667242704938) (lf 33484559065) (lf 33484559065))) (node (node (lf 7824008820894862) (lf 14596229081166) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 5840189336935760900) (lf 8739767510407222) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625477) (lf 34415151172) (lf 28625477) (lf 28625477)) (node (lf 198921) (lf 8175440747327524) (lf 198921) (lf 198921)))) (node (node (node (lf 9710085) (lf 209223) (lf 8176266991667248) (lf 9710085)) (node (lf 46487207) (lf 17482429013008) (lf 46487207) (lf 46487207)) (node (lf 14321218848908) (lf 8741145121177678) (lf 14321218848908) (lf 14321218848908)) (node (lf 15195754063) (lf 8599298724896776) (lf 15195754063) (lf 15195754063))) (node (node (lf 73231) (lf 203659) (lf 73231) (lf 73231)) (node (lf 32797451412) (lf 8740313239693336) (lf 32797451412) (lf 32797451412)) (node (lf 108179) (lf 28366159920) (lf 108179) (lf 108179)) (node (lf 64349875) (lf 13490529536014) (lf 64349875) (lf 64349875))) (node (node (lf 41759383) (lf 24470383656) (lf 41759383) (lf 41759383)) (node (lf 50691743) (lf 15418957791272) (lf 50691743) (lf 50691743)) (node (lf 63003) (lf 28366108720) (lf 63003) (lf 63003)) (node (lf 67234028) (lf 34408054840) (lf 67234028) (lf 67234028))) (node (node (lf 26147) (lf 13214557417488) (lf 26147) (lf 26147)) (node (lf 60661447) (lf 8953897401511990) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 17611012184072) (lf 29151847) (lf 29151847)) (node (lf 199957) (lf 8177090014781476) (lf 199957) (lf 199957)))) (node (node (node (lf 18616839) (lf 221519) (lf 13081412925496) (lf 18616839)) (node (lf 50155151) (lf 7892177451498520) (lf 50155151) (lf 50155151)) (node (lf 32132404879) (lf 15346759126024) (lf 32132404879) (lf 32132404879)) (node (lf 62772943) (lf 5851894561392652) (lf 62772943) (lf 62772943))) (node (node (lf 2285640201) (lf 221567) (lf 2285640201) (lf 2285640201)) (node (lf 33200369319) (lf 17063668109342) (lf 33200369319) (lf 33200369319)) (node (lf 36375) (lf 15346766466084) (lf 36375) (lf 36375)) (node (lf 65399525) (lf 17620140597262) (lf 65399525) (lf 65399525))) (node (node (lf 21649239689) (lf 15417633194038) (lf 21649239689) (lf 21649239689)) (node (lf 98881) (lf 17482160576552) (lf 98881) (lf 98881)) (node (lf 12391577405141072) (lf 34415140912) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 67501809) (lf 16248977021032) (lf 67501809) (lf 67501809))) (node (node (lf 15829951136902) (lf 15414394371088) (lf 15829951136902) (lf 15829951136902)) (node (lf 5912387943877872648) (lf 8951012525644864) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16270021193) (lf 6203737748031496) (lf 16270021193) (lf 16270021193)) (node (lf 199973) (lf 12666679619622) (lf 199973) (lf 199973)))) (node (node (node (lf 5509489161) (lf 217441) (lf 15969252575292) (lf 5509489161)) (node (lf 8737018385) (lf 7260508016634904) (lf 8737018385) (lf 8737018385)) (node (lf 15187877393) (lf 29972568076) (lf 15187877393) (lf 15187877393)) (node (lf 12955629021876304) (lf 11701117277196) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 6040083) (lf 32263430160) (lf 6040083) (lf 6040083)) (node (lf 16257413673) (lf 8950045889560606) (lf 16257413673) (lf 16257413673)) (node (lf 126615) (lf 16385209064484) (lf 126615) (lf 126615)) (node (lf 66973415) (lf 22053681188) (lf 66973415) (lf 66973415))) (node (node (lf 8140307) (lf 16518487007296) (lf 8140307) (lf 8140307)) (node (lf 13288408703136) (lf 7472305472045110) (lf 13288408703136) (lf 13288408703136)) (node (lf 6381115388755739682) (lf 31730751548) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34559345345) (lf 8315216164049956) (lf 34559345345) (lf 34559345345))) (node (node (lf 14103628297) (lf 14043220831248) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701663880) (lf 8950876160432200) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17074703682788) (lf 6485625043702792) (lf 17074703682788) (lf 17074703682788)) (node (lf 197939) (lf 8597104265027626) (lf 197939) (lf 197939))))) (node (node (node (node (lf 83595) (lf 219457) (lf 13080339183664) (lf 83595)) (node (lf 12864013) (lf 17069305270288) (lf 12864013) (lf 12864013)) (node (lf 5984586549879670796) (lf 7895895282591820) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 63298283) (lf 14311925774344) (lf 63298283) (lf 63298283))) (node (node (lf 53287563) (lf 209263) (lf 17620154753092) (lf 53287563)) (node (lf 48588453) (lf 8950594840072216) (lf 48588453) (lf 48588453)) (node (lf 32401365705) (lf 16385203297294) (lf 32401365705) (lf 32401365705)) (node (lf 34557252305) (lf 16786373244940) (lf 34557252305) (lf 34557252305))) (node (node (lf 76421) (lf 13424767036446) (lf 76421) (lf 76421)) (node (lf 97450) (lf 13218583964712) (lf 97450) (lf 97450)) (node (lf 65385161) (lf 15352405205034) (lf 65385161) (lf 65385161)) (node (lf 9024343486091448) (lf 15965777612842) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 59064991) (lf 15421659725908) (lf 59064991) (lf 59064991)) (node (lf 8036632798268098) (lf 8458429970553910) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 26511909) (lf 34415157328) (lf 26511909) (lf 26511909)) (node (lf 208137) (lf 13491047004196) (lf 208137) (lf 208137)))) (node (node (node (lf 39129733) (lf 218441) (lf 8177091625394224) (lf 39129733)) (node (lf 50160295) (lf 17483234322448) (lf 50160295) (lf 50160295)) (node (lf 106063) (lf 8459670947676244) (lf 106063) (lf 106063)) (node (lf 12886153900119118) (lf 7328126371634188) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 10611334667) (lf 215971) (lf 10611334667) (lf 10611334667)) (node (lf 8470687283) (lf 8952244107526168) (lf 8470687283) (lf 8470687283)) (node (lf 6128138514200037396) (lf 55394364) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16271074901) (lf 16376747580430) (lf 16271074901) (lf 16271074901))) (node (node (lf 48049811) (lf 33337176104) (lf 48049811) (lf 48049811)) (node (lf 50691743) (lf 14045636759592) (lf 50691743) (lf 50691743)) (node (lf 25475669) (lf 14526162438192) (lf 25475669) (lf 25475669)) (node (lf 13449173914926142) (lf 31180509244) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 91811) (lf 14588952195088) (lf 91811) (lf 91811)) (node (lf 14112034373) (lf 7895069038252096) (lf 14112034373) (lf 14112034373)) (node (lf 27037223) (lf 7328125834763272) (lf 27037223) (lf 27037223)) (node (lf 211225) (lf 17623367602212) (lf 211225) (lf 211225)))) (node (node (node (lf 39654023) (lf 212309) (lf 34408003640) (lf 39654023)) (node (lf 13080367549582) (lf 12527360036888) (lf 13080367549582) (lf 13080367549582)) (node (lf 8389164252630158) (lf 14524541333512) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66969295) (lf 11288800413708) (lf 66969295) (lf 66969295))) (node (node (lf 10876100105) (lf 24441800208) (lf 10876100105) (lf 10876100105)) (node (lf 8668436978558118) (lf 7190140077239326) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 114393) (lf 15348108648484) (lf 114393) (lf 114393)) (node (lf 64342741) (lf 7330463907602452) (lf 64342741) (lf 64342741))) (node (node (lf 24872563349) (lf 17066900647990) (lf 24872563349) (lf 24872563349)) (node (lf 8740172337) (lf 17482429013032) (lf 8740172337) (lf 8740172337)) (node (lf 24202299617360) (lf 13493738440760) (lf 24202299617360) (lf 24202299617360)) (node (lf 34560930529) (lf 6485353923890212) (lf 34560930529) (lf 34560930529))) (node (node (lf 14103629349) (lf 24441802768) (lf 14103629349) (lf 14103629349)) (node (lf 31325523593) (lf 8951424842508352) (lf 31325523593) (lf 31325523593)) (node (lf 6489413298765219912) (lf 7329637663262728) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 197927) (lf 13491315439654) (lf 197927) (lf 197927)))) (node (node (node (lf 4757210232804084740) (lf 197987) (lf 15970863194172) (lf 4757210232804084740)) (node (lf 10703754299199504) (lf 8738251655375896) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 15192072781) (lf 15347297047564) (lf 15192072781) (lf 15192072781)) (node (lf 32409246441) (lf 12113434140684) (lf 32409246441) (lf 32409246441))) (node (node (lf 14455020267667) (lf 34142485520) (lf 14455020267667) (lf 14455020267667)) (node (lf 10985779033828392) (lf 7895064474849310) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 23374409) (lf 14522670142502) (lf 23374409) (lf 23374409)) (node (lf 127609) (lf 15964972306468) (lf 127609) (lf 127609))) (node (node (lf 82060) (lf 17480549957667) (lf 82060) (lf 82060)) (node (lf 17618138390688) (lf 8950049110786102) (lf 17618138390688) (lf 17618138390688)) (node (lf 117411) (lf 67216956) (lf 117411) (lf 117411)) (node (lf 199555) (lf 6697147352768548) (lf 199555) (lf 199555))) (node (node (lf 14107824649) (lf 16517131430928) (lf 14107824649) (lf 14107824649)) (node (lf 28088907) (lf 8739907365280840) (lf 28088907) (lf 28088907)) (node (lf 17074703681736) (lf 6486037360566280) (lf 17074703681736) (lf 17074703681736)) (node (lf 210231) (lf 17616926699562) (lf 210231) (lf 210231)))))) (node (node (node (node (node (lf 9735) (lf 205113) (lf 16790399776810) (lf 9735)) (node (lf 12867109) (lf 14182002491408) (lf 12867109) (lf 12867109)) (node (lf 54367883) (lf 8951425916250184) (lf 54367883) (lf 54367883)) (node (lf 62773995) (lf 8174887233413128) (lf 62773995) (lf 62773995))) (node (node (lf 27017941637) (lf 201065) (lf 16248963387452) (lf 27017941637)) (node (lf 21043474884130) (lf 7472301445513240) (lf 21043474884130) (lf 21043474884130)) (node (lf 15187874321) (lf 21512103438) (lf 15187874321) (lf 15187874321)) (node (lf 32409244369) (lf 8315625259687948) (lf 32409244369) (lf 32409244369))) (node (node (lf 9716662359303172) (lf 13216056901656) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 25952611993) (lf 8458289310373918) (lf 25952611993) (lf 25952611993)) (node (lf 25473561) (lf 15972892725286) (lf 25473561) (lf 25473561)) (node (lf 13237654830239800) (lf 12666705834022) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 10069198377858070) (lf 16519560749128) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 104131) (lf 8458017653690422) (lf 104131) (lf 104131)) (node (lf 120483) (lf 15972899016766) (lf 120483) (lf 120483)) (node (lf 204035) (lf 8385997225615396) (lf 204035) (lf 204035)))) (node (node (node (lf 3412485) (lf 202053) (lf 16378886649904) (lf 3412485)) (node (lf 16009741) (lf 16520084232208) (lf 16009741) (lf 16009741)) (node (lf 27567950477) (lf 8952251086848076) (lf 27567950477) (lf 27567950477)) (node (lf 63298253) (lf 7331424369671176) (lf 63298253) (lf 63298253))) (node (node (lf 10339228171) (lf 218023) (lf 17624996046952) (lf 10339228171)) (node (lf 64317077) (lf 8950869717981208) (lf 64317077) (lf 64317077)) (node (lf 16522794081484) (lf 14523470733332) (lf 16522794081484) (lf 16522794081484)) (node (lf 8495820645179568) (lf 8177086793555980) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 8139287) (lf 14182426123294) (lf 8139287) (lf 8139287)) (node (lf 8740695583) (lf 15417615608872) (lf 8740695583) (lf 8740695583)) (node (lf 63069) (lf 16385210637354) (lf 63069) (lf 63069)) (node (lf 33355379) (lf 16241460828208) (lf 33355379) (lf 33355379))) (node (node (lf 59064985) (lf 17072546181216) (lf 59064985) (lf 59064985)) (node (lf 101959) (lf 8740317266225206) (lf 101959) (lf 101959)) (node (lf 64346853) (lf 34421718636) (lf 64346853) (lf 64346853)) (node (lf 200975) (lf 16789594470436) (lf 200975) (lf 200975)))) (node (node (node (lf 51714693) (lf 216397) (lf 17623370747952) (lf 51714693)) (node (lf 62743183) (lf 17486992433168) (lf 62743183) (lf 62743183)) (node (lf 6020685853485730830) (lf 8953901428043860) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32409243343) (lf 11428944694284) (lf 32409243343) (lf 32409243343))) (node (node (lf 27824823947) (lf 201607) (lf 27824823947) (lf 27824823947)) (node (lf 5588619561984091158) (lf 13215362732062) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16796599297172) (lf 29985161296) (lf 16796599297172) (lf 16796599297172)) (node (lf 65399539) (lf 12113702576142) (lf 65399539) (lf 65399539))) (node (node (lf 3361483273) (lf 13768365740086) (lf 3361483273) (lf 3361483273)) (node (lf 97951) (lf 17069305270312) (lf 97951) (lf 97951)) (node (lf 65119) (lf 15972895346736) (lf 65119) (lf 65119)) (node (lf 34560925375) (lf 16243339876414) (lf 34560925375) (lf 34560925375))) (node (node (lf 10347921624810502) (lf 21216902160) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 14114132549) (lf 7895343916161088) (lf 14114132549) (lf 14114132549)) (node (lf 62770887) (lf 12116138418184) (lf 62770887) (lf 62770887)) (node (lf 220441) (lf 11704606938150) (lf 220441) (lf 220441)))) (node (node (node (lf 52240007) (lf 214359) (lf 8599305167347768) (lf 52240007)) (node (lf 90673) (lf 15413589069848) (lf 90673) (lf 90673)) (node (lf 15187877453) (lf 14311926571016) (lf 15187877453) (lf 15187877453)) (node (lf 15195755089) (lf 8314800625960972) (lf 15195755089) (lf 15195755089))) (node (node (lf 10884489737) (lf 26222821392) (lf 10884489737) (lf 10884489737)) (node (lf 8739122729) (lf 8949358694788126) (lf 8739122729) (lf 8739122729)) (node (lf 126675) (lf 15349987703844) (lf 126675) (lf 126675)) (node (lf 33353271) (lf 16237689075732) (lf 33353271) (lf 33353271))) (node (node (lf 29173822089) (lf 13769684058147) (lf 29173822089) (lf 29173822089)) (node (lf 25954181793) (lf 17484844941352) (lf 25954181793) (lf 25954181793)) (node (lf 17622443339936) (lf 34418290744) (lf 17622443339936) (lf 17622443339936)) (node (lf 67498721) (lf 8174203796737060) (lf 67498721) (lf 67498721))) (node (node (lf 14107824679) (lf 28476198928) (lf 14107824679) (lf 14107824679)) (node (lf 29180138121) (lf 8953348987871296) (lf 29180138121) (lf 29180138121)) (node (lf 6489413298764681256) (lf 6485350165793800) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 208167) (lf 8317827772620838) (lf 208167) (lf 208167))))) (node (node (node (node (lf 75397) (lf 205117) (lf 12255704933424) (lf 75397)) (node (lf 16012837) (lf 17068231524368) (lf 16012837) (lf 16012837)) (node (lf 10891856397) (lf 8742243827507272) (lf 10891856397) (lf 10891856397)) (node (lf 62772907) (lf 7330599735944200) (lf 62772907) (lf 62772907))) (node (node (lf 26883461766) (lf 209257) (lf 16799258171452) (lf 26883461766)) (node (lf 48064147) (lf 8950045084254232) (lf 48064147) (lf 48064147)) (node (lf 28105874121) (lf 14522663851022) (lf 28105874121) (lf 28105874121)) (node (lf 32409232049) (lf 7331012589678604) (lf 32409232049) (lf 32409232049))) (node (node (lf 40184467) (lf 13770107686936) (lf 40184467) (lf 40184467)) (node (lf 65372857) (lf 8951007962242078) (lf 65372857) (lf 65372857)) (node (lf 59093717) (lf 15348110221354) (lf 59093717) (lf 59093717)) (node (lf 33485083321) (lf 16377557605414) (lf 33485083321) (lf 33485083321))) (node (node (lf 15277240429710) (lf 15420594372684) (lf 15277240429710) (lf 15277240429710)) (node (lf 11428727301) (lf 7473130105772086) (lf 11428727301) (lf 11428727301)) (node (lf 30724709) (lf 34418293822) (lf 30724709) (lf 30724709)) (node (lf 209815) (lf 6697697108586532) (lf 209815) (lf 209815)))) (node (node (node (lf 5511685) (lf 197959) (lf 8316592164207664) (lf 5511685)) (node (lf 10559441248733196) (lf 15420836846608) (lf 10559441248733196) (lf 10559441248733196)) (node (lf 31864494733) (lf 8740320487450702) (lf 31864494733) (lf 31864494733)) (node (lf 17075330667) (lf 8177086256685064) (lf 17075330667) (lf 17075330667))) (node (node (lf 53811851) (lf 202101) (lf 53811851) (lf 53811851)) (node (lf 64309909) (lf 8951007156935704) (lf 64309909) (lf 64309909)) (node (lf 109267) (lf 29974151206) (lf 109267) (lf 109267)) (node (lf 32303731) (lf 11428945218574) (lf 32303731) (lf 32303731))) (node (node (lf 8138247) (lf 17068644167710) (lf 8138247) (lf 8138247)) (node (lf 21861400079390) (lf 13769684058152) (lf 21861400079390) (lf 21861400079390)) (node (lf 42523) (lf 14523746509872) (lf 42523) (lf 42523)) (node (lf 131316) (lf 15967656661048) (lf 131316) (lf 131316))) (node (node (lf 18979) (lf 10878086295568) (lf 18979) (lf 18979)) (node (lf 54366919) (lf 8952248134058038) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 6202088480577544) (lf 64342693) (lf 64342693)) (node (lf 216337) (lf 8176265381054500) (lf 216337) (lf 216337)))) (node (node (node (lf 69127) (lf 213327) (lf 17624176057392) (lf 69127)) (node (lf 50157199) (lf 7047752515075096) (lf 50157199) (lf 50157199)) (node (lf 28105873039) (lf 8953905186140272) (lf 28105873039) (lf 28105873039)) (node (lf 63299279) (lf 21511567372) (lf 63299279) (lf 63299279))) (node (node (lf 54337159) (lf 215423) (lf 54337159) (lf 54337159)) (node (lf 24878343847) (lf 14589757509662) (lf 24878343847) (lf 24878343847)) (node (lf 45591) (lf 32002359406) (lf 45591) (lf 45591)) (node (lf 65399525) (lf 15962004813838) (lf 65399525) (lf 65399525))) (node (node (lf 9857679021583380) (lf 14182432414774) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 66944695) (lf 15420568410152) (lf 66944695) (lf 66944695)) (node (lf 130783) (lf 16385212210224) (lf 130783) (lf 130783)) (node (lf 9024755801373886) (lf 16245755795536) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 10351222038742022) (lf 14039999593488) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 14114132489) (lf 7895481355115584) (lf 14114132489) (lf 14114132489)) (node (lf 119401) (lf 34401751048) (lf 119401) (lf 119401)) (node (lf 218399) (lf 8174891259944998) (lf 218399) (lf 218399)))) (node (node (node (lf 70153) (lf 211297) (lf 16243326221372) (lf 70153)) (node (lf 17064465) (lf 6767926803721240) (lf 17064465) (lf 17064465)) (node (lf 10892382737) (lf 15972884860936) (lf 10892382737) (lf 10892382737)) (node (lf 15195230769) (lf 11426239368204) (lf 15195230769) (lf 15195230769))) (node (node (lf 9575653213215752) (lf 30107549712) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16255315497) (lf 7894514719031326) (lf 16255315497) (lf 16255315497)) (node (lf 114327) (lf 15972892200996) (lf 114327) (lf 114327)) (node (lf 65400503) (lf 11704364717092) (lf 65400503) (lf 65400503))) (node (node (lf 7612489329617032) (lf 15418975371328) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 34544644785) (lf 7050093003833398) (lf 34544644785) (lf 34544644785)) (node (lf 58981) (lf 29985120316) (lf 58981) (lf 58981)) (node (lf 67486401) (lf 6485628801799204) (lf 67486401) (lf 67486401))) (node (node (lf 14105727525) (lf 34124353552) (lf 14105727525) (lf 14105727525)) (node (lf 7614145052117128) (lf 7895344989902920) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481411273) (lf 8314937528044552) (lf 33481411273) (lf 33481411273)) (node (lf 198961) (lf 7330466860392490) (lf 198961) (lf 198961))))) (node (node (node (node (lf 75399) (lf 213313) (lf 8316179847344176) (lf 75399)) (node (lf 28604971) (lf 14595394670608) (lf 28604971) (lf 28604971)) (node (lf 5984022775292528652) (lf 7895482965728332) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 15195231821) (lf 8316174478635016) (lf 15195231821) (lf 15195231821))) (node (node (lf 11279883) (lf 201071) (lf 17618542561342) (lf 11279883)) (node (lf 48064147) (lf 7895063669542936) (lf 48064147) (lf 48064147)) (node (lf 32401366729) (lf 14524542906382) (lf 32401366729) (lf 32401366729)) (node (lf 34557254353) (lf 14312462645260) (lf 34557254353) (lf 34557254353))) (node (node (lf 78485) (lf 17068642594840) (lf 78485) (lf 78485)) (node (lf 50161323) (lf 8952244912832542) (lf 50161323) (lf 50161323)) (node (lf 59093705) (lf 29975148586) (lf 59093705) (lf 59093705)) (node (lf 33484559033) (lf 22858987562) (lf 33484559033) (lf 33484559033))) (node (node (lf 15281266961550) (lf 15420862808142) (lf 15281266961550) (lf 15281266961550)) (node (lf 28642218693) (lf 8950873744513078) (lf 28642218693) (lf 28642218693)) (node (lf 28625445) (lf 34418296900) (lf 28625445) (lf 28625445)) (node (lf 200969) (lf 8316178236731428) (lf 200969) (lf 200969)))) (node (node (node (lf 18098693) (lf 213321) (lf 8317004481071152) (lf 18098693)) (node (lf 50160299) (lf 15421642156048) (lf 50160299) (lf 50160299)) (node (lf 16245767640204) (lf 8952251355283534) (lf 16245767640204) (lf 16245767640204)) (node (lf 17075330639) (lf 17620139024392) (lf 17075330639) (lf 17075330639))) (node (node (lf 4165213707) (lf 211321) (lf 4165213707) (lf 4165213707)) (node (lf 32795871380) (lf 8951419473799192) (lf 32795871380) (lf 32795871380)) (node (lf 109141) (lf 29976772656) (lf 109141) (lf 109141)) (node (lf 64874163) (lf 14315163262990) (lf 64874163) (lf 64874163))) (node (node (lf 40185479) (lf 24445217832) (lf 40185479) (lf 40185479)) (node (lf 66945727) (lf 16518473613352) (lf 66945727) (lf 66945727)) (node (lf 114379) (lf 29976721456) (lf 114379) (lf 114379)) (node (lf 130687) (lf 25543343164) (lf 130687) (lf 130687))) (node (node (lf 84643) (lf 13764315328528) (lf 84643) (lf 84643)) (node (lf 54365831) (lf 7191381591232576) (lf 54365831) (lf 54365831)) (node (lf 27577927) (lf 11014210853896) (lf 27577927) (lf 27577927)) (node (lf 205077) (lf 8317827504185380) (lf 205077) (lf 205077)))) (node (node (node (lf 10231303) (lf 201041) (lf 14318368225336) (lf 10231303)) (node (lf 62750375) (lf 8455127409114136) (lf 62750375) (lf 62750375)) (node (lf 8389164252632262) (lf 14522662278152) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288291535) (lf 5992632050796556) (lf 34288291535) (lf 34288291535))) (node (node (lf 6581132813) (lf 21917347856) (lf 6581132813) (lf 6581132813)) (node (lf 25683650215) (lf 17475986542622) (lf 25683650215) (lf 25683650215)) (node (lf 60951) (lf 14522669618212) (lf 60951) (lf 60951)) (node (lf 64342741) (lf 11703824700436) (lf 64342741) (lf 64342741))) (node (node (lf 24872563351) (lf 15419383005238) (lf 24872563351) (lf 24872563351)) (node (lf 8740698681) (lf 15420836846632) (lf 8740698681) (lf 8740698681)) (node (lf 12391577405141072) (lf 34418286640) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 67501793) (lf 34420637800) (lf 67501793) (lf 67501793))) (node (node (lf 6587436581) (lf 16513910193168) (lf 6587436581) (lf 6587436581)) (node (lf 5912387943877871624) (lf 7895893671979072) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16270021161) (lf 6485212726839304) (lf 16270021161) (lf 16270021161)) (node (lf 204069) (lf 7331016079339558) (lf 204069) (lf 204069)))) (node (node (node (lf 9804456457) (lf 218465) (lf 16244131530812) (lf 9804456457)) (node (lf 15183667753) (lf 7471614250740760) (lf 15183667753) (lf 15183667753)) (node (lf 13040392777) (lf 14521858017292) (lf 13040392777) (lf 13040392777)) (node (lf 12955629021863984) (lf 8315212942824460) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 13380115) (lf 33328787472) (lf 13380115) (lf 13380115)) (node (lf 16257413657) (lf 7191377027829790) (lf 16257413657) (lf 16257413657)) (node (lf 8670640303869078) (lf 16797525927972) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66973367) (lf 13078754262052) (lf 66973367) (lf 66973367))) (node (node (lf 8140299) (lf 16518473614912) (lf 8140299) (lf 8140299)) (node (lf 17618139967664) (lf 7894517940256822) (lf 17618139967664) (lf 17618139967664)) (node (lf 118501) (lf 31733897276) (lf 118501) (lf 118501)) (node (lf 34557248193) (lf 17615046071332) (lf 34557248193) (lf 34557248193))) (node (node (lf 7663276553) (lf 14180660309008) (lf 7663276553) (lf 7663276553)) (node (lf 8177645701662856) (lf 7473269960645704) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16524007557320) (lf 11700580406280) (lf 16524007557320) (lf 16524007557320)) (node (lf 199987) (lf 17615852953642) (lf 199987) (lf 199987))))) (node (node (node (node (lf 99979) (lf 220481) (lf 13492657616944) (lf 99979)) (node (lf 28598821) (lf 17481623703568) (lf 28598821) (lf 28598821)) (node (lf 5984586550283110412) (lf 8458845240207436) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 32408721101) (lf 15961199507464) (lf 32408721101) (lf 32408721101))) (node (node (lf 44899979) (lf 211313) (lf 17623375990852) (lf 44899979)) (node (lf 48588437) (lf 7262019845134360) (lf 48588437) (lf 48588437)) (node (lf 32405562057) (lf 34415123470) (lf 32405562057) (lf 32405562057)) (node (lf 34557252273) (lf 34396469260) (lf 34557252273) (lf 34557252273))) (node (node (lf 55913093) (lf 13216058474526) (lf 55913093) (lf 55913093)) (node (lf 91306) (lf 13768341875752) (lf 91306) (lf 91306)) (node (lf 56988313) (lf 15971283161130) (lf 56988313) (lf 56988313)) (node (lf 9024343486083256) (lf 16240655521834) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 25946308249) (lf 15421668114516) (lf 25946308249) (lf 25946308249)) (node (lf 7473132551373956) (lf 8739904949361718) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62247653) (lf 34418303056) (lf 62247653) (lf 62247653)) (node (lf 198925) (lf 14315683870756) (lf 198925) (lf 198925)))) (node (node (node (lf 43324037) (lf 221513) (lf 8317829114798128) (lf 43324037)) (node (lf 46485135) (lf 16522768597008) (lf 46485135) (lf 46485135)) (node (lf 14919441935) (lf 8741145926484052) (lf 14919441935) (lf 14919441935)) (node (lf 12886153900117070) (lf 6202638773266444) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 9505142734590982) (lf 217465) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 7664854567) (lf 8742237385056280) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523092) (lf 58540092) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271067733) (lf 34401754126) (lf 16271067733) (lf 16271067733))) (node (node (lf 41758343) (lf 34142485544) (lf 41758343) (lf 41758343)) (node (lf 34276212383) (lf 14183076237352) (lf 34276212383) (lf 34276212383)) (node (lf 25475661) (lf 15350796159024) (lf 25475661) (lf 25475661)) (node (lf 13449173378055230) (lf 31717382204) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 84517) (lf 15413589061648) (lf 84517) (lf 84517)) (node (lf 9816541705) (lf 8458018995867712) (lf 9816541705) (lf 9816541705)) (node (lf 62771943) (lf 17611280620552) (lf 62771943) (lf 62771943)) (node (lf 213273) (lf 8390120394250276) (lf 213273) (lf 213273)))) (node (node (node (lf 43848327) (lf 214357) (lf 8316593237949496) (lf 43848327)) (node (lf 16378902432910) (lf 13214557425688) (lf 16378902432910) (lf 16378902432910)) (node (lf 8389164117101710) (lf 28355622920) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8953355324476622) (lf 6696319497816076) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 10884489743) (lf 24445217808) (lf 10884489743) (lf 10884489743)) (node (lf 8668436978558102) (lf 7260508821941278) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111303) (lf 15349182394404) (lf 111303) (lf 111303)) (node (lf 126583) (lf 8315626333429780) (lf 126583) (lf 126583))) (node (node (lf 24870464137) (lf 17068650459190) (lf 24870464137) (lf 24870464137)) (node (lf 21998972991544) (lf 15421642156072) (lf 21998972991544) (lf 21998972991544)) (node (lf 34553049761) (lf 14527775154232) (lf 34553049761) (lf 34553049761)) (node (lf 34560930497) (lf 11429460593700) (lf 34560930497) (lf 34560930497))) (node (node (lf 7663276583) (lf 25786601488) (lf 7663276583) (lf 7663276583)) (node (lf 31327621829) (lf 8459668263321664) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298765219880) (lf 8174062599686152) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 200999) (lf 14315952306214) (lf 200999) (lf 200999)))) (node (node (node (lf 4758336132710927364) (lf 204131) (lf 16245742149692) (lf 4758336132710927364)) (node (lf 63275697) (lf 8949357889481752) (lf 63275697) (lf 63275697)) (node (lf 13040392721) (lf 14523468636172) (lf 13040392721) (lf 13040392721)) (node (lf 34557255405) (lf 6697144131543052) (lf 34557255405) (lf 34557255405))) (node (node (lf 76309) (lf 13421544225816) (lf 76309) (lf 76309)) (node (lf 10985778093510680) (lf 8458014432464926) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 31765077) (lf 14523475451942) (lf 31765077) (lf 31765077)) (node (lf 16271600233) (lf 16239850215460) (lf 16271600233) (lf 16271600233))) (node (node (lf 75916) (lf 17480549959232) (lf 75916) (lf 75916)) (node (lf 35395) (lf 7191380249055286) (lf 35395) (lf 35395)) (node (lf 120551) (lf 67157564) (lf 120551) (lf 120551)) (node (lf 199939) (lf 6908253586874404) (lf 199939) (lf 199939))) (node (node (lf 87595) (lf 17066889341968) (lf 87595) (lf 87595)) (node (lf 54368971) (lf 8951013599386696) (lf 54368971) (lf 54368971)) (node (lf 120427) (lf 12112897269768) (lf 120427) (lf 120427)) (node (lf 214327) (lf 13491852310570) (lf 214327) (lf 214327)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88aca3288a623f09a82d988dcb7e3a44d9f09c82d9363cd8e3678b113e7d0f23e7622b3b38acd889ce1287ad0ee43c918171ac6be718cf92717d19a40a5c5709c8dee16f5c4f2888989709c72e2624fbb17b8a1a0a84b970408fba4628f292e4cb962e489ed6f5cdee3a540d70dc8b960355bbb4608f8b43c8f896e0cb3e2fa5b7b2d08be90e0cb3e315435f0d78381456c5822dd9159636ca3a27b4ad734a8b3e2e28be90e4c35e401900e46291363ee8fae0e4838e2b580020e058d3270a1e9407d136407515b0d783b20e4458b0179bba1629c621149c39162d8d2636858a635915a6d950574369055456c05e6ee844e70e458b6e08c16456805e6ee835e11a847611c9bd67199b7a2dd80ae1628c562c58b522cf9c5671780720ee83820e59bf33c48fa56e0c05e6ee9bf21079c39635c85229d58cf2138a75458c766011515f1bf89721c9515b702805e6ee843670e4e4b33e8bed035c0d60ea4e3b38e89c2392511345a91113d0d18e3d05107466916d3bdcef60044eff3bf8011406c70e29d50133348bbd3fcd15a463910d320cc8213e474b1c188621d2472b1bf8b3225c87293fac84a29d405f0179c0a0db8fea0e1808a6d9844270e4feb0179c0a2d59c621119c393f4d18a3fa4fc30a88f273c98f8d3dce2464594f6703389ed3c8c7061d24f1f4148f1b44d91613c4d18a3ee4f0b2df8e222fa4f033c28fc13becaea3c79105357cc1229d4c833ee918a3f745874638fd1017c05e88aa2268869c563209c6a3d99c260db858602283862d29c5e3819c3a6e089722cc9c261ab8d8a4578f0a4068645161c5860174c83017836e2d7838602285876d99c3a10a846a6fc405f0179c39142c1ee142405f6f58586713805e6fc8f6670986ae160836211d84727199b7a2dd80ae0e78fba3be90121914bff3c48ff1017c05e71a8b5e0db8bfd161dc3a0179c6a2d7836e1614bff10a9b661dec08a0e1458b34c9c6d017dbd63d99c260dba23e1609c4e70e805e7178b4a161c3860229b6611ba235017cf6670983ce2dc8e062c7a2266e08f022f187768908d8a4558efa3ee8f667098e062c7a2266e083ce2dc8f022f187768908d8a4598f1a3dc91623c490524578f0a4068bbe16285861608d7601787961de9c551e5c7060268b621d0477b8899b821dda2423d99c260f38b1e63598ce1bf806e1e5877a1ca89b24338f22428919e2ff8c327184bff44a90fa3308b722c783626358b563158bfe3038c162ba9c666fc8d5e8858e7632087f6221405f8899b82205805e71586fe01b8729017cf667098582713a2266e098d21c1809a2d887462638a26287a24e0179c61893ccc23319c6e71986d23a3ce8e3bc624325b897271590171c1809a2d887453c0cf667098e062c78582713a2266e0910a4438efa3c08fba3da90164568d8a25b897271587060268b621d29c3a0179c6210b846e6fc405f70e88626d986460179c260f38b720d885d2082800e0e5623f6f5a2266e08f66709a21a7158b3225ca23e7178e068908d89892c3620e462473c68f71890c3ce2dc83624558efa3ee839188fe22688ecb4a0db838602282fd88dc42a6fc62333058c55889c36e024a2267188b560e1622f3ef8fef4638fed88ac47a713439b0da83ce15f8399889e2266d982f26e562271169c390e6c39a0038511887ca222635c1f3d1904f45a904d3d9e21a715a22601280926e0853a1559c1e71a836a07b8d6225c82128878f65889e21a715836e0e1855214e85562c59b827079c6a888c1ee25c836a3588d86455a21f3be8fea145621b0db809a2d88385885c36602b8395884d19a3e4620b26c8f9645e90cd881e212882a20623c88c65186213884a20650d88ce50a621388497e223497f5884c90223a97d5883c5ea17585ee52e613317785f253760d3834a10a1aba131882c90e23d88de60c6207510944e2369425880c0a62dc839587fc14629d61fb2c48c8e31561f7370a1f3385a1ef1b0917645e903187aca962af8e912eccbb256496022eb95fd2fed14e41d4bb32ec95aa2ea95a52eccbb22ed96312fdcbfa2bb8bf5879ca962578a1e27b61e30f183ae6ef61df2a58a323b88acd876ca9624887fe22c61d72a6a1a5874da7e69e89ed1fbe1ce32f439b2dc83991f8c7ee26f87e13a2ce8a3bc61cf3068a75872c80a29d61c728f82dd870ca3e0b861bf4388bcf46490b92f2cbce2b58bc986ec7f620b61b720388bd86cca9e29d49a326b89a239d61af2a6875e1ff891e22c61ab2a5892a869c75e22e61a32a589362b1619f1ff8865866ca9e37b8ea2865c4a618e61932a48a1a09385ee0c5a18f0a8a18b3e4919a3de42e739d8f9e43c91a50b4c2e627182d142bd04a46390ad861cb6a3028c75860c2760cb617f3108c522c4617b28685e238461770cc832185cc64e858616f3338cca843616b2a189f629e8ab1859ca7e2ad88fa23f9489858c2620c3615f29f88fe20b615b2a189122838ab9855ca7e2a188fe2aaca0e2aa615304e8a75) (ReplayFast.packedGroup 6 0x22c48b72a688b522bca9a22b48bb2a688b922fca9a22f4ea32a78ea13a4ca9e3a44e9b2a78e990cacaa20ca43232a883210c9caa20c94e972a78e953a7ca9e3a7649728ba49589fc33689f64d73788d71868ca2e86861832a8a181934c04689b82660b564cf05281e1932c2821a6832f2a8832d263ca26257824226364c70c28a6622164c30958aab2838a860a8a31a2aa64bf283a16a92ecfc243d64b73b2a42192cc07604464af09585951ccc95e36b873188dcdea88d64ab928a4a639863bf25782428ef64a730ea389928cc4636c8e69927c0de1c487dd926c9726a864972a589362b2645713c8cf1424d0f2424625f1d4a1ba1e9a25e42163232d28bed89dc62209ca321890ca9e89050ef42e87a13e0ca8689d90ee43990f245e91823e0a45541dd14e26990761ea645728685f203d8bb691564931f887de2d08b862fa4ab32a18ab1923c9e61fa648b1778dc6384648728685f203d8bb6920c2a26ee8e15441ca92093830d426d106426507345e907191fe31a0a56477311a47591eca160a8645791582a191dcc3a2c461a7327a1a58b3ceaa8b3519b1a9a40d465d19a2a3919639d62cf2a7a2cd91ce1ea38562eb3778da68ba6247891899e26682e591bc5de91acdc6385646730a8e61911ca2a91164630528835869caa2068a1a525ec95a25e4acf2a88a360d08acd917c0f2078645b03c9c198ecca928ec645726b8e15914c5ea1b0514733d917645e9145913ca26905644b17384ee1b0642f0db8565391ce462e189ed38fcea63758e3d6f5ca9e3a99bd58fec56690b85693e4c65637085ea2a4824e286a3fa3e44f1700490da3c549871a289858c9ca928c9644736da2ed910c24e0a748072018a7590fc692903643b03a82a1858ca92196a16190dca9e6f564331a0a2c590bc0920e163071d7a30590acbfa3e15c573858c6e715917d410cbf67ab4f634108f61909d19a42664233698e5d0a9cb7e32f42970a9899e0a54f8f3e38a8a222904242a641f3b5a379903ca9e903641b8e79029905c95e26362fb257a2f9709c95e70964132ed8a1203c875223787a91afc6521af640f3aa8c9a3a65c5733c914b4539149261c51a71547331cc8985902cdb239964072a78ea63758e95263cda22634ffb3fe919a900d02a1b062ef257a2ed8ffceca8a963fb466902a45b8f7a1b08e160fd82a18fdc92e87563f33138e6571aca9271a5c571819c550b9ca8e0b963cf286a3cd8fbe3aa38462732a3a2718facd76397630f08e8045091c2468c363e72a882820cb63e33b684fe1bb63df1ff8a758f6c7f229d63d705882fd3e4cf92465830e29a8e751dec77a15a8b5e15863d318086f18f3c29e8f2dbba38463c714685bb18c846a16dc5b627a85b98cee33a38242e70b9830d8f0ca9e3ac8e958efcdb626362832a8a2816f5c68a6f563bb28da3b709c86068cd63b30c39c6371886c18ebc51a18185698eacbce45c621f257a21d8e9c95a1c589758e8c076059639f4668ff98e6cca68e26397397a39315682f58e3c752432d19a43289b18e2cde237a8b118e1cb4e315638329aa2898dfc95e08c8a2a263637b2a5893e28b8ac58ddccd2385503f410903d8dccf7a8a6829d8dbd1a2429d14e429636b03b82a18d9cdb6397636318682d18d7cede2b3635b2a886960c863573ab8acd8d4ca128d3cbaa385634b2a5833a8a0634719886e98a1c96629d45331a0863618e85328a163432e28bed8cfe152011633b26987a98cdc22e0b6632b2a8a3298ccca062428aad8cbc9da27aa32b19a83218b7d02a40e919a43c8f9243ba2de0c3632789d824e43d830e3e8d0423e863231468dde1a085bd3ffd17a3ff631f0a7a31b439a31745e8f818c4cdda3748b118c3c2260115c6b71a830d8c2d02a40e919a43c8f9243b830e2948ab1717dc5e46561772a8826a1a3a1758c1cc9622b467f2a7867e0c862bf8af8f9135cc96635c63032a786963a862ff257898d8bec72e26162f725789858bcd0f243b62ef08c898d8bac60a38f618b3038cfa0e04123862829d047c11e00581218b9ca9e1a98e95392cb7e2cf8e498b8cc5a33c62df2678ab18b6cb9e8b5c5ca39162d33298cb22c462cf3268e918b2c51a18c62c714686358b0ca420b662472a3a2458afd19a437627f2a8867689f62472ac90de4668f92465a2458aec34e0bd6253280895a894477b0bf877a15862b743b90f240e622b2a5834e88a62b328e8be23914eeb2a58a323ba62af19986f18aad19a46562a73138e618a8cdde0a0851a18285bd8a7ca8e373865239d629b07f82f58a5d0de85a629308b82f58a3c2320bd628b2a38dce1968e758a1c40a2c462831a1a27f0a0832189ec3a61714eeb0d48ee989dca0e2ac627339d9196466902a1af626f08a821a011626b2a5a229899ca962b362631d787e93baceea2b350bb42ea25f464906d42fd17a42f625b25689f625fa25786fa169894c97e893c29e42e91923df62470c389ae39d62431a48e953afcdd62a78ebe19b8e95)) (q (ReplayFast.packedGroup 6 0x9c3c5f203a82959c2cc4e21967078c590e685a670328e8be21f666ff3978e623108b4e8e266fb04f80459bdcb3e39a66f343490459bbcb4a0e166eb24c8c9e35566cf9b38e699b9c52a2c4467318086728f8643b17ca4399b8ce5e1998636150a6b59b7e16a9b6e38243766d724988b59b4c0be92c66cf34a8e399a2c66618d63c30208f21406e68a3ac8e622d38a9e19b8e9a18ea3c23038376273901a8e266cb3268e9d9b1cec619ba6c33268e999afe1ea85a66bb187a6b713fa6b319986ed9abca7a2ab66ab8afa1699a9ced290866a32e78cf19a7c9ea0cb452f14b804516ec60216e669b4008ffe3e7a697467a1619a4cdc2384668f198a2c59a2ceb2397668715086359a0e1ea85e45bb198851a16e86ed99fd0ce415872199ec0ea99c85f24608f8a0a8667705782fd99cc5f22eb8e19978c176978888999bc1d699ac14a0bf66671028639998c176075665f07081b69788835464c0ea4644caf4168fb5328ccae3288b11996cb521d0633b05da339995c976947883d8eac9768ea8e09417d05e46065f397c8309994c38e7eb664f09b811975bc17675b664b1969e91991d086384664396f82fd98fc9e21fa663b1d788ad98dca6220d6633421907293064a7311a4a598bcdd235c662b023873d989c9ea0b666230588045987c08e986cb5a1d1661729e89f623b871694666130cba60f0628196011660b2eda46d462c752462619f249a19d981cea6980cdd63a465ff26f89e60b762e305a81b68b888bd97ecb623c865f742990e997cc9aa22165ef232a25997acd7639964d309ba4d1979cc6e223888a26aa5e32998309977c75e25365db2e78cf5975ccb23298d8d974cc0e31565cf27888bd972ceaa90d65c742991a239f4f8f09381763e3829d970e31e2ab65bf023874196ecc9e22b65578c5a55596dc19a0c765b304c816596bc7f220a65ab24fa5a728b8ac9968c75205da55641c87a9967c2420bf659b0208115965c16a0cb659302d8115462c176462658f3a58e921928c5a0c5888a962d0a63e665873988e5e29d8b4e3048c55960c85e059657f30a8de7052883d148cde61488d7195eca6239c657729a8e7595cc40618e656f85481658e0e2128aaa1638e0a16195aca1e8ef65673aba435958ca1e2b1655f3708e716eee53a6eea469956c07a045650732e88b542ec7ae42e897509ec27a94165573e590a2462655394e9bba85e6537196a5368a2654f01d816600a8115952cc2a33b65473708e75950e1ce22a881191ac5e291a4e5b35d8e5994fca228ef653b09585e20a8633b1d48885463cbaa8ce42870a1918d94dd1a63e7831594cca323b88ac594bca323b38ac594acf222d48b5a399652788490de2ac652386f8975947d08e430651b25e8bce4388aad43bca821c590ee25e651709d8045944c6a6901650f2838ab9942c9c60c7650714781f9940cb5a1d064ff8ea897593ec7fe22b64f7299888593ccaae86f897d93bc27607e64eb264879615c64e73c590cd938c78a43264c72d18741930e30a38263070a8a3168c1633387a8ab98c2c9a61e863074398ab98b7d0de2ae625b1fd8881880c51a16d61fb0258741878c84229d61cb31b8881866cb461ce616701482020408efe3cb61331d787d9464c5da93040c303089ed463c27a011518b2a2a4c545ecc0e87e51772a1a16545aca868c2514f2a1a2dd44eca7a89646bf17586bd44dca9a872512b1a0a199448c92e8c1511f2a1a331440c5ea84c450b0f0a1e10dac36a14250f30f4a2010c4ca920c4438f0d8838d2aeca862ae45130da8511143c36a14345170da85150e5c3620e5439f0d8839d100c36610047231bf87211c9c6fe1c948872a2888525fc95a25f497725689752adca862ad4e772a38e750c6ca920c6430b2a483090c5ca920c54e7b2a38e7939cca8e39c4e832a38e81224ca8a224488f2a2888d220ca8a220488b2a28889417d0f2417507b43c90793c1d16a3c14f3345a8f313bfd18e3bf504b46390493dad18e3da4fab4638fa943fd18e448508f453908d3d7d14e3d7506b45e9069421d17a45d502746490853f6d1923f64f0f4098f0d43ed02644e50db409911d416d0264165067436906542cd0da42c4f534368f513cdd0da3cd502344d9021403d1364034f6f44d8f6d434d18a434475b46287593bdd18a3bd50d746291293d2d18a3d24aeb43f8ae9434d0fa2ba50cf4408ae926cd0d226c506b43389b1417d0d626c475b4178759419d0661d6506341887593c3d06a1d640133c380113c1cf0600464df098830f2a4830d2abca862ab62fb288a2f9936c33209a832139fca8e39f617b371a17985cca9285c62372a7a235869c92e86963bb0d3a3b919fc33619f5c4f2579c4d8d5ca9e8d5635f2a5a35d1cac06e1ca431f2a8831d86dca9a86d473b1c187391d1c7061d141fb25a81f90e1c36e0e143ab0dc83a92b4ca962b44acb2a58ac92b1ca962b149932578991262c95e26248131c388111cfc7061cf47431c1874122cca9a) (ReplayFast.packedGroup 6 0x6b4697f1aaa9296c7e97e6c769933cd8fb12bfcafe315698f67386ae66f698b3508501a61cd2a1406983656995e0ec9975a5fdace1ab9b01a53e94e63783da677694f0f7a94da5ecb8aa5c6933a55a931a5dd95a0eb83de657a95666469733489b81a5bc7d2046691ba3e8d0aa46696b66e98b60fa9a8da59cb8a0ea696302f80b612f6927a499b01a57c1766454adf2b78511a56e95a69999ba0ec9a01a56e95a66a83d6681695b0ef83ae66f69572e2a95302f83a9920c24e920694f0fd98a5a52c55666e69471b386d26696943a509a0262d83b666e6943a5083ae0f098a5a50d8aa0f699a9661db1e1b99985a4fcc6e6d586e6667618721fa185a4ee93aa4f99aa0f79a0da4fc3c60eb99dda4ed9ba6a383ba68069376a18d2e6ab6933a3e84c5a4bdbf2a405ab36ac9a6e1ab9a65a4ae9220bf69276b386ba6ab69232a58aa208b8359a47d97e65b86ba65d457b029a8f5143c57a143691b2a78a963bca9173698e65a37ca9a2a8a8dda44ca962a899866319ab6a43c2c20d65ab31ac86b66ac690b334a9072da8bc1a40c0aea3d68ff02b838da3ecb7e2a68a9e3038cfa32f68f72dd839559fd68659f88ca59e68f304c81a5a3bc0ae2dc8395a3ac8e624496b1a39c5520bf68e315782fda37c132a3268db2ad8aba292899622166af27da6ada35c17659168d30e58bc2a33d0da3f368cb02d81a5a30e8c26b09a660f799bda31ca36899459b098865a9a68599a30e8c26a383e666e68c30f583f267768bf0f783ea6fe5c1f01987227078159a2ecedaa2368b7040905a3ce68b30d28301a2bc7522358885a2ac1a2932689fa2797e22359831a28c8faa2868a723388da5f768a323889065f5689f23288ee5fd4a272898da28bd4c8f323876a22b689b1f18b460208745998c8d2998665727ea655a25ca062ae689373e9ef6115a049a23cc16a22cb5631568872eb8baa5a1688308c8989a1fcd063155c2b70a9f2a7b383ca6ef5c2b70a83b20f89bd970adc2a0ed9fb19feca0a9fe8ab9a1ed14a43a67fb9fe90e9a1cd8d6398682b2d48b5a39a5bcb6f283de0f183f66e85bcba0a83ea0ee9bc9745e872745a055a0ae82a6ea5d177c5844e74568777c4844e7446873a1c9f5210e9d3da1cc4361109cd5732dcca7d09d3210ea045732e8727428436732687311384427c1686f3148e61a10e8427bb9cf2113a011a10e84210a841e7356843a109f51a0ce86ea0c9cea1099cb9a0cc432a0c686f74d9f46108a009a1ae86a10a844e7ba686b73b841e733686728288fa9cd68630ee83c67bd685f33e9b81a16c85e25368570ad8111817c03200da3897d5e05ea159f561119f35a15c43610fa0dd817defa817845280e68532d5838593cc9f693c684f3d890f58afc9f68af684b177a825a11c9222b1684374fa83f108a0110d5c3568d766f79bd8be9a0edc921079c89a0ddf3e74b843a81068331159ee1a0bc29207861eb87a8e15a0ac3d27ad68272828bae91c8ab1a08ca1e899681fa0788fe2449549a07d38223e9371a06c3360be68172828ab1a04c88a2928aada03ca7e2ab680b066818e0116807283890a03b8aba8c6a539a00c7022db90664468bc19ffc2623718a0a196a71f9c8a34f9b68ab18ccca0a241a3328d35c27288a2fa7098d7607fa71d9fed14a33b67f79d590e1084cf6e0844a573e690a63e58a92295642b2868baa03b82a290a87ad295c1761d4906a29588859fcca1a0a767ef29888819fad086422671f371a71d9f9c80e01167e322e89e60cb67df2889c259f6cc1220467d728887e99f4c08602389898e6ce968e68e991feca561fd87fa43290ce02a90659f3ca0e2ac67cb0d78bc29f1d0da3ed67c32d68b119efc9c627987e59aae6aa93767bb27187dd9afe6be85e67b73b6a2a59ecc4a60cb67af373858d9eac3360bd65c329e89f697067a709d83219e8cbc2040a79f3cd91198cbe32e3a5679b228894d970c8fe9706797232a7931fd8889945c27e94561cb23c87f61d4a1c99e3c9fe28495299e2c6661bd505f4178e158e3ca8a8e3678706883258fbc7168fb89752c1cb0631566572a0871699541230988122937677b9dea78a9e19fda1139ce19e2c40e10e843673a6787107842273e677b9de9ef672c842a7b6677b9de9cae1109ee19e0c40e10f8436802677f1078426812677b105841272e67079c1829d558ca0a55867770258f219dcca4e2ac556327f8a1a558676f2a0897d9dac7ca1ec89ed9d9cb862e089ed9d6e75a22c676329e897d9d7c9f628089fa54b587f55a8a0e61f675b12d88ad9d5d02620d66f72d0a6f59d4c41e10d9fed9d3cc4e0596713373a7122ab674b3708dc650067478c7a1559d0c2560a7673f1c589799cecdc237197519cdce1287ae1ea2ab67333708dc653f672f3708dc65d7672b28690868c58e1626b829d9c9c9322b467232948a4e0b9671f095a3cd9c6c75e24b87e91cdc9122ad423f1cd823e713671722e89be2b163c38f087d99c4d19643762bf8afa6ad))) (q (q (ReplayFast.packedGroup 6 0x10798e93d6c3ce0ec83ca6c399cea6a98c5171c64a171847218e45c71de8a9e6288a9a17197aa2a597c62a895ea66584ce26e8f5a48f9422239995a64da922a4a814a04d81da3d790ea9ab97ba9f4898a216816548fc77a62885c666f4f5b1de999662885c666f9921171c64a49f98a2192877a2a8993a17195b218d863a14984066508f5a2a88a960d69b4d3d6c22e2a88a961de95de490923e2a695d613389de26e82de0b680dea4a9396052807623981e20118f5a3d7810a41c90ea56395d29aba412576a416579594315085026778e5d171d8a219289da2a589de2a885c2171860614fa93564ed8a2192877a8b1865a1928a9a2a596e65bb863a11d847264e96f24f881762399936351994164ec65a2a696e631b993a05d93e1656e95e11c9965628c64a2a78aa28b1863a11a98a2656a6e6573595b65798a2192863a11a84728b18a9e66486e6a57995a5005993192863a11a84728b19b266d19a15657d8a2192863a11aa2c62a68a9e9b99741656c6de6fc58a3192863a11a847211da2c613f8a9a9c7865a6d09a161b9999e9f0964665d995e0f283b20f398a2656a9aa66467c3a578c6e4fe5a172a699426859ace9f0a8d64ee67c30f283b20f3a9ed9c7ca9a2a8a71e9b995bd9c7caa29b9a93e57166e76d09b466fcc6e66d3d976160995d6d1dace1609a156d0c6de6c9c6da6695b1f31b817664e599719283fe18e58eb65698eaa659995696ca9a2a5a859691c0de07859bf2a68a9e2a895ea5ea81765085947151863562ac08aa70527365f999611499591ded2721de99a6a4786aa1408d326378e6615382f51ded8ca49ca97e1aa8a962778aa226e98aaa499ab266f835aa48877a0b7851a18b8076a37a96212f83aa2bb83866519a0f395857166fd27262a9ab2a4986aaa67a91aa69862e399854a651e9da63999be1ae99b9632c37a0dd863d166cdce16658ab49c86aa2a589de2a889ba0d6a9220b7a97e01d92721aa8502637837a14a98aa34c8d1a34f8d46399854a65198e6632594729b89d6276813611a840a0598b9a21987069f058e76399a2e1099aed639c41e1149a45632d9c6679a98e10b846e66c58ab63792726c7846e6c09a5a107a9c667d4c273098b1159fd96e65f843665650f30d890f149cd67e49ca97e1aa89ba651a90e140a92266a98aa63798ca150a2fe6779a1667d98e66d083620159b2643c99ef6fc835d677cd3239959ab14e98dd651d2720bd853e637e99a18d58cb34f8d2a67d9b4e1149b0162ad8a634f9a1667d83b663958a762a99aa67783d262958ab63298aa0ee98dd632c3b60fa9a0d59fd27211e927f11a863949cd67e188860a49f927265198ca59f8622a5fa6d267b8e326ab58cb59f862249c9946a5f86aa2a58aa2632835a65658cb0f6a6d26325ad702f8111632d9ee38c98e559fd272651967e1aa98ca150851a18a9ad60b0a97665b5ad767b8b8a397a97239959efa53a969651c53a632c636124863d59fd272a5f86aa2758a9e2a589baa4e8ef259f8cc2005804a9f4807602380866b58d223958d2e1fa856e14683aa2d999466c9835e3ed90da67498ca6a384366b958cb6328bc1674da8610d9add632c79e1e398c9651d9ee677994667499da25c878e5a05273a5f86aa27589da2a78a9649c802200980760228086a50a71ea4e8ef26b58c3a33f8d223958c462e6a6e615b5ad7a769ad66d1693b6ab99f610d9b0149cd2729c7a9f249ca71e18886aa2a58aa238ca93a154a9370d682f59c7c60a188927f9088eca2a78a962a8927e138965253496c656996d60958a0e1958dce9c7527f1aaa94a65b527745a86c149ce9f659fa97e1aa89d62a78a962778aa239799a6156854207e863618f837604d8682127862a0b080da011927e49d923249ca7fe49e567fa5f86aa2a78a963bca9eaa4d967ea769ad71118436679567fa5f8a9a2758a9626e8d223958d2e3118c4ea7e9ae66b7a3be1d2967e6b569fba5f86b2104843666c995a673862e0bc856da4dca9a2758a9626e9a6e6d18d2234b8c46a4d8c4e6a3a3be1d29a7e59fc7da1e3967da7dc6aa2a78a96134a9f23bc9a6ea7a9b46348a939a7ac53a1548556a7a69f36859aae0eb83c20f1a9ef67d98e6a6a9b41a7ace6615b8c460e169e710399c5a78c35a66969df65f99661079959a76daee69b843e671477ba488779a69c9da2a78a9626e8cfea6969d70bc8571a74db02696841e67d69c7a71a97da73c3862d5a9cb2d78e65a71c08a0e1854a6b0cb563995a076819ac267783b26835ac30f383e666a5a076819ac20ee99bda70cb5e0e16997022a851a52ca962a883596d1da963998452a525ab36aca9956c9cb162ce8b362cb9b266d1808e1d26993a64835da6fcb4aa6ec08a0e169b7358851563ce9b2640990a10d98f1a6ce9b266e844267169b310e844e69b690f2a58aa2a4369afa4882dda6acb4aa6869a73bc8e56390697fa5f82f9a68c07e0e1699f128863da66c46e18f67c79f1835da65da766ad86ba) (ReplayFast.packedGroup 6 0x99b69a790e96d5a5fd01aa5f699f64a8e75a66ca7e9f3698f523a7fe4fe697f55c95829ff94f5a5dc4e21b06973399a88e159626328b892a898696b1959196267a1f5a58ca963aba94da52d146385641b1b0a41a163628b884a2aaa526273193824e17ba53a85e916e461a21240fa28971ac65671a8a6a89c695b09385ee400a39e3e28f9e40a8fba8a2c31606d86c1048c2560a781223de8a6a8aaa289a53c69296189ce3a5693fa4f9e7d450d13e450a2aa4098e7698dca4e98d61e737c876a879519737086561b0a3b240a8a6a46567571b0a3b240b8a52299a755a52c656a51e54629a9105a50e0562b0a041a4fe1222b0a0fda4cc1da3d5a92b884a2aa0c48a6a95162031a0a201920ca1a17b8e15833cbaa138a1f5771ca1a9205d1f2b0a0ca7478e561d282f2833a0c225c9dc5a49c9020558c32424c83e33d9092454692323c8902501691f7c2a3767f9691b3718dc25be69137fd8e06806690f1c2896227b68df30c8ced48ec9fe48e68d76e08b3e2bf608fa35a08e349a099a35cd3a34ba089a31c48211e8ea1a30d9de28aa5028bb64d3271a4d1a2fc46e11a85c1744c526a2f5c7f744897271f68bf09981f9a29e03e7bf845281b6627270a62584fc7162eda13da27e03e814897276d68831d980d9a19c7ea1f78b463c8685f02d8076046685b59384ea4fd5c5724088fa233945d2ffcdc27154aeb35f8d7a1458bfe2ba4e0f383899a3866857370a84b31b8e7e8dba79193fca8227f8baa1c5923b93f8e1948dd23648e80459f9e266270a2e59f0cc9e875678f0bd82fa021a71d9dfca2e24a8ac99c7c63a9c2c406059670331b88ce33b66e72a3a2aa4328a5a95166732a0a73d07cc27e07c8045954cbae2ea94c1950cdc6a12643b286a43994eca1a9546537286a6716eeca1a6ee651b098a53543bc9fa43b64f3a28a89d935c8e2a294f0b2d08f09933c07aa15646b0f9a8bd905ca7a93c632f1a5a32d8ddc40e9df587f558987d8cdca1a91a4f0f286a5391c0c7023c3475b1c08759418c70241850671c090656c3ca9e6c349832d689818cacb7ea176327286a78d8bdc68a8b162bf1a1a2c5448ca9e448623f27d8a7a946433f09a833d262ca1e26261d30d3a8c50d5ca360d5473328887316fcc52a9355bdb3dea3163c9a2aa40c918639fa3761b05bcb31ba7ee39e5b4f22e88b61dba7e56d1c3320bd433f0cfa3296d0c8d61d488816c9ca76050a5416c5c33288f5b132a88a756c3c9621c28a4237589ed6c2ced23698e696bcc6661ba5ad305283016adca1e8bd5aa7055a6556a5c2420bd5a4f2a699cd66eca7ea19450b6f299ba1429ece0f69bd9685c7061c28a3e1f95a0b39d9a0726b830d680c0ea2aa437f0dfa832114a869664cdee66459eb24999e71c1870e9c259df28aa881674ca9e673c70e2588a7566fca7e23287f69fda6ad66edbca7039f060ed9f9d66cc7061c2a701665ca42258870a377999309c89ed661e2be0c34e3f3698a421888e3d657c5ee9fc595b3ada601654c92e84c594393382fd260c9821d159333688e5d64aca4e29aa32563ae9d61ba58a717195d663c95da19998a61bb86ea395a9d5639d8e663a9a2e10d99b163ac412a7958e769b99ba1079a1d629d8a6171a939629d5d617186e259f58a3005802a05955dba7695da10d84526a555db66e844667955d71de8a9e57595da1359422136941a90c93e22a594162a893969ffa4b650755db575877a90c8a9e2a58aa259d958e59a963a4ef84e69ff966e92d9671575c5c61de923e2a68a9e69b99ba10784526879a96575849212784a2680992a6a78b7602b98a262da9420159676599839631b887e3ef966e5768faa349835e2c99a8d628c5c61de923e66e9a6e1079a1e575849e64a8a9a2a898a656398a259958a7171923e66e9a6e1079a1e5758492a56a90e59f55d7171877a48f98a690c863663c99ba69b84526a58aa26399932a4895d663aa8dea4c992aa3099be563865a58e55d7654877a27589da27789ba15086228bf9aa65758972874874b0238b521d25933171923e639993264ec53e0bd593327789ba8cd5923505978e646c8f65de58eb27789baa6b82e1639ca962a8835a59f58a76739ad210d9a75576d9d26764c8b3248c8a2c455d72a78a962a897ba5eb95da5baa7fe5ed523fa738f5b02280920bf45c7171a946171846e3d6923ea4a927f022a9cd48fd96665f842a48f4f5b171846e3d686cea774f5b14085c611b8f5a6398d32a744f5b171846e122877a3d6848611e8a9a66c99c6646842e10a99e61408d3634a99da21f96666299a06a43923d3d6daf2693841e67a45c73d6877a49f85c62a6863a11c993257598ea6488d365039b0a06ea911648d27e14058eb57585c649f863a11c993211d9b1621f9b0a631cd3614055d71718f5a6ad9ad26c4845266a99cd3d6c77a49f85c62a8863a575847211a99326828f5a56398a305d93bd575c77a49f85c62a6863a599846a3d69a0949fc5c6661523f659842e)) (q (ReplayFast.packedGroup 6 0x18f60db0bd82fa021a7096b3e0da1aa83061568cc220586669e386e66b39aca96160db836a58f9a3a6b5836c6aa0c1855a836937e240a14e558901a55e8dc230c84e6a528bae53360db9a3a58e406a68e9cb9af209386aa0c1855a330881619986ee18e8636141a886a8b93f69d181568369cf6395a88ea756a2f9a6865a16368875218902a216a27384916e884a2aa95d9105a81c0ea77168873308dfa5b38bae13c80ea80aa0266fea6431f48bf593ac6e293a614f6a5a14e35da8861b88e5d2c3c992887a6969904afb2be8b0e3156887205a14e35da4eb090a4e9853e8868536503847a09610d9f81262ca1e8bfa50226268870d48a1e8d7614f090a14d2c1caf62c1483320c8a4a20f614fa81a14e36d9a961b88e69853ea061aa83061568cc22058dfa9a58db694f8992a218bf696fa14e1b88301836cc32139a0da79886e680b6a07205aa05931ea2617c85e259247bf1efa4c5a8ad0563ec835d8f1c6628f1a345a89d4ca17794eda88c9c227185bda87c24e8f36a17093aa15a86c1762216a17370a3cda84c0b60446a0f55b871654e6633371a631a66c0769c2680f2d6808e3c85f8710d9f859d1c4e64fd66c726e8a759ade58e53c85de53366972d38b52264658f17885f25935fef232a80d52ac262a6685e28c6a7f119cc65a048466f31684c5156c7fa19b8eda3e0855a9ad466f1fe866e19c9fee52a8f8235d93aa94e80ea5685fef19c8dc619b87fa7fba6c655e8eda3e0a36635d95627bb908638485ca9ad5fef9b19feea839eed7fbd4863e08d7694e80ea5b35eef3e5a695650c5e237190863ffa17a1638d761418569448e0127fb84367bb4aab1db88bd19cc66e1fe8aaa19c95c12aac66e1fe8aaa19c94f12aac66e1fe8aaa44888169d15123448970948ecbb62a0871648e51234fd88f63b68f828d982fe35d8e625d1814a30aa6552aac66e1fe86723b6824e28693f6448a72e3e08d762aa8e124608f8a90e964d448d2aa4ab99424488e625cda4a6234817696351231fc87f6448973548ac19e011466f19b87fa48aaa124d78a0a29f88fe2ab90e64218f8235da48a52552ef32692eda82ca7e2ac69ff256a76e25d90ca07b871e02c8b7a0828f6a418522ba84922a3718a0a29fa6c6a8588fe2ab90e6421aa0aa7f6a179ff9389a84e99a439aa0f421922a85e67c324ba7c1a82c5ca3846a0736da4e919bc66e1fe69ff3b6a6b5a44c8ee23f93e519bc67219b6017a44a015a5fc8fe23294599d1c602198a3e192ac0ea07863e3146863215882fe4b9c136a5f4ec713f86f519bd2e636fa3e29d28ec619b63e337089ae29f8a0a2ac90e68c5901a9cca43a596466f19b8e95650cc964bbe4aa3a452e729f8a0a2ac90e64218aaa384922b35d8f833b68e5d2aac666172a3e11fed94285d994248a97be54587fa29f977e3e0966d1fed94248a97be2829516a7f96f217887fa07fa74650647fb09585e237187762828a7e2a192e64bb8ab250690de43890e623fa74640990862aaa33685e8b1e35da21e5ec895a35e89724328b6e1fe82fe052a15da7fe2be650697f022816598ccdc25d9522b48a93464d2a6170cda5c39ea823a98c522b48aa7aa985a5c19d1c2569d1661707f8a0a090956617882569d19471970e27e090974948ae7aa08ea97ea06922a0cd91e647aa61548ac1fe0cda5c2489866a48a81f1970c5e2095a5c1a5fe27e0cd92b24ada633a06a61719a81f30c8832604c81f18bbd2b24ad8045650e97e5efa9fe650a63235daa0ea5f97bea7f95e28bb994298c8d765dfa61607fa3ad98cca0a29f977e23b8aae439a5225eca6326775943a5f97be578a9fe8bb8a0a29f8ab243d8f6208b9941977c7e697787e1650ca3e09c86060b7941a03788fe65084d659b62ef5bca2ee5dfaa0635daa0aa83e37e5ec6a0b5bca2ee5dfaa0635d8a0a371a61607faa09a81ca0a29fa52291197b18bbcdc62828a3ea818d768bb97b208baa0b256826229f8a862aca34e43790e25f3a21243290261d38e6630a82fe052941a66f88fe5e8883629987f232e830a05a88bda81ca0a29f8ab24399086922966d98cc71298c8bb659b69ffa5f97be5789516a7f96f2a6690de8aaaa068bd97cda81cdc2a67aa03192a2c5a7fe97e54595e25efa99a439a31628285e2a7ee442a7dc1fea4d69f394fa9ef1d287e18d8c34a08ba361a7aca3ea7a67772d4a775a7ac076170a9e702f8119948c8ee1c5a5222ab69df32e8ea1a76c8b622f875e25569d30bf895e2a78a763088812059a7d232e89c23a861ff2a7a1fe18e69cf4f580ee5a264eb8bf8a2293a662719b863a0d2822e186a6261ba84763a8697fa63a97da71c36e15869a723b9435a63c34a8a4697fa5f94ae5898a7e2868ab2439a316a63a68e571698f09593ae90e95a5a5fe68ea5fa68e093901aa719896a6690e68c5a9a6a6369c70938dc2a719756178a69a196858e141a689a71e99a9ff90e68c5901a093a98ea70e43a59469af7328e06910666f07f8292) (ReplayFast.packedGroup 6 0x37e92fa4bf97ba508895a2a089024318d7635f8d7a3998e5e30a92ce5eaa432a468c6207f82f60bf8ac24b54c6305d87f6240824e2868a929fc8f8e3de8f7e3188c6a88490ca40990ce0c2875620d82ea0bb81523c552d728b8aca30a814a18a9d1d4b3d7ba4318d763998c2a50889022a08a2e0938a1a205875e24aaa9a8f08b9e90ca91aaa59dc6a528f96422a65d431d7ba50889022a0824e286a25207f82fe05290c65ea87f630ca43220da91a9919089431ca2e1d7892a927a432a4650bb03781c21f7871220c4aeb0938a1aa878e1207f91820bf8f8a0a880dea19808e1f7423f240823d1cce53e20f423f05da791048c83e04885f2907966d048c83e28b824e2868a9208f8732256a41e5f3941a3708aea5bc865a7bb8122421a31641a81fe85e8e160a8874e0bd8d762e780de1fa8ac23974aeb093a2c6192a9463dea43a59b473390797b108fc83e205823e2578a96673a41e1cc98ca29d97cea91864a196863a5bc840a10185322048286879483f2ba883e330906f205a9612bac83e632a2f62a599ce3abaa8e4bb8e5e5df96f235d80ee94e483f2058a1e20f8aea178a24e41b814a0bf81fe4318156501506f178a9229538a821788a1a2ea871643182921eb90ba41b8d764098e6643bcc2a20c4aeba48824e2868aea07faa1630b97869fc8f7a8c5a51d30bca822eaa73e43b8bce26991728d44aeba48824e28682fe052aa169fa92d64b39786370a4325b7865a7bbaa2e9a68122a51908607b8596420a17a3858b7225c8aea30b8831a9ecf5607667eb1c5a4fe90a8d765088e663708c2a8d4a7ea20c6a17aa9941120fc8162878a1a20f85f2178aa1607faa7a431977e5e196de3b5a2c6397864a35da94642da76d431ca820938a1a9cf90b64318f260a680ee50893e2a80a945a9ec24e28694125dd97ba5ba80ee8b1829a192a9463de6a172058a1e0bfa62a893966e3b5aa7a0a4aa167756a7b2058a1e98aa3caa85c716953e4325b763cb3b5a54e716624f90c96e920fc816287824e286a24e07f82fe052a3ca20f977e5e18ed63708e5e35d8e1245b9086947e9467bb864a8b196dd20fca8228687169478d763998e5e30a8ed650688f603b883ea9e82a1947ca1a25d90c62f38f2645c82a238480ee37094218f2ca1a504a3ca5ec624f2058a1e093a51e2a0a24e5dfaa16894624f2a0824e286a24e9cf651f5eca51ea85ced68fa651fa8597b9287c242287483b9478839aa9d776aa997b98f2d7765ee8ed603b8dc239782a235da3c9aa9cbaa03b8dc27714a1f0bf898b287a7d22626aa313791958c2d47a50f8baa23ca3521c5a3099e4cc6e9e490aa4298fa2468aa9f0c28a6a95763c324a875e28ba3c28986a9b2d48b3e1f6649f2868e1245c91822f38f8a25da49e0a86a9728690868c58e160a88b9e037a26190ac90290a6a931c5aa69aa3d1c647392ee506642b1c5a429aa2cf423cb6a8717b824e371864eaa0ea56a9fd0321b0469f37b869e3a866cb37b869e9b26a2717b8a1a3708656a896a7b3c99095a9dd026a9cc902055aa6f30c883586ac16a316a1a9a9acbaa7ab507777190763e158d33b08c9624ca7266348ac5a99c4e60786a633b0a37971ac40e7d4598371a9042544877a0c1881690c94f2175864e098835a4df82f60be84de08ea56e46599821a49579004c0123db8209a93cdc61758e112f9cb3e2f96a3b33f84bd71aea4e90c90420c19c6a205aa3971adc6aa97a72e17b824e46586c25d7aa5640c5c6ba97a72e0939c6aa959eee1379485a95c5ee421a3163ffa33685e995e3ee858e1658d6207baa5571aea5e9cb85ee0938a1a205975ea519c6aa91916e3de908211084465d18e126578a8225c883a2998a620b96a5f195864e5d76a5b43c80a62e56a57145a22e43c6a530908db9a93d042a9385e290c96eda93d0420c1881690c96eea9397c6a8ec692a8e6a4f371824e286865aa8b9eee9a68122a9181ee421a31616597ae3858e120a890f235e8fbe3fb85154bbceaa4bb6a4b36c8d9a8b44dbb36ea2fda91cdc20938a1aa51916e3de8e120a78d7607faa432c38e65a51e2128aaa945a8fcdc23168e7e46790863848d763978cfe3996a3b0d6a78da8cd0a64306927884830d954cb920ea614f7dda0d60ec9fd184fe7662f95043a63904179ac8be34588b16b3ca6220b50438539ace84f9e6a3b783528d78a2e3308dfa9549041a0ad4ca03c93797abc4e6a495e6b84f853e33083528d78a2e3b78dfa2fd9eae2ea8bae79a85e29a3963d97ee2aa39f409b026a5f984fc3522058dfaa8ca82a8d78ede28ba68684f8ede0d4aa39a0aea320d488168d78ede28ba686047aa3aa8fa82aa739b9da8fd47250da6f64f56a3b2b4aa3734d8e6184fd56654c94d22fda13da8cc53e1be682b03a9b9d9bdc71603d9c599a1e82a1ce46fb0d48ede1be623788da6f56b3dace14fc53e1b886cb1b2a686397453f0bd853e9a268872d3a231963cc3233d5acf9639acd9d1c2f68368e5e9adc54e)))) (q (q (q (ReplayFast.packedGroup 6 0x9cc864e87c4733048801295a825e9078ed68c9953a3978dc21958d7613792d642e425f95a80120488a1223d825e1cc85d630b8dc219592fa2a087164bf84f62ea91c24b18d763998c2a33d9152450907a06a87ad30be43253f473330b87323e1e43253d8f7f098aaa130bc8f655b958230ba4329cc473313d8baaa5a425f23d8a1295a80120488ed609785ea3df89323978e6235d8c2a1cc9aa6195955205d8156137a9313dfced61dd88169a1a13a35ec716532425f3b588f6284825e3978e6235d8c2a1cc8dc24269aa655447331dd956e2a08f85097ced623d8a121dd881624c8ac626fa68684eaa0e195aa3e05584de22e816aa4c415355b955e5608a821fd817613d8179053ced624ca561004c1222058012547814e1cc9501053c12295a8012547920e48592ee54387162a0aa6a545401304892124828dc23df950a1fd8176234a56a5438a820049502907951631b888aa9d909d004ca8227f895a23487f62a487521c58d7a42790a24098bce41a882e9cf825a097815205380113dfc12220591a2545890295a950e4db950224a8b9e3df8d763998c2a46c9d4a44f94df1398cf53dfe77e27f8dc22058dfa382916e45c9d4a2f3864a9db81fe3df82fd24ac75e24a8a2e8f087da2d6aa9a399536f048a56a5438a82468aa9254552c727fa3a946cc64a196a2c65374c2f1c58a8227f8c2e93fa35207f8d7645c82fe399902695f51a3205a41e3b58932540a56223d950e1c5a13a98a81567544f8f410998204892c63e3906e46c91ae4bb4f8f0488f8e4dd938a1959dc64dba41e4e09d1e2338c6e3708e7e46890a68968996452919e4218e1235d8e6630a84e29c060c73c08f45771c6563709376771938231ba5c68725dc74dd88c628487f63b5a56a4de8a821c58e5e35d897639890c230a908e20a5bdb138a8dd4bfe43253d4f8f20592fea5881224bf9382205938a370865695a9bda4db9d4a45b9d1e1d7892a28b937a27f8e123858d762e78f8e3995d4b370a2aaa4aa1aa39f5bdb4e29bda747c5d690c93656f6c656284a0cd4bfc122205a41e3b598d224c936e4e2a56228486564de8a821c58e5e9a18d7684b897642f9eee1a093654bee43253b52d717592cf90c94e14b1d04266081224da417b240815605eaa714b0ca2e24a8ac5472c90205da849470e92a42d8a8227f88f69cf823ea4c516340a84de1b048870c5a58a221509b2848d7a4268e11433c9764308bce2fe917293050c72eb8e0d42ee1ee384509787f909318e906730888113e3e3c22d487d93e1d56e557aa0e35eaa3225d4de705d81d9221c8d22214d7b23d87f68ce4c6b18e8242a74412304888166328a9667392eea584c632eaa33520fcec21d5c6929b0412304885ee093881637e883e3798c6a94f8f8e24084f6aa1906635d8e6630aa4325d492c24b1895a2a08d7e35e909207f995e3e1914a33d8dfe1d58c625d0509320582f60bf814a9d5864a3df50670938f8e13daa862058de6286a67a90c96593e3c816379a43250084e2aa14f7f18e840a101a41e28b8a969c780760238f262048a7627287e61f78ac2a358e613c9ca2e1d7892a1f74de717b824e2868dc2195aa268a2aa4635d916e3dea3723978e669208fba6578ac22e780de07f87e21d282fd31ac83e9078776048948e90c976689c85ee0938a1a2a48dc6193aa56aa1a95a3e58596163a1720c580ae3588a5e0ba817606d85163ee9bba3fd8f7a2dc90664324a1f1c2916120fc12217b824e2058c6a37984f64658a1eaa1a43220f4de731a812217b824e28688163798dc21959196a89a28a6f6aa4635d916e420995e399a35292081fe30a942e33982fe25c814a20c4de731a81222058a1e17b824e2868c321388de607f995e3e18f262fe91868c24de70bf814a50f947a2ea88f22a087164244c6b04885ee093881631a8de61959196a89a28aa918d763de90823978e663ee995e3b58c2a03b81ce070883225c9805379c8160488c6a2878156137aa8690c97525d997161c58ed603ba6868f29d4931ac12209388162878c6a370aa268a28d7645b8f7a4208e66397a4823ee995e30a8ed607f947250d82fe2a087161e78de531ac81628785ee90c948e50f947a5008ed61c5aa86397a686831a0f615584367d9483f5c5a42a5d44123205883e0488733a98a9611c0e4620bf423f07fa66905ec1da3d89095048c83e093812205e85e295a87023c5823e1cca4325b9473317285f21788cc2205873258e4aeb88c86391cccdc2286851a8b1863e192a972a518d7636c916e3828b9e8f04703178a4325be417b048883e1dd824e2868a921cc8c6a370817a08f87565e6895a90c96e61969eee9a690868c5906a1658e1690e8b6e02c83961c08fcd1d5c90228b824e28688161d7892aaa58aea4228d763998c2aaa6a3c22e79dc642ea94905ecdc21dd824e2868a9247291c2504895a3df90868c5aa9641a8e160a782a250387562eba166233817a9e44f7f7bb8f1790c93e131ac732048883e) (ReplayFast.packedGroup 6 0xd744ef13b8baea5a5523004952164be32a3c28e65620c3c215e580313496c55ebc14a66f5747091a21d5afc16a86b555f2eb84ee33c551f0de837618c550f8bd971d542cdb639954ff05aa50553ac5ca38547a71d488c61e9536f2a980114cfc0ca0ea533b177967542ad0aa3e883094beca1a1788dc641752df08ba8b14b5d08638252c702d80454abca1298252ab9dca54548ec64e098a3b13fccd863fc8bc1485c51688b8395484c90a078520f13484de13893d5367c606367520b8548811481e2d23a851c32828656370824e8a2992a451d0de45182e51cbc72e67751b32728a75468ca122ea8752256905d458c9222b25003371826216390028bc8f9e4585173a93916e460a2128bc916385c91472948ab1433ca0a9cd50b732e869d425c5ea41ec4ea1b04c2f17a85d659240130048c6a30b4f8f1c591453e1c6564834e1b3aba1d136ed6f2177966d31ac34e8a44c2f00491a23e38d768df8c2e31a85ea5af4c6b3e180123e38d768df8c6a30b980223d91a242d9746193826205584de41ea75530bcf8e2a08d7631a8c2e4688f860048dba1758e06425871648092ae4aa92ee7ab975536ecc2e3e191a236e86923864dbb42d8c2e3e38a8235d8c6a3e180124258716a9a8db9425d1ca5c24f8f31a8c2e3e191a2004828a2058f8e37185d619390964588a1242e84f642790cd458e446600509719385d637189fe2a0a3ee4254f8f00490b648290b631a970a3e188f64aa92ae30b8a821c58f8e2ea92ee5d54c6b46890b64818c69451c9fe2a08975433d33e4ce92ee61e50970988dc62a489fe2a08e1245b9172884a39e2f391b20c54c6b31a90b630b8f8646886925938e1b1938e1a8e79161386c262371858e141863531acc6a35d8c2e0048a3e2058dfa1a4822e90f8e660bf863a2baa8d62d4a70a043a5dd36ee43e5d54c6b386899e26689fe30b90b646888161a4863a1018dba1938c6a5d14dbb30b869218e840a18d8506632801208b8f8646884ea42d8a3e42586c23a8902a8e7858e4ab974636ea389386cf8646884ea42d8c2e1a490ce193a43e5d589022eb8c324518e19433c4ea42590ba36f8ea142dd0ce30b509713a86c242d9032267899642550b713a86c242e903226b89a6425d0862218e0e2eb8f7d410d09629d4f7f3268cba6194c2f4708f8646880123df981a23d9042a97975e175826230b8d7608b82fe399814a30a84de9d54c2f5d785d6a97a72e2848c2d410cf7e4688012480904217a96cd410d1c23df981a0048816410909e620504348e96cd3dfd1c24688f8600490422058dfa37086564848f7e175970a23d8a1208b909e5d18a821c582fe052a62a42d897635d8e063978e663bc8d2234ba13542dd0b6430a2aa4239ace39d4f7f48491a24708f864858f7d487dabe69881be64b4f7f3df964d485c4ea48591960989709484d2121728012205822e486c6828f852130049202484521713a8bb6a5a521346886563e184de483cdc2465899e42e520335d91cb08ba3ad470c012410881637e91c235d91c9477c26246551c33e191a20048816477899e27f91c2483aaa29119881221c1761fd8885470c22e47051df3e191a24779201483c5d6482e4465d15203480920717a85d65935203a97a72e38490ba42184eaa169eee5b351df004822e0048816470c2fe09c8606146a1c618f810e9c251a3410966a20590420048f8646891de4b892de4bba2f65bb87fa240a4465eb89fe30c91c1477e4465eb89fe08b8dfa5f191ca35d8db247796ee09c8606146a1c6158810e0e151df7bb90869229669472c22e0bf95d69118a3e3978e663bc8d221d28d2e1f887da04389ca95b51c337184f22eb85dea5251b3165858e05da9fd468d0424b892de3e180122058dfa5de88f608ba44657597ae1c591a20bfa62a46c8d763978e663bc8d2e34ca0e66c8a06695b84360229f5946cc0124108f865dea4465eb87162a088f63e38bb659a51a31c58a824bbaa6a1fe509f28a8232a30a7d20bf4f874108f8650591de478909e51b89fe46893f6175864e4bb947e4f484ee2eba1ee91b51a33e190cf2618011427e446004506f2d487393e3ca124334f8700490423e1822e911906e28f82fe427946e27f895a5218dc22a48dfa3e38e123858d762e78e66397874a90c8ef24fd8d2e0989eee1f6874e41a506f3e18012521943241b909f17a93d141be44651b89fe3708f8e3858bb64f44f8f4219eee90c93f53e1d042505415309c86060b7401341099820488f8e054801241ba41e487921a4bb4013054801241b425f35d90b9004c12200481522848eae0978dc6175864e3978d7630bc4de42e473336c8d9a2c4425f959920248192ed054e56a0048122205825e1cc81521758c2e37086563e192fe24091ca4b3a43253a94ee752892a27f916e44f8b9e3828cf6426cd7641ecc2a3994f8713d92fd054c1521958f8613d86c240a902e8aa90269518a4e298aa71054c81655b9582054953a27f84f624a8b9e90c94fe)) (q (ReplayFast.packedGroup 6 0x39b86563bc8e62217885263589ca6ce9b1a9d68c3d379d6f24f896ea24484e685a90f643a8f6245281e2076816a05d96e61ff876e86ba2e22ea96dd30fc97e4fe88e24fb497f24488e65ce41d72828c4e075897e97a917125fc3062a980aa0d681d63138e6635d98ca8938a0a911822e1de9ace0bf99ce052815e058804625f94025d48a7a85a84de43890f62f38f6225d8712867974230bc8e6379497f0a28a0a370865625f91be46e93f229ea16a44e90de43890e6884a2aa2f390869518e7e25d8e0a29a8e4e3948b6a01b8b220c38efa0968f76082497f1959aa60278a0a25fa16a1378c2e1b0497f3708cc243790e2439a2128aaa92a2f390869518e7e05a817605b8e0a29a8a4e3948c5a2da8c760c3912e0968c3e5cc92964a6897625f806e3bf41d707580aa2a983060d68c4e3998d769ffa24e282a4465eea16a43990869229675075c0aa4f883062a9835a4a092863138a0a911822e5baa24e29ea16aa4690e243990f62f390863d89ace0bf8e66052815e0588d760118e12382897609b85ca1c4a19e5b988e605d81d6037879a87196dd33ac95e63399dd337c0de0b74c4b101a30d30fc7fe9b54ba72578ba32a6a3dd191c8e605da4268848a6a298a5f102ac0aa3b6a6e1156ca9a1ff8926323a19e3128c3e8a140ab15680aa0d2901a560a7fe9a394f5156caa60d286aa0c180aa156901a9a3a33e191a7fe4fe8aa61aa8306156a33e093875b119974a85a90e68c5a9c1191c24e5239766a0185e26089c26622a4be03a96d517dc90a03ba305117c17697941eb6358e6502ac0aa8d98db6119a4e902ac34a40680aa9a38a0a97189122ae90e642190e22f38fda437a7321aa86463848e0a2ea8bae2e88ba611781ea9ff94d907aca7e2a494ee17d895a9058976401900a01b8f6a082800e0ba81ea8ec875a432445f24486aa2828cde9ff956e199863a0ff84e61174cdf53b85f629ea41625d900a01b874f4128721191c34a40680aa9a3853e282a5c62448aba43a914a439908635d8e5e39986e6191874e9ffa272536474f539a33a52e464730a8a0a2448aba43a914a38040ab1918db6191824202aaa41191c0aa9a3824e406834a282874e1918912856a67a43890e643d8bce4218f6285e965a3708e1233782fe052964293184e6a0ba76d337c34a07fa41693146479d286469ff93ea66e85f24ee474f02a8a0a35d874e244a15a43990ea8c5914a14f8e5e39986d630a863aa23857207fa44238194dd1d3cd7602aa68e4068a0a1d3a16a14f8e5e39990e61b586e68c5863aa2385722ba81fe0bc8b3ea6b474f4fca7fe51e40ab02a846736da3be26ea51d02ae68e093901a02a891224188e21198d76191a7fe4fc93e64fba16a90ea1ae4378c5a05aa2128aaaa9d191d47a9af9401119c4669ff93e64fb8e5e90ea1ae1b5a195119ca0a51e922a85a40ab9a3901a1aa8a0a2ae90de43890e643d8bce42190723d880aa85ea536119918e1918dc23848e0a2e88ba659288160938a922568a7a9058976432820699b872205d817241846475d4971690581fe0bf814a13981da05a817686b9741119ca0a2ae90e6421a53685e90e22f38fda43788169d294024fc8e0aa518a7a90589762ea8ba619281fe081872218e82fe41490560ff814a4078fb211786460d78cde11940ab2828aba43a914a9a3901a6998d762828aba43a914a439a31643788160938a929d2922a9ff93f2399853e25680aa33a90ca07f8c5a31b874e0bf93ee217885222b522b4399086500a2724f741930649229971d38a9ff9365418d04a418657f2118a75699cd763978e661b886e630a8e031398cf63819a62699a1e2809477f314838502acd7e256824e2828a92910829a88f85f2380805a432877e02aa8b61c843a70e984c533acc2a33a8e0691081fe25c82fe217874a830646f91ba57d963d04a443657f239a5e1117ca7a25da41601b872207f905241582fe4078fb205286460d7845d95cc176927654f1fcaa71952c4e6963651f257a59e09098ce2646507139a8dd93fc22209e518f03b918d930c7fe247a43a21b8c5a952649f978a46f26a888d918e66e0a6643b1ff891e98e642b03b81dd8fbca9a323a2858f2e6b60bf63b32398a7e2ab90de884a4268ec62878a18b111c0c1fe1c063c32948aad8ecc7f68ebc17697c63ab3e6a21242990dea0463732f487e18cfd7269ff98518cecbae87c632717c85e2590630b274826e8cf628b0e28c5a12f627b95c804589ccbae91b625b1a0a279893ceaa8a952eb1928c5231092ea4bca17e8e28cb23a852d735d92d588bcb523c861ff1fe979187cc4da96361ef1099e2d879c056260cb2e0d740970258981872cef27a261ab40ea2f2a2561672418ab984dceae397612f35da3f17abde521ae9e894aad16e4aa9181771d0fa3f35d5343d903ea5d5d4b1d4a896437a42697b5d1f004969d148c522744e17e3995acf0879d116a9ca0a6a95abf098864e0c55aa740a903a4aae2aa8bc92a9660cfaa) (ReplayFast.packedGroup 6 0x58076076a5de05a850288d992ea5984c5096ca0a29f8ab243a914a43d8f6243890262a98956a44830e20b93e65c384f60768c2e05a97021a48cba096430f4fc97065d28baa95241732828aa605ca16a43990f643a877e4218f6245293ea5c9891213d81e20768c2e037816a5c686920c38cba1d78ea228f87e627a8dbe4ba82dd0c3d72625596fe2ea8cf2316825b22e89e23a841735c78a4660f416f08b921a36d822e0bf814a2828dfa2a994e629f8ab243790e243d877e8aa902640f871a426816e3bc8e5e3988db230a817209694024fea54623ea635096ca0a29f8ab243d903e4389026437a2aa23fa636425a54659641731928ae905bca0a29f8ab243d903e05b94024ee8656699416f2828a7e2ac90f63d8903e23f92a2425965a23f8a0a29f8ab243990864389026437a2aa8848dc29518e7ea4a8a6a29886463938e5298d8c5a05a817205b830e8578c2a2caa3f609686fe1c78e664a58e094a8c65613781da30b816a9f09741426d3f25d4865642596491c6ca0a29f8ab24389026a44871a4a88716948909a20c52a3a448a0a29f8ab243990864389026437a2aa88493e65c592924a28dc2195a54639fa92a29a8a623938e5298d817205b830e8578c2a2ca825a1c796e11c6e9122828a7e2ac90e642190e240990de8aaa2124fca73a4a992a25c19752195a54639fa92a29a8a623938e5298d817205b830e8578c2a2ca825a1c696e33998e0b9398d762da8e09539d4e685a90f640f877e4fa972e195909659054eb13794ed539d71e9ff984536dc24236daa4120bca7e20b54df3aa92ee398803a008a74d4cecb5615c5283022a5b12f6c08e94a49872f698891ebc0aa0758f7608b82fe1eb898601d8f8f1a4a71d261caa657599ce63292ee87f8a0a37e898629f88fa2ac90e240995d667398ca4bb822e0bf814a1a4a71e18e8c3202288361fc87f629d89ce8908ea211d849a32e992e1429665261c98691196e25e28a7a95096611ebcf7608b81d648680aa3dda446539a16a4389026437a2aa88481d653a8a7e08b82fe0528dfa2a987ae87f8ef223e8e5e3988db230a8aea98d8836192a546299a4de5be47af02a8f7691194e685a90f63d890e642190e22f381d653a8a7ea46822e0bf814a28287ae230929a35da80e3e390ce38292821728b9e24b94de0379b1a9ff93396c6d3e299896e5537ca3e9ef82dd4a6ce6634b8e5d1ebc0aa3dda446539a16a4399072438902607594ea29f822e0bf9ace63295d66738a0a537a52a6c680de0b182c24a6928223ba5221c587ae381a0c14a6d4ea53994de9c2a16a4399086632810a011813285489ca4a687daa558d3e34284bd537e16a4399086438902629fa91a0528a0a0239b3a28f94dd6c6d4ea29fa446539814a575a52a6c69b3b4a0882f23b871620b9b228f65b1b28fa866272a1522875a67134a451622cbd22c454ef175864e1b0521b1819219539d6ea9ff97b94a6d29a28f94e553ad7969ff96e1539e91a282929a537a56e9c29afa695841e10b99f2a149b49537c08e01d87de1f8a5fe4bacb9e53a529b98a92824a68a7295b808a01d92ea24288ee50252eb84e858a7dca10a1e6845210da1428518d2a821529b29d89ca6cea5ba40052835b7a7fe5e1522b2389459148c5223668b1236c8521485c4de076520717a90c546fc9122ae4ceb33a82fd46ec2fe39781fe35da761463d40645cc8e65dc506341894113ffcffe50189125df50632399799407e11e803841a814500324288d65034fff24289065064ff30dea9c53e5c22e0bf41d790c81d5379c10a8714dbb1ff88b52dbcd768898ab9075cde6075877f1df8a471758a0a098864e1e0d16aa5d477f2829172175864e4008d62098916a1b08dc62a4877e2aca16a2ae8a52291a1723e590863ff906a38585961e08b1e2db83c63fc477f175864e1b08dc609890de439a2128e7908685c83161658e160ba80ae1348b7248541d737981d602a8a0a3dd8dba911877e85a8aba24494111dfcdba28290e6421a27208b8dc60bf9ace057816257599ce632804609b877e5978a3e287810a87185ca3858e122e78d761fa900b2178e651dfca0a2eaa33238285ca35d8e661df857136ee7fe371826228297ce91197b285a90de439a39e421869218d850614a8dba384858e35d92ea3994f7702a8aa60c183593dac24e6574de70c18aa602a835a0758de53becf6e414497729e8975380c7fe46c88bd379c22e37e82fe6b3814a0578162575a44667398ca0118de630f8e024fe94024fc84e285a90f640f8f6a3999bf23148efa6354f6b91193f285a90f640f93fa13898ca5758d9a36c900a3bec9ce3be864a1b085ea4ee4e0337e822e0bf95d6052a4466b3815e05898ca67380463798c3e3808f763999bf23148c423da4f7737e822e0bf95d6052a4466b3815e05898ca67380463798c3e3808d9a36c8f76402ca762008f6b8e28f693ddc9ce3dac6923bed8ca4814e032a98ef25d98e62244885e6ce98d530fcaa6))) (q (ReplayFast.packedGroup 2 0x67398ca36d8f7608b82fe0528bda05ba2f64bb817229f8ab243a877e452825a28f830e4fe88fa4fe8f8e01d8c32138a5da977430f5758db608b82fe0528bda05ba2f663299ce4bb81722828a7e2ac877e0968a3e43d8f6237e8aa623f98ca57599ce4bba2f636d8bda05286923e384de) (ReplayFast.packedGroup 1 0x25b64a824e2828dc2a51914505cc4d21b0416f1eb80aa57581d62828aa6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,16265550367),(23,14315832778760),(37,32935873173),(38,28507736741),(42,13284499833375),(48,4439367835568378503),(53,52260007),(71,52506761),(72,4060005525695512089),(83,32405564111),(84,14868009003144),(91,21640823327),(92,21998972989481),(94,2038869295148048910),(100,7296518382493316),(117,14109133554207),(122,16797403814541),(124,1792762621751402502788),(126,23930153107),(132,27430351021060),(143,10765),(145,7507624615810182),(150,4476743347355161),(151,2261910049061028261936),(158,48048275),(161,6838365632402564),(165,19248976242696),(169,8953355324478158),(180,12665898739848),(185,2292129221326943254),(194,19657937923086),(196,19662099985422),(197,19662099983374),(198,10066995192540174),(199,21516594318),(200,25543392918),(201,25543392910),(202,13078217174158),(203,25543126158),(207,50675353),(213,59081369),(215,20079519484420),(218,41084806677),(223,31720020005),(224,16524545479372),(225,59853444),(227,20210784423430),(228,21516454481445),(229,20217226874374),(230,5522757997423781415),(231,20217230544390),(233,8389780305698958),(234,30917873286),(256,40024692234),(279,3085762854474521263633),(281,109261),(315,2292093693766685215),(322,8174891275718697),(323,21043477246515),(324,21043474884114),(325,41100535314),(328,8248976114020002),(331,3501244373497613444),(332,15836132241058),(335,99001),(342,8493686171206818),(350,20218434833929),(353,201515),(354,27952979976),(358,8734768647199),(365,13081444705446),(366,67207863),(369,114353),(381,1750497904208129041),(411,13080366488687),(412,2290928691128840724),(415,34276195990),(423,66968759),(431,11267742699386935),(434,34410427041),(446,30249676976),(448,5984586550283113493),(456,11406618723912196),(457,11406619797654020),(458,22280833894933),(459,28642218649),(460,16867739141282),(461,24204447889425),(462,15696548434117),(463,14595962014340),(464,15695473642116),(465,15696547383940),(466,31865277069),(467,13834340398041604),(469,67239665),(470,581254159381410531061804049),(478,114241),(479,8328092872223),(480,1043991537519855418902),(485,27432946341),(489,5911824375046506504),(495,16039743163012),(504,15970888681608),(507,4584117925593064654),(510,8459658733853248),(513,29851490955),(516,16108059989642),(524,11688643994617868),(526,6146716136465008652),(527,66970337),(544,11759150178276422),(545,1425851497592925201),(546,11759150178276366),(547,11759150178274318),(548,11759150042745870),(555,16383207118022),(556,14321487285390),(557,16383207117966),(558,16383207115918),(559,16383071587470),(586,8178264715401417),(605,11970671011736132),(606,11969020535539732),(607,4330716142911122449),(608,20080727443972),(609,4367979984651125922),(610,7931148401453197),(611,127701),(612,32805062804),(616,26267917777943),(620,7642263195390348310),(647,7085755747341444),(649,65383108),(661,1356409126571194286091281),(682,16383071558791),(683,24202299093072),(684,47270115416),(685,47270115408),(686,47270113360),(689,34418831568),(690,30255718560),(691,34418802329),(692,34418827424),(693,17074301002407),(695,21041730053650),(702,32274487459),(703,16524544690380),(705,32677944012),(707,16799417866388),(731,4417793065786318904),(740,8142874722520726),(741,5316783586016496644),(744,55156429),(745,55942861),(748,8742243837465118),(754,12674635349135400),(755,213845),(758,28507736717),(761,8742248823246024),(765,33349030600),(766,217929),(767,600858610633168710823984),(777,1145012110905374600156322),(779,4903334713960964620),(783,157486317770652145956539542563871),(786,6837540998161542),(792,13237654147853849),(794,115353),(800,10387094950400016),(802,8531211577296034),(803,16592452820682),(808,4602202692574348450),(811,166693),(823,7612489329616905),(826,15284366029460),(855,31871319250),(860,33081648818),(862,3824405809783394328),(867,8777776389260450),(871,14868010840724),(877,109260),(878,16383207119502),(889,7084723748284551),(896,16385086167694),(899,25854794059832),(902,66962073),(910,17625670340792),(911,66974361),(913,1211226878936714068979862),(914,32140284616),(918,67229813),(924,26267917806702),(925,26267917806654),(926,26267917802558),(927,26267916753982),(928,13449173917031486),(930,4638443147196727487),(931,4638442666026172607),(932,34426711278),(933,34426711230),(934,34426707134),(935,17626476174526),(936,34290130110),(943,66974401),(945,17624583208096),(954,65389249),(957,7009925527627107332),(958,166677),(959,7081983121665035268),(960,203559),(961,7154040715702963204),(962,17693851901673),(963,19257708261896),(964,199463),(965,25786608656),(966,204661),(967,191301),(968,15696548432516),(969,15489718126728),(972,203529),(973,207625),(976,201485),(978,199439),(980,207631),(982,84613),(983,217873),(984,221969),(985,4439367835568381575),(986,9859947973849620),(987,204565),(988,191253),(991,8988468931772494),(992,64086721),(993,2292093899925119007),(994,219929),(996,4476739046882841),(997,78476),(999,219935),(1000,221983),(1002,201509),(1006,9859947972275208),(1008,15240887951174664),(1012,199475),(1014,213805),(1018,16316367477445),(1019,201523),(1020,48318100),(1022,21380497698864),(1023,8458018991940160),(1024,7261187830223424),(1026,32804018829),(1027,204601),(1028,3322579573783420494376),(1029,28506688165),(1030,130753),(1031,8601228253128764),(1032,204607),(1033,213837),(1039,222017),(1040,8987298846316734),(1042,201541),(1043,203589),(1045,207685),(1046,208709),(1047,572496579138410235064342),(1048,3826313671841194560),(1049,14183645927050),(1050,7588219999861902358),(1051,16315023724741),(1052,215881),(1053,679988677786627498800067080),(1054,11263474170614289),(1057,215929),(1059,217933),(1060,14183645936778),(1063,28641955993),(1065,217935),(1066,23025192283150),(1067,172869),(1068,207697),(1069,66952887),(1070,1118157802926763438128),(1071,215893),(1073,13237654560993321),(1074,7444104811786046486),(1075,2183901960056381496),(1076,7011619336587609122),(1077,199535),(1078,208745),(1083,11697508807116812),(1084,39487557129),(1086,208751),(1087,201581),(1088,6767926818665001),(1089,19662099985433),(1092,203625),(1095,24202299085329),(1096,17615853013034),(1098,66940559),(1101,61711567),(1102,15594727956),(1104,3405716269398484089868),(1106,217969),(1107,11300861594058266),(1110,10351841726713381),(1111,5840788570236004868),(1112,15490927663776),(1114,11300861057187350),(1116,1903624281370101055505),(1117,12401973649261133),(1118,2236369828554684335266),(1122,3085761198471618767889),(1123,3718016174550978624),(1124,1750639122602799633),(1125,2292090394021740054),(1126,66970271),(1128,572496741267790260105238),(1132,58299591),(1134,11980297512202325),(1135,24204447887377),(1136,4476743348141593),(1138,64056985),(1143,2292090394023583775),(1152,48050805),(1153,13237654560997929),(1154,4223194640615052941),(1155,62947889),(1156,4903334301640431624),(1157,9575655494917132),(1159,3808369102938468369),(1162,3826308243002532368),(1165,1681505132091699915806),(1166,2290839871045146),(1167,165),(1180,31733926048),(1181,896254645896069791254),(1183,84621),(1184,27423743629),(1190,64086737),(1194,13273251916853310),(1195,25854782762537),(1200,34418826953),(1201,3500503231390880388),(1203,13764315343896),(1205,14829473192530008),(1207,50672268),(1209,27425327757),(1211,34288796834),(1214,1117904826879797113366),(1215,16513104899096),(1230,16799422050452),(1231,30917873295),(1243,30230747679),(1322,2183160402529759764),(1335,34288796813),(1338,11267322863697425),(1339,11267322863706143),(1343,17551438222351),(1346,121045),(1347,8986610814195766),(1351,97443),(1352,1885176131572788641304),(1367,6633563740597944873),(1368,15421656855129),(1397,114368),(1398,31733932196),(1439,29976774816),(1455,27836912143),(1489,4403021346264126598),(1515,4968431209455181),(1536,8459657521693233),(1567,8741145934869076),(1568,20218437193225),(1576,53549703),(1577,114340),(1578,64309901),(1585,31864488113),(1586,163),(1587,15283963398797),(1588,34288812751),(1589,16316367477389),(1590,4494255868357217430),(1591,91313),(1593,29976777892),(1594,4402316901569611917),(1596,29976774796),(1606,2069644977964768854033),(1608,4042416647720444480),(1610,8465531026969),(1612,67236565),(1614,48588448),(1616,3886359492452067062294),(1617,49891989),(1620,8495405637407428),(1622,34290918126),(1623,9859947972275220),(1632,27020186634756),(1633,1750392832935080982),(1636,4601497422166322841),(1637,17140997254809),(1642,48587429),(1644,17143550808771),(1646,2183901962205174328),(1647,3806589404092940),(1651,113859),(1652,130755),(1655,55937177),(1657,32401103555),(1658,32400841411),(1659,20285677914628),(1664,896327230841352891409),(1665,19669758524954),(1666,6891571704803900954),(1667,17692763441300),(1669,15969947562632),(1681,9579574526485004),(1683,106179),(1686,16524542583437),(1701,109216),(1705,22076029452862),(1708,15349993005121),(1709,32808217284),(1711,19662508932622),(1712,64080549),(1715,78483),(1716,42018829),(1717,22454276740),(1724,25952346272),(1730,65394881),(1731,17556937978518),(1732,55153823),(1733,14868144796308),(1735,2199184760562448612881),(1737,16453806430351),(1744,11759152459977801),(1745,41759380),(1747,2198916836179791387780),(1758,17075376607974),(1760,17074704732902),(1774,8329029759496),(1778,3529349403372005657662),(1781,66974391),(1782,12955629014522433),(1799,1804118820294498826),(1802,4185825808144715817),(1811,28641167508),(1813,15420841304653),(1815,196417),(1816,19731230257200),(1818,17614213505579),(1823,2253678528049456635916),(1842,15966583986280),(1860,8601647826961570),(1861,34405959820),(1863,7895334386683935),(1874,3876957477182025),(1876,24273158962232),(1883,3752634158430305809),(1905,188199),(1946,9058972856847502),(1963,17615850340921),(1979,56404766239),(2005,16243344099390),(2017,9023439091300913),(2043,24202298039885),(2053,2254762350482360162346),(2071,17556679805063),(2083,8493819694731312),(2097,151309),(2099,1173551972791378803768),(2100,9021518455545921),(2102,53565088),(2123,63281781),(2124,8177645703238340),(2125,66971873),(2127,1173364702432691474763926),(2131,2180901626505864466473),(2132,29851458187),(2133,24202295128593),(2134,24204447855121),(2136,26289259703839),(2137,24204447887433),(2138,92324437),(2139,8319469927309884),(2140,19662508932634),(2141,81561),(2142,25854794034713),(2143,8530935485400226),(2144,25543124622),(2145,6597218146120390159),(2146,32140284620),(2147,10103969626205192),(2148,2182033468607962120),(2149,62749839),(2150,16040145817797),(2152,34418825929),(2153,32400839327),(2154,43109359689),(2155,27836912270),(2156,66954442),(2157,16383070510219),(2158,5984022775561750540),(2159,181077),(2160,7084724688596104),(2162,4584399468476055612),(2163,32139754706),(2164,67224217),(2165,16383207117454),(2166,15489719176334),(2167,33483506336),(2168,16316367479501),(2169,20080727443977),(2170,1118157381336404369464),(2171,11703814486053),(2172,12955628209216041),(2173,1173551656130955472944),(2174,15695473642133),(2176,48328358),(2177,16520376848465),(2178,5174290599591316502),(2179,12527377613369),(2180,211743),(2181,10351220562611727),(2182,101029),(2183,32805065364),(2184,8053618664981),(2186,65389209),(2187,16315023723140),(2188,16524543891627),(2190,61164180),(2191,6677218756628),(2192,67239670),(2193,2292127782252592666),(2194,20217230544935),(2195,66970317),(2196,2092913038010362900),(2197,89440853),(2198,16936043635862),(2199,435270817099997948942344),(2200,15973171958408),(2201,34418831520),(2202,65389216),(2203,6836921314907270),(2204,13237654151786025),(2205,65367705),(2206,6838846667426948),(2207,50687647),(2208,48054431),(2209,4223477354689299618),(2210,12117482200615),(2211,55918745),(2212,82073),(2213,108053077),(2214,81941),(2215,26267917779511),(2216,33470115487),(2217,67232461),(2218,211839),(2219,34410426528),(2220,9024343485289144),(2221,181057),(2222,59060884),(2223,93855),(2224,8773574548860052),(2225,97463),(2226,49901226),(2227,66972913),(2228,8988677133927586),(2229,9024343482937401),(2230,9024343478686265),(2231,55323177040),(2233,34426711199),(2234,34425122999),(2235,2216893055793504510006),(2236,220001),(2237,130743),(2238,32805067465),(2239,32805857940),(2240,34290130079),(2242,2051089095895263287940),(2244,8777913827689634),(2245,215833),(2246,181017),(2247,12426138184068116),(2248,16524007542949),(2249,7190135111184921),(2250,33348770537),(2251,17626462240927),(2252,4265433113072184),(2253,25854790888985),(2256,16524007018663),(2257,13287603134624),(2258,59076255),(2259,4475093415652895),(2260,13237654829437496),(2261,34284613792),(2262,34267545238),(2263,30255710880),(2264,50672264),(2265,131285),(2266,5047132831443332113),(2267,196431),(2268,8495335842613384),(2269,31721543205),(2270,34423030473),(2271,64072345),(2272,55465242143),(2273,16868546303180),(2274,8989020060222626),(2275,7444104398663094806),(2276,64320160),(2277,67203744),(2278,9024753373904034),(2279,211767),(2280,27417449609),(2281,6128983214411520585),(2282,5174009330772516366),(2283,3085761198471752987665),(2285,29039083673),(2286,59076249),(2287,110805),(2288,24202298040347),(2289,25952349856),(2290,64312460),(2291,2183901954535861268),(2292,17618139967136),(2293,53815429),(2295,29851492045),(2296,14044322950804),(2297,25549422222),(2298,131189),(2299,2227056066491543291042),(2300,64086733),(2301,16593392079502),(2302,16798202291362),(2303,65397453),(2304,28321164849200),(2305,66974398),(2306,121061),(2307,66970302),(2308,11548799724179985),(2309,7984500744212),(2310,1089531021538735185942),(2311,63292105),(2312,131321),(2313,211791),(2314,4902736167317021198),(2315,32797451427),(2316,183),(2317,67239607),(2318,31998188233),(2319,130801),(2320,9857679023157780),(2321,109209),(2322,11266773109730857),(2323,65383060),(2325,6633282058657485329),(2326,4617887823574356497),(2327,4902736167321215500),(2328,678283755767431235465649160),(2329,131181),(2330,6486037373407781),(2331,1579910274683230272365070),(2332,12428414269042744),(2333,8531211309384866),(2334,9856648229432328),(2335,24265498044424),(2336,13237654827074073),(2337,4265427729658390),(2339,8177645701639816),(2340,2291818251895485859976),(2341,30252831392),(2342,4402949244878872597),(2343,3085762254072306213390),(2344,67232485),(2345,8989021002106018),(2346,4902734448390578700),(2347,5588619561984085017),(2348,20438127238),(2349,127729),(2350,12426138184068104),(2351,3418732770896904),(2352,3397937116681733447728),(2353,7471614260455481),(2354,48053902),(2355,21648183942),(2356,1792258147742279864452),(2357,7895344994361935),(2358,49888921),(2360,1951427610150745147714569),(2361,276136600307031751799606276),(2363,23932512403),(2364,8458432946422353),(2365,11757088457373198),(2366,16383207119558),(2367,93843),(2368,8601228251555948),(2369,12955629014522385),(2370,29167271566),(2371,47270109209),(2372,66974367),(2373,6836922120737924),(2374,8743762542094),(2376,2093089445217868361),(2377,38545963096),(2379,65389264),(2380,33483506384),(2382,8330640372232),(2383,109257),(2384,4265087366884905),(2385,26267917808190),(2387,11695176778029585),(2388,4006810749037784198),(2389,5064866169173584910),(2390,13764335571590),(2391,26267917808238),(2392,34418830032),(2393,66962103),(2394,115413),(2395,15283963107972),(2396,6026879402484973073),(2397,26267916729371),(2398,26267916753995),(2399,15283964451469),(2400,16314604524676),(2401,17624456602828),(2402,171807),(2403,185157),(2404,13764333998724),(2405,25543126031),(2406,13770376155782),(2407,109196),(2408,491939214894153164399112),(2409,30253617824),(2410,32405557920),(2411,5987930166754581060),(2412,27417975428),(2413,14246448278663),(2415,15695473642125),(2416,13357525057695),(2418,66970295),(2419,17005708940430),(2420,16524814698700),(2421,8989158978454690),(2423,2217796525469534095496),(2426,120949),(2429,181071),(2430,28398220532798),(2431,13699912116360),(2432,34426712814),(2433,66974446),(2435,6836922119429764),(2436,3501489495471629444),(2437,26088916127),(2438,16864778488452),(2439,16864778488461),(2440,3699788614817092742),(2441,66945689),(2443,33484302002),(2444,8953347644386928),(2445,11689678545656332),(2446,16383207118025),(2447,8706511870202504),(2448,17074703671945),(2450,9020277463477791),(2451,13764470313604),(2452,1390297527842778086133766),(2453,2093475991198667276),(2454,16313948932740),(2457,120510),(2458,75789),(2460,11968745252885012),(2461,53815435),(2463,276136600307386213720409092),(2464,24274246069785),(2465,17620693782725),(2466,98994),(2467,98999),(2468,13238067549745208),(2469,31869741716),(2470,41775033887),(2471,33201667726),(2472,12963875762249776),(2473,127681),(2474,3418733584072218),(2475,47270111824),(2476,34410426544),(2478,34425135809),(2479,4265293523480089),(2481,56992970),(2482,34426708663),(2483,9024343216844977),(2484,22454278793),(2486,47412178463),(2487,8740414975519),(2489,3811544745261477166102),(2490,9023791846235824),(2491,61164164),(2492,5858697831980762146),(2493,2364718854468794602009),(2494,3500820990655270020),(2495,9024755926926498),(2497,1750498728841849876),(2498,27425315460),(2499,9859944751048721),(2500,1173569424516829969463),(2501,9023584743825038),(2502,8495405637407368),(2504,4476536652054038),(2505,17624591605408),(2506,14820949679419924),(2512,9857679029449236),(2513,67213472),(2514,17479206497808),(2515,16593240528004),(2516,17615852960293),(2518,14321487285439),(2519,15420046226005),(2521,8213862748890262),(2522,4439755275993715350),(2524,47276933720),(2525,16315023723157),(2526,23666968716),(2527,30253355680),(2528,31719973413),(2529,27832959135),(2530,34410422432),(2531,53574816),(2533,11759152459979278),(2534,8460703375923343),(2535,185097),(2536,271296174662301883736263684),(2537,25543392915),(2538,50675348),(2539,5588936221332890646),(2540,16449501216406),(2541,63281857),(2542,7332188635868808),(2543,15969947823752),(2545,24821163379204),(2546,1034912775658805414404),(2547,47270115353),(2549,8177439543233672),(2550,16314218419850),(2551,28642218644),(2552,8388202041261710),(2553,17626470629535),(2555,11760047558270534),(2556,9859946764315668),(2557,6362888918982235148),(2558,2183725627356782640),(2559,8743639346719),(2560,1034912703778240876550),(2561,4263984624316945),(2562,3735817413582200452),(2563,16864779537037),(2565,47276409436),(2566,50675340),(2567,8458288501137944),(2568,34418829984),(2569,2183901753897938985),(2570,7469543536734217),(2572,16240656586812),(2573,7330466070831164),(2574,5992634760854028),(2575,17615018805773),(2576,34404386956),(2577,17622441762509),(2579,181009),(2580,62212740),(2581,1173551972242431441934),(2583,26881104521),(2584,6203733590430247),(2586,8315216172472381),(2587,67226317),(2588,17622037535373),(2589,4401716974616345136),(2590,189281),(2591,8425382912039089),(2592,7083486392946823),(2593,16868546287787),(2594,16524545464485),(2595,16524537583269),(2596,8315628489308208),(2597,47270109257),(2598,31328406153),(2599,4402421487757457456),(2600,7262026296771153),(2601,8317004495751216),(2602,54357663),(2603,11758256689549838),(2606,9058697573914277),(2607,8668024525903510),(2609,34290098855),(2610,14177456166025),(2611,185127),(2612,1034912775658805415430),(2613,17074704732876),(2614,12407864320630286),(2615,12955629014522416),(2616,64309900),(2617,48581260),(2618,8458418553901073),(2619,20217629527567),(2620,14177456167558),(2621,20218434833926),(2622,32140284639),(2623,20210784423439),(2624,20218434833935),(2625,6489131755068493864),(2626,6489096157701104168),(2627,16934844335766),(2629,127724),(2631,8315629300930608),(2633,28389473530902),(2635,20149715357199),(2637,15418974089364),(2638,34418286756),(2639,16248023851068),(2640,7928599977949232),(2641,14539889302847001),(2642,572496741761678349201456),(2643,17626474593484),(2644,30917873289),(2645,31320526473),(2647,7857129171729937),(2649,31320526470),(2651,16039725567108),(2654,17694253765287),(2655,7473256136221261),(2656,7858781682745385),(2657,31870779569),(2658,31327617201),(2659,98969),(2660,18224093612548),(2661,62212749),(2662,27425315465),(2663,6885976767811042841),(2664,59853449),(2665,4330500226315229712),(2666,61164169),(2668,29976774669),(2669,41101321746),(2670,59853453),(2671,61164173),(2674,61983397),(2675,8458008239550985),(2677,16792291459725),(2678,4331844943832257678),(2679,34290114238),(2680,9022622398495896),(2681,26887393924),(2682,1163707055740167713790601),(2683,4277589817570957960),(2684,8354667073706632),(2685,15418974089237),(2686,1324332114873857926512153),(2688,93759),(2689,1118157378512045748753),(2690,47270113357),(2692,20438651524),(2694,6019629290723229201),(2696,14937676148402),(2697,4476745898278425),(2698,22347262216708),(2699,2291984222296489494),(2701,34423022257),(2702,4638196160793234574),(2706,17556412662946),(2707,13237654554444343),(2708,60141781),(2709,3885223525966516335126),(2710,1894047872303763972),(2711,4583551040603061791),(2713,9577925250914312),(2715,5984762472143557644),(2716,11688989202617361),(2717,14679660830168081),(2718,14501465305652236),(2719,28870920663088),(2720,572495875448765805507094),(2721,4261783183310361),(2722,137993),(2726,8354461990884038)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33964,get4 s33964 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33964 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89957ab0ce83215e9c04e2c688265e6c79a1c857533ff977a24397bd5d0cc6e75e49a319589a15cccea632ea601170e1ae90e84b212d85c1268e2aa88489a15c6ceca8ac56ff0c58312267a3c15bae426884a5715b9cf9a8ea90a6265888d42acab62ae8a4a42a4e9f05da212909882e1928e9e316a49d4bcc6564a8c8e64a5c82e43796e536dceae9f944671198db525dc9f625d519327ea6713c2cd0a3c24a572378a55462c8de4625147231a25d30bc91224297f516fc11e16242873b486ed039c5be29180e616f828605ba24e522834a50784e230ba2f64ff4c2f2a78c2e51da16a43d903e19386c217393d9418c65631b921916fc0e60d2828605b85be402cc3e33aca4208b86220bf8da6390a9be15c4c3f63289ce2768dda3748a76673a17e200906116fcaa6524941e47c8cea5198a9a1c78c2e3bc947627d8a7a16fa34e90c8c3d33ad49233a90de8e08f8f90c93fd33ae16a51d82321cb8f8ea2594390a1c2862a799ce6328cab1a48caa18d8cb2a92852a7444cdf3a1a86e8e24cab2a799ce632869218e8ea21028de237aa38a85fa40930bc23233a4a471a4a405117ca46076428790c845e0a198ca039834a05b8cde290a3fe5e98c2e2a68ba2673896632d8caa3639d11337d8ca2a992f24a58a9a2e899ce259871e3bc8e6232da17d1c7c7fe632871d117e4321174a47052a4c11c7cc4e2498a461568e662d6a3ed117c28631698ca039834a05b871e8ff97a61178a9a6738cde40297ba5f3a16a24490ea45284e633b8cb632a8c2a418cd8e399500b40290de85a91465ba8a52293852f098852d402e2aa62292a239e8e7e2448a6a26b9985337cba227287fe192863a129900a22c471f5f496f65bfa3822e890de257a16a5ed4287039834a464871e8ff8cde37786161a082861409ab26734cdf5e9a3fe290906230bcc2e85a8cde5b998625cc985a37382629c88735337c64e195975130bd0de43d903e3d88c2e5c697428e098724cd8912337574325f973a4a78cdf13d86c217298ca6b395d608b82fe0528162078a30a337571b19386565d04c2f43d8f6243794e619386565d984f630b471f46480e60d2816e90c8aa64bc92962e8871e2728ef293e8e6208b885e0bf52974a590de85a92ea5b997fa1cb985d5b9c17623992aa2ae8a5229289960c4a58aa86529753992954bcc64e19597694a5d8768e0973d464c0e60d2816e5c6845e418cba2272a4fa402c22e0bf8da6402445f5e9a3fe4648dde185845e437a16a4a597b25ee979a4188a522928c6e2ae90ab26790a9117c45e4b6828709c98ca1a0828618e96e6170445f909a21209c98ca23994e6192863a17092f211793025ea52f309c864a170863a63292f25eac2865b9c4060e8a26e0bf51935b9a16a5ee979a46496e95b9d0de43d8f62622988e5eaa3825b9588f1398c2f30b814a3e5588b5f3a3825bc57a708ca44d5c6caa65f496fe2e8871e90e89ca2578ef25e0a4fa5ed8e62281885e16f56ff5e988e65bfa16aa2597b61cb97815bfd7a646496f6437aa0253956fb2948ab542ac17642a88895b8cab685a92295afccba499568305d88e64aa8ab619290de3a8a2129098c5a91b51475ec92a2244914555ae38245154e7239882d268c3120c58a6a26852eb242a8954aac8e62ad882e43752a734e8d2221d52a35eea3825ba529785a90622ad526f28189f65fb52671a48ea1486e2128aa8e7a39f8a6a68151bb195902a40e916a8aaa2f29dc89a146cc44a72e51931968176239a51a20b8a4e451d0de2ad50ef8c7a159426d3ce03b9681425d0961b686e27c550977cc86e67bc500771e81c27644f8f23988d651da7de50e4f774f680ee5a34ef717386c1393ce7e2699bc9039c0e60c18aa61aa83592bacf7a8c5a2124398ae9382e1ae123a4392aac7fe2aa40e703983062a9901a0d6430b03a8309321e2f23e78aeb9f38a5244142e7283824e1968dce8d3992a29482e516fe16a86f91b908fcb32016a4e5039c4660c18aa60d6a6a69eda68e05b80e65da9586524989e62389128568a7a43791922ba40e70c18aa60d6a6a69a3846605b80e653ea6de55a40e7283824e0c18aa60d6a7b69a3846605b853e16fa7ce8d390de43990f64ff9762884a4268c58f62244823e03b845e03945bf2948a4e29e974e196852f37382e50a1c15e058828617085be0e8852d08fc23e0a64a6369e8a750c2c5da0a8423f07f82fe052aa65039c24e283823e03996be0c2423f43d8f62439a3165ce823e591430b43d8f62439a31658f970e08fc0ea13c823d039ca0e09390de884830a3218a620bb82ea03980e249b963e49996463bd8efe86ba43a24790063ef84b217ea65108fc29a08f81e1321c24e43d8f62439a31691882a12bae2aa884965685896d9298ca0e09390f63d890e68c580ea9189a01291cc861c7482f909a21205d83160c489aa93d47af09383151c7ca9a1ff892646ca4f91c6ca0a4aa464707f82fd14cc14a43b43a71a083a614c430f10d9f71) (ReplayFast.packedGroup 6 0x2ada6da4e941f3075944623e8a7e9c48aae43890e6409a31607c814a30ca63507cc2fa0bf81fe8d3a2b293941d72db947a075947207c94121388e7251d8dc248a937a28685ee90291523bc93f23978652097640b07c94122db947a902864a19586524e993f20a097a9902ce7251d81f2504922a4de85ee28681d651c84e22db947a87d86c22ea903250ba462925522b2db947a39c947637081d651c81f250484e2937a40a0d38a369258aca50b88c22488baa5168c6e48a8cf1937c64a195a4dd902c1f22db81d639c8ef251e941251d946e3978d76282871aa93a4324fc62eba1c82f948ae5fa44f4e7307c941239c937a48a93f217482562db947a3738652075947213886c240aa39e8e0858e4e9a1c31419b331a3863548ace72454916b28c8ece8ba51534de81d651c81f250484e22db947a51b8a0e8af93a6195824e45a86c217993cd39ccda61888e6688a946e29081d651c81f250484e247691d630a915285f89663748e422e7922a0cc8e7148ae22a51b8b6e51e81d651c82fa214885e6cc8ba248a515351b8a423768e422e78bd650b8a062418cf6454a2f285941f3a6381f16cdc26e042a1c16cccba229d945a6cca8fa31b9b3507cd37a9028b6e51e91da47581f24e9865a9a393f1902cb6e51e91da475a6a651d81f24e9825a51b8a960d48ede8f3c2fa668a87107cc336a06a7aa19a816207c429f09585e20a74e7303993a5075e2a68f38c4e2db947a47691d63b68eca3b5941251d946e3708a0a07593a60cc937a902919e4398ab22ae8a4e2308e661c7a5468a78e72516864a4fc8c5a235863a18da4ca50b840a35a84722618d4d8f3cc4e8f38e6593dc42680463cf35d82f607fa45251b8b6e51ea3fe9ed94765048dc28a4937a17baa2661ca3ce4e9871a092864a0c864eb17a93cd939d3a60cc9379937e4da4e94b6f2dba49f40694112dbcb6e47691d692794763a9a4c39758e5d927cb6e32e945a3269472316a4c24e98db6927946d36dc33a36d64c32db8c9a51c8cba5168a8a930946e3aba1a2874a56650b937a4fc87522ea8256193a3364be916e297a925930cb6e326947232e945a316a49f2388882922d55e4f34b6f47691d692294121a793f29278eae3a9946e51d8b6e1df93a52dbd1d6476a48a504869e4fca49e3ab946e3a9947637185d62828eaa51c86a63a88ca23788dea068a17e5168e662388b6d927d1d6476a6fe3a4648b3aca48a3108e61922ceb2a1ba46f8e28e91328e69e3a8486f274896a29c832e219886e023a60d066cba21ff89ca25a896622b88b2328819a0638c52011816221b646390294725049086370a4822eb93cd902d08650485ee286a46251e8dc23848d769029412286828a51b835a8af8e664fc8c4e26baa0a51164630a2a40a4668359914cc4e90aced6398640b3b58e6231394462a9833a4e9801292d94758fbcdaa2cf8e398f6c6fe99f62ff9a589928bf8862288a5bd309c9622598a723094f1f2cc8f1d426e3da42680f603a942d8f6e82a54a63d32d187458f0cd2a218a8d53c7c9724578f1e36240d327185a603463b379f841e78f63af10c9e2d034c0d60ea80d227b63ab1149e4d8dbe92e0d7591b64694158dad77a237979d8cfc02a0068119775c02a006811172be832a1a845a10b9cad35bc06a01c9dd5359cd6635b856d8ceea1202da4da0694e3738d87ca2fd451335885118c7cb3601a835d8c3cb260d7630b0ec835d8c1c1a29f862e3a92a1358acc5d29d0625f2d18bf188dca168da622728f8a1e011810a1f7620b3bba72587fc67a9e161eb3b5a725871c1765baaa790b6c2da99382d186fc69a936619f373aa2d865cd2a2fd4f7307b8972358820e3dc8d85858db263a4615f07b8209851c3b60f69fa57dcdf72850e5de255613b712879a83d613300f802605960c300e80220595f7328e8a322555f3301c904a30c8721202c80a22f5d93233a85575eca0a87a5ccf23f815672ec99671ee84e0765c271a58e963a689ea9ec5bf30bc81f16f2c0a201381aa0405b4b2c68b721e78cda2f05b3b2c890f26c6c7226acd04a3ef5a670b08111681cb3a660598f25583525df57bb77a840e78b51b35ee91b1410c6962a79041267db269a747ab26789aa1ea5987865a30164bd98a6638a7530bc8e630b588f2a899cd622ca0a2ae5877909a2aa269587328685ee384467719da3d1325cc96656586328c8ac55f3def27ca83c67ae57bb5ee97ce10d843a74d57cf5ee9d0e113a8915eec452115843e73e51b35ee91b272c845aa2451b311191b15eedf0a73384427d1459737385955bfe426884a3ad5bec91e84c445f86b816a13d845d265ca7e23f8ab5220d13e454a4268bc8ab62ae8a4a265888142ac90a90a4f9f37b8ea1269c88e22289a695e431b42a8e7646791a641a8f9e297831942aca6a296a20a0c64e830cea5a926bd0e63708256194aa55224c8e65ba90de5be90a90c4c3160c489aa26b8a6629a88928db8e815b9c8e653996e643796fd5ecc352)) (q (ReplayFast.packedGroup 6 0x3a88a768548bda4f387dd17dc5f642a824a965521385590f63d8979a5d59d5253da59e94f814a5c380ee48461575e6975685a92ea5d2a53e5c35d5333aa176571419b25f819a5c95a0309a94aa121a4d9454ccea5719a020cc9151680c2865bc94f6263974a85590f640f9a0275461575e6a16a5d55d535e69756263974a29e8cea57193fa0a196f253d8a0e85a90f63d89d521b0864a59480ea516a4be07f824a0bf832e052816a0745d534fe828613796f133accea754a3665d25d5333a979a5d59992908976133ad79a5d58cea5d98ea65d898db05b9d526369749754c16e6a55bf391194f5664c16e636c2f60a196f285a90e68c581fe3da98d933ad79a0a18e6e3bc999233a94f5664c2865bc86565e69992680c5e659459935d58aea283828a0a18306a7e579b5e68c6a53d579b4ac92b6680979a30695c55e6d79a369976235d82865bc92b24ad9991680d79a369976235d82865bc92b24ad833a5719993a8997663aba2e23a4595b09385ee46558db08b94f55e6e1365d992b24ad8e5e31a8ece53d97625e6875a571579b0ce8c1b0bd868e475475b0a196f217b824e46584de4fe47033068811184e316a9f42874fe86660a1901a5d942871c095c6a6394f609386aa1d683525d5816e03997625c98a7e85588fe43d86123d8979a0a1475b39b8702571a98e53d824e1d697563ba9762004a6325c9a4965c3a486594579b1339652055a4a9184c5ca68086111d6caa61aa875a5c987fa39c97611d6e98e53d8702571824e5e68ed21d697615e6d9a68f3470319e83364ac92b61c0571b93482e159bc9e21f74613594861259b56e32c89799275c69618e47bb27589be27989ca9d987ba2fb54ab0cc831d51ec396a338bbd221c656093888539fcdc239f54777889e4a1079de151cc16e0044e032a68e0144ad12a932546f09ba5b5516e47e2ac482b2eba455186c34a18647a320a8cc61e8520f483945a59b84e64ef545b13584da50654474e58012502542f2a7a1524f38a75504ca9e66453f30dc837612f53cf873889a20453a72eb85f2a81537b1a1a2a14dbcbee2fa8dde63652df4b7a16e83e8cc683f52df840a112336a119476d1da9e0a3767f651db7bd9f461069ee1186c272186a3b68d892de270a9e939cce720bd4e5b82e9f520ec9fc9364c15e0be4d0f84a8e068454cdf0f883ca7af4bff7ef83b27cf499b23a96e91bdcd0e65642cb2c48bea364852a98b42af0b282ae27b41d72a8833a85841430509412199814250481d633786f24f386f613385ca3a19476266937a28684fe51c8bae39693a60c8a32e87f89c651e945a2ffa266238946d396c14250481d633786f218093f2406a64a51e4cdf0509412337814250481d63968e8651d91da51e8142504a7fe0cd93a5476c142927499b0509412075899a050866650441d70509412075834a8a481d5475c23a6fc82f9075d42e3a194764db93f24de814250491da4758ede51b81d651194aa98593a550bc1fe050941250ba7aa4e9542f07f82f63a19476050941205b8cdd183c60e0d2a3454dbc1429a394113a1ce869084ec723e8ab53a1c1423b4941139cced2397854e9a24e5b16e93f1337c35251b4ca719e8ec5266c61a0d286f11c0c2f6a0685c308e9bf107cc07ea844143170936e050947a4fc865207c414347691d605094763a9a4c29804143050899a51c85c24fca4de4db946e2828ab243890e640990868c5877ea9393a635d86a63a88cba51681d693688e25118e664de87f630a87028ac414317093f2937936e51b89ce37594762828ab24399086a938d761df93a61a98ca63a181d6399a1b2328814230481a22044ca717093f23759476175899a51c936e51ba4de2828ab24399086a938d7636fa33250b89e227091da47586a63a6a39a32e8ca639a8cde253aa99266c5c24fca4de4db946e47691d63aaa2ce375a4a651d8a0a2ac90e64218e5aa9345c31709472266a5ca51e499ba808999170c5c239c9479170dd525c6864a3e78c5a5b8947617090ea452936e51b8cba51688e29225d535b8a4ea51d571b75485c15b8ce726f5947939cc99a937936e39c946d266d36e26645c3937936e51b8ab62ac8a0a2838a0651d937a50b8dde18582725c694725b888fa1709445937d36e51b8a7e937624324ca5313aecdd63aea2414dbd36e51da4e73b3a42113bc5ea13b536f4dba4df07594454dbe4de4db93a56f6d14a6f664df0cea4dd858e3563ab89b627089c6858831d937c68e075a78d918ca323b3a40b0cea2658b0c0e68a4522b1a9a4d946eca362b2515309a914f08b86228b04e7319593a6932a8aa05a945a5b88c6e2388b6f61d90dd266e43207c458f40a91ba453a2aa097c99a95d41f351b81d65118a7e4fc8dce07c9472097937a283825617482e62ac93a6437a39e870858d097d3f2075944629fa2920cc825e4e9a97e23b877e8d3942e51d89f23b28be2398a71a654810e88b41f34fc946e075944623e8a7e07c8a0e4dea292097c332) (ReplayFast.packedGroup 6 0xd9910a3f490d21438b6a79b848a7a040074ad8c2a7778d8a1dd947a78c800678a918a361855276b400730a92b67778d8a1dd947a78c8b2a53d9e42462808aa6f838678e8aee3818d8676b85467898d6236091564598f123f490560e69e0a3c68722001805a1449b8a15da9513c6cc2a4ad9dde362877651e9e322ca94f6790918aa6f9e3a381808a3619dae1519e263588d823c691162058c322f283fa0599b8a08b9dd5361e9be78e806e36154f72d783860229189457c06e457547b4ada21a7774d8b4ad9dde30a8d8a78ea9be4624d8b51e9b8a4ad9dde8869e3253d8c2a1e68d8a1579e421549e2a0fe8e065a38e6a6c28eca1404d8b51e9b8a4ad9dde8869e321e6805a30a9dae4628d878869e322ca98aa790897245790523c68d8a3618e063589e2a14e9e2553dde221119e2d51ed2b6777807e30aa9a22d78b627909e32462a33e04781660a2822e2059dae51dc72a01b89723be42b302e82b204453fb121a3394f3c3ba2dc80aea34533b2dc80ae51e420b07ba9b5003c00e08253274168f3a041518b4629c9e724842e72853237779dfe10b9de93c8ca962a78ef11d0c08e1d0a21e3c852eb8ec92b7114a1ed0e0cd2a0e052b3681910d484d21248a52ab013881e5b8522b48a9dde1139e2d48ac42a1089de9484d18a2d59ad246ec0920e151ab3c490f1462d18a78f842a79f518b116a3ad45ec81e509513744d917a46284421059e2d462dc9e1049c9145ed1367889c9610a9e4944dd13645e947610497b93becefa085517b44d9e22777843678b513744d808a0599962659a15144dc08a0599136104996e65aa15144dd97a65fa1513e6cf9a44d9e3e1049e7d44dc4461069e2d3e6de22793842e7924ef713a8ef5074c1d258494563e6985245e984e4629136553824e41d97ea46a9032421a3163da8fba07f80de46e82fe92098722e78d763978e668878ac2a7b51ab51581d258484de53b91a946ecdc646ae4325cb50770938a1a17b8baa24380ee41da235462d17a61394560749612462817660da77e5fa8f9a61484de9e3864a1eaa292553518b45e984e2a582fa0bd8086059a56e04c991145ecf9a51584de074961237e86aa2a9816e3bc85027944f9b07496123e6984e05b94560be82f6021816604c813a45e918a95b89ca6449e6a05d9835462ca9aa57983545ed9a6668a56d3e6d45607496123b5a41e87497ea55380ee0938fba3de8e62397a212909918a60d89322b189be60d8b4e07496124c99322366917a90c8f99454cdc6a95513705b834e61347ab03b85ee2438baa1b0903241ca3160a5c7aa88d41d385d954e5158a1a1aa82960ce984e0748aba85692ea23998525faa1a660d42971a3a78d074d0e68c581d207f8295074d1525cb81d244d5153439a31642197962a98a1a37eaa4e8cd8f0e8aca80635d8b9e03781fe5fa82fe3978e663bc929aa7c51372a9828aa4d41d3439a3160a581fe5e590f63d882821a6832e05a96aa13a80ea99a81d10a5d79617b829603a96a93e8c6564864f9b60d972e22e816a6af4e8b7a79e9a3319ea1376c34e46e49a73e891aa3e690a605d8c6e2694dd3091a44d33ae51627b4b6f2dba6ad30fe1aa1b04bdb9a0a815276e57a6d0425302882520a649ab0d1a35d25fca4218882dd223ced28ab475b135a45d0a1dc7a2ad41df975a605066c19a0778dd65d8828638697561d695c691199925d2475b077922a0a1c1de06689c21d695c60a1833a8d5428706681de37597620a196f25d5875a57194f64fe85ee2868de237a8dbe27a89c24ac92b68ef974a85a90e64218e1235d8e5e3998e8a85f832e5c984de05a9ccd1d6c19a0778dd65d8875a63697551d6c19a0778dea27689ce4ac92b63ab8e5e1cc85f73578e61077d7660668dbe27382865bc92b24ad81de571865617d875a5d88dda374898e5d28a7a85a90de8aaa99e53d93fa4aa973a44d8da608b86222c4933a399475b0a196f217d99924709bf25d245f75d5828606689da27385f60d394f61d6972604897623b3a5851d6c19a30f875a5d845f75d5819a27689ce270a26a2b29762004972695f82f9077c19a27a92b24ad81de5d5833a0c782f608e822298341df06681de5d88c3e06685f627a81a21a3832d17dc19a27689ce27a8a761a3832e18e818a41941df2a9828637e8ef20778a0a0a196f20668dbe62290e64218e5e35d8e1217a9651077c1de25f93f9077c19a077972623f93f9077c9ce2e8419b0a196f24fe84de0a196f2454976275494f617b979a5d58a0a33a95c685590de43890e643da4262f390868c5903e3d886c219292125d28a7a17d970e4f38ea23168bda05a819a07681de05280de0bf81fe657a72a25e89aa2e7871222387e22289739066ccea571979a5d592b24ad88c223f81992f6d74a0a196f2454976275494f617b979a5d58cea5718aa20cba182271824a27489e609fa7f292f81fe03782fe2f6a152058a2ed4f3c2865bc91525d89d5253d979a3bca63242ae3ea61c4bdb))) (q (q (ReplayFast.packedGroup 6 0x76a42e347482e247a833e23287062898eca3a1802600f8e5e3988d769d3864690542e30cf91d22328aa61c18a263a18a4647e92ea0b88ed247342e3232a6ae31b932d092c60e0cf8706092988e46d8a263a18a7a27da6a6473a3fe4cd91ea2ab90de4188a4647e424b183925e09280e685d824a674833e498a3fe4968c6e0d2833e2398aa649688821c1870e49084f66778cf233b92522e78c2a9ab886621c90f6254814a3d89a46685424b85d833e009804200f8036092817689d923626c92460b889da6799259276ca0646f90de909a2aa27699d249849db37389d926cc33e092817685d8042009803600f88e689d92362c28b0248b925a48c83aa13c99d24988cbe31b88827878cf20f38e4e799862649042e32a9a3fe254424b00d803e85d81a60cf9916665824a67482e24b2991666588e64a59d7e224865631b92863b981990b8c24a00d803e85d81a664599960cf88e62c083aa7579296196864e16093021899d61092c03600fa17606999161c19d6a29080260929b0ea4392be48b82e24919d721e6811a6db424b00d803e85d81a66459996010802648d824a674803600f81a6643833e2a2926237392be48b92461d48a0626c90ca42990dea2b8a4a44752bf498833e2c28b024968cbe5d0525f497833e1c3896200f80366c499ce06991fe039a95d497c60e623803600f81a60cf88e62a980262c28b0267492be04592f64d08cbe2549d6e4975343239927a49180ee6e59b9e3b98d4649084de6e352f7009803604599d20cf88e62a980e60d6924603b92f63b9a6b94bdd2620cf8b0a2c08cbe254925a31b9c654afd9d20cf8aa62c28b0248b8cbe4af80e60d692624968c6e6739b561b984e66a752bf2c299d22c0922e32f803600f81a60cf927a497d2624968c6e66799cd48bc93a66c49db31b89d947cd5d6673460f198860e623925d183c60e0cf803e00d830606991f24d3830648b835a49ee95e673522f47c889247c901a4d6817631b935613f922e47c802600d927a04480ea1359b71183d1f20cf8706623925e05d8c6a4d388e667793429ab90de88496ea539860e4af865a6af935a98992f5183cc5a1a7935a31b86564d5860e4bd576323991b54cce0027f784367b94ca70cd8ca541cceee5d8a40920ac8e228287060098962010870a00f803667792529ab90e643a908641c914a89c923646d882a9048c6e4919332498591313d86c14cdc8e623891e94ccca3e504532f6f690e91e8c8e29ab90e641c90e24098a7a28187521fd87161e89d494bec2564be532b0908141264e012815841a848424309089914c8c9f694852eb0cf8b0a2c08cc231b8cbe253a1490dfc37e72b42e3290802600d8e1e2f8811a0b852db1c18a26494529f3b8a1d1219c7061c38865493c0ee488c716716433f0cf92da1dec77a6734c7b05ba2910cfc33e4cb86632a599cd0cfc66235d84664ca833e488a68e4a7a6a69af9331198c33e488a68e4a7a6a64cc85e23978ede4cb99ce14f8c7a65d433f40693369a993320cf8356493932e9ff929e186c6621864c7f4ba932131ec0aa0cd924d2b8cc7a2b88c7d51ec24e51e58db2c7879a45758531fc8c5aa76583709585e29fca31aa0557bb8bca8155eadcda73d83b272c579b90ba3f95d9dbb20f09ebd2dbc8e231b8b6d5d8c9c619e97a90a8c2560a85757194825688da6e63de51533aba1a1184d15240c42a303b8a1617486120a84e4f13d8652393a40145fc5e20958dc6194aa812fec7522368c6e9fba55d0a5c0ee2ea890e8d4917e4608bfa3e282955d2c3b280a573b632a2795cbca76211a56d5c9c256371a3369388f0d183c4fe1834a2b08ca37e28a83328e49b155c3cfa28a556f3661832d5b8c2629a68595594c6528e085d290054ab23a94a9393e2aa9098c6e23a8e4d52ac6560c449a709a94a90c4cc6e26981760c456136c98ea1571c6028f148871d4888553dc1762378752093a55688d547b28580ee9684a573719abe0988a554fec03200e81a64fc52b778583e677651ab46aa0267eb83ae7c951ab46a9f020ef9ec946ac3b20f59f99462dbfa6f383ae6eb5167369a6cd455c05a5b8514f7ec83de7e451473379bd1434c0f691e50531c591450c2ca0e09583093dcc4fe9e24f1f24ba6393c6cc0ea1f47bf21687bd084cb4696f4007084800610b92b630a93228869e71362c9ee16aa551361cb6a2f091aa4424d8302398ce95b450f2ca8f710e6c07604ca85e12393fa90e8165084cc2a4ad9322462808a001842e1069e4aa6f98aa79e9e860e69db21439e5a14e9e5607b9e5a01b89722ca9e8a1b78d8245782124144d831e39e762eecd46140450f7a1897238185121dd879a1439b91144c06e3c7450f7a18e06046811e02e80be453a37e78483ce5b0439b10b98aa7a1a9be79e85521519e5a795839a1dd879a6e4822e047439b3588e0610b841a7928b2a0e6851233085023609e8a1b4915679b8fd214345132f28bba0f38b6a78484827a0439b3588b2a1bf8c06) (ReplayFast.packedGroup 6 0x4038fc52c7c95e27289b688b906e02087e921ccb6a2c783f2381901121acb76892473f01f9a650b5e58e2f0409768a82d6686886a1cf8096a6599ad21ac446690473f0b59a1a68a844263d42d702599ae0b5855e143d8aa0bf42d73099a520b5809666b809269498ae27289ce26da21a154838668c9a262d29a3e39087e638183fa1cf42d702599ae0b5a23a68f42d7652809666b8bbe689a21a68c897230998ae01489ca27489b62e7879a1f98cda0a282d61b6886a63da996690853a1439a2121ac95e29c814a3e097da21a98c621c4f830558141336c9ca26d8c262e787e662b895e4264bbf309994a27489b617282de30998ae0a4809666b836e29c895e27289ce8869a3225c94ca0f283fa67e9a3e2d2847e2e28482a318bbe69288be55b956631b9551309c09666b836e29c895e27389b63099a26336923a63d8f82652a9a2a6aa21a2d58b5e68f8e4268c88726909a52381897220998413e0ccda02da4ce6584cdb02599ae336855e344dac2a684cdb652991e3099a2602599ae29c895e27289ce27489b6a68a9aa8868b5e68f9a326948e4225c8e065b083ce67e848222f847a617832e05081765884c2702599ae1559a52154994a886853a68c8ebe6884bef020a22d2f1cb260ee8b722f04bbf34a8d1230947bf2cf8d262fb409769580961ef8d762ef8e6634c85012cdc79a3e040972ef80962cd9a251efda521ef8e566954b371b699611efd23668a409768a87be02599fa11e86391e8c0a206d81011cfc79a5a3409718e83b225792463ec8f361cf8b3a2cb8b362c99a326909a5268f874aa2698f662b806202987a204080fa1dd829202599491cfc63a1cf84862efc7be68a473f68a873e1efc436686473f0ec92461cf9a3201c991e8db9a4a12286391cfc73e49247a306a81c26478486686473f3ed90da3ec8f360ec895e023873e68d8bbe68fa89a8f498ae1dd805602987a2490473f023895e1ef885a68fa80e1cf8b7269487763818bc52efc95e1d29a420238b723368bc22ef8776381a61a69452434909949491d2462578b3a2cb9a32690874a492d8f61139a29491e30a01a806265298f6490c2f2658523b01d896225a81324b15237114841e690523326da6c542bc3b647f49171c890ae245522f3d0815947fcb76a4091fb7718c753d4c0ae21fa9023f28f5205f51f320793c547ad1ea47c91fa111841a73a51fb73b841274d51f347a844a105844280251eb47a91f2738842e73e51f311684327f651eb7439fe610aa049478c1d25e551d317a85d656251cf24289125f851b72578a75467c9fa8e9518b5de978205b95d1457d15e24088fa50c515f50989125f748a72a689ca2298a75074c1d26154e7b1b09c5e39e514f87d81d1447cac225550cb01381c604050a73bc8e2239950a371f9d01163c65616340d327a80d13e8c6966614f830169b393c8cb3a7cc429f286829d3afcb328884e8705d96e537cca7e4c84cf30cc946d2fecb32457414705190650e9d3f20e94b0b09599411c7d9ea1c7417b13981792c0c9029414aaf098a19d281ca0685949db37ca25926cc8fe72e473713d923a1b08a5240ea2f21cd47a30a481051dec08e1d288629f5a659198c3c20ef9189183e266254433f183833e5f383be0f39f05183c60e45383d60f99f9d183deba7ad83f27b3433f0eb83ba5d2424b232946102ae81e4df95722409545010e35a27aa30100fccba8c040371a98cba0688ca1009c6621de860e0108306092833e00f803606987a200992e2473816e49e4027009803e9ed81664c780aa0be47a3009803e20581661e88eda009803e205816667382fa0bf8f8239880aa15791e263c81762348d3664d47a34b8816e0be460f67487a218380420c1833e00f8036069927a47a47a32c28b0232f860e01083060cf803e00d99ce6678c6e069a95e47e460f67489b218386624d2460f2c28b0232f89b2183824a0cf87a231b86624d447a31e88dfa3c899cd26cc04205b8249183c04209280aa26c8b0a2c0901a32f89da18383524d449db0d49349183c60e0cf49b32c28b024068cbe0108306092833e00f80363b799ce02a93524d281a66c791e1220ca2e5ec40436238041219d0a24678bf920acdc609590c9010c6620cf824a01092565d8882a3b691f120ad25628299ce398a2a66c09b3e30a8d364929aae1fd8a7e7fb84429fd4043010833e4968b0a2c099d24988cbe183cc6e1e840430cf86620928042496925620a9231010c33e198925a0928dfa18399d24988ef231ba68e67391fe009804200f803648d85e214f9ac5183cb0a2c099d232f431323a8311092c662092877a4b8a6a618347a36d599cd191c3f20f99ba90b8e8963e890dd092c24a183988e92d833e0b888e62a987061c2894e191886605d924a49692424b68a4613d87a29ab926249190ea31b8a3a1f6914a9a848672a9894e00d803e069833e0b888e664d99cd191ced22a9894e00d803e069833e0b888e63af864605d925a4ba9261191c8e6)) (q (ReplayFast.packedGroup 6 0x1c2e516453467f1c2870e19f531732e95594c0c5d21cdc64e1cd529f3a1926545ac11e712514f1a3951e9844ab72328ab69e5413b04ea9d9390cdde1828e412ade5f62ad51431948656572512b127a0dd41fc65219595c141cc456727480b20289493fdc92293e4fc311ca0113e8e86e3988e5e310aa4a91b4eeb83886b682e432b1a9832a9e980264c0432b1a9803e06889ea0ca4ebb4c8a0553adc6a61304e8732e80268b44e4f0f89ef5352e02280e85827e54c9726d8ba1312cd4e2b08d49306cf363fd49db3f0907d26ac16a61448bf4508ced223c8f6162452309c8521220e0b610f9f191bdc6d61bd435728283551bdc6e680e428713982851a2cb4a2d78e41148c68214689da18c840a148467f22f8025187c7fe32ea5ce499461b238987516de0561b89e490d1c9d20cb42a370989d50a5c67e16d931a4c5829697096090a5c61e6108346611829660e82a29ff861a5c742a30d1829660e85b661195420b982a1187c61e19fd78a16d8c96582931a4c58c1919de18e1eb461f187888e16dc29660e931a4c5867619f978a0cd960a05b85b519fcc96582a2be19dc346611971e37386765e28c96194960a1a3a4da18d814255085061378256174a41919dd71e19d8346611829660e82e60d2954119dc33658243470d1960a1a2901a5e2435746fa2b664443471a5834693695410d1c6960d1867e0cd89ea3e883250d1c34644a971d0d1c34690f983d0d1d78a944984217b829660e8dc68cc97da3308a9e0d1814285690e6421a31600da3363c3894e4108b9e03789b61fa43471a589e627889ca584832d0d0c33a2b442a3571971d0a5c29658286f65e283425508e8661182a25f683463ba98410d1c24e370a4865a642a30a5960a1bd978a3b788810a5d16a0d095423a198462868dc20d1829660f8ed690781425f680ee0d5978a312971e6ee86525d58b9e0a88752133a6ea60a43570d1829641c983d0d1c34255085ee178978a5c78ede0d186750a5c1423a19846370834255082965f68a2e26a978a31284f645f971d0d0ce8661183565e28c96312960a5c78ace0d086523b38ed6610983e175814213d8e4e9df97da2848baa4534e4f60f81421758e4e60a4e87406978a32581d65824e3f09c8616a2f4c97325a4325c74c971bd983a1a298469ff984292d868a611a38240a865660fa44a5a6468b1bd983a0508c965c7868a05b9bd6610468b0508c965c7868a9e346f73a1983e38f984228c8ee23ae929e6118dd661881421bda2d63ad529f3ae95423a1983e38f9842312a52e907971e24c97da174814253d98293aece8660f8e3e4a7984138fce8660f96226118e3e3b0a6ca5c74e873a198423ae950e5504ebb3a19842588984638fa3ba5c74e873a198460508c96959971d3a1cc4a5c786568e0902a88a954205085d26444e3f0508c9738f954232598425ae950e60f4c9738f9542174864e3a1983e3ad8c9660e4eb73ad9542634982a53d97da24f98613a1ce3e55085d219387363ae983938fce1a60e96e638f9841325e6063258c5a3a198295b9c64e4c6931617587364bb983d588d62255081428ee971e13791df17591dd5aed6ba60e883e5889845543c14213d995a611aa8654356bb470816e61186929e34c4b3128141588cf925a64c4b8d2960a1378c4945ae4626104c4b45a9842656a3ba55045b76108682182a4fe16da3e2312a2c935ecd7a530556f0518a75558c3ba7ea55537129f520faa115551c43280454cb1a38c9e9f8545b283945951bd46e532843610e9d39532e876814546f7d39f121109cd14ccd332532841e51b54cb5329f3d53ec0a62dca7a1539dbfe1079be54c8d322804844273c54cb4cc84127c0546f800840e81053f34fc946e1078436788546f778841277753f377a9e2e1039e49448d1224fc9c6a81553f39d484127c5535b1c2870e22b8025476d1da4d693f210484467ba53f37c2842e7b6535b476a782114a91d4d5c52618d4d7314a8d9a3598d714d4dd2673f843672f519f2a0919d4d3c0722cea36d4d2cd96397534332088694cdcc82892532f1c6a691322cc9e0098c894c8c4161049d3d4c7d31e69b990210a9a1d4c7d31e68b844263e531f1058412642466f05a866d4c0e60e0c952f70f89ef94bac4ce07381b640152e332c8dea49952b74b892b678352e34b89e5e0ec9df94b8c3ba0f39de54b6c0ee56452cb44f8ced4b1d2c64f588fa4f152c724488fe5a84de7a7394d135ecd7a531426f09b8de516dc51a0e885b54afc52a35c52974a583e20fb9f054a5e02a0f69f292c2e3162c281fe0a7528713784d24f6527b495a20e17985ce53e499f273899d498c69a984525f1cc8e5d496c69618d525749594be88394d5495d25658e85e259c5257174a20e595522f48b8f2d2bfcaee2bf5253013aa592facb4a2fa524b28e87dd491c0268e68cbd490d87e55889f62809575007c01e04652376938025404c2c20474f8359196ba1969599336c57618a4c270f1a8ed2efc5fa) (ReplayFast.packedGroup 6 0x2089d1674f8b521dd9f5271284223c6a0128498c1611ca2320e09da6330a1165548b262da9bca9e78bc1147e1220d0a0f674fa21a147434374f87123ae807e0d0a056112a85284843433ae87120d0957a84843433ae87122089d3e0d0898a84287d21f3a11610ca9a28048b5ea94846a84a82967f28972774855282e8e3a0f38d0e5a9498b10ca9aa804a11611c9da604989893aeceba745517b340a7993aedd3e147a1227d49afa6c0812a108a01230584720e09da6845898a8428d36961498b06c89891c4c7122089d3e712917a8159d16112a1223aea88e33092aa305836e1f88bd233e935a497517b74f88226be9b025708e622d5917a34d975545ec12a71287121dda10a1f8917a34a8b32a358da684a55c37129d3e20887767d48b3a147a12204a917a8428d36108a01211ca23211a9da62cf9fca06aa116554925145ec1c62079c1d449c47e769482345e9126208957b01fa851548c54a82955131e38721208c82274552ab3498d0284594f2849517b208a05674f9c4a07c8aa6449917a84289563498d02330a11684992aa53cc3f60708416804804e1e68b22a4294fa4469fca3cd9bca1259da545ee05674f81c245e92ab83d87967454fd73f588faa69517b1e49179449dd3e208a056112a121208c82204782fa0ad82fd262c78e44948271239da5208dd3e2628822209a121449c81e2c89c1d209dc4a34da10a0718d2a845879e509881e83d879655493c1208ccc271288228428d42347a1268459c4a5448c022c688265e990564498c35208c1c62089522509498b07c8aa62628956842498b74f94f204a957a8459c4a07c81c61e7898a23e9435262c79e071804e5f8815a3338f46849904e4aaa0f62d4a5d104ac12a049898955ecb3e88ca0121088afe8c89f5153cdc4a74f81f253ca121548c792544e0f611587967d454f32a9895684281c62088fd751389065094fc32d4a5bd3bac79e1e4a116084a0f538fcc563059121262cfc2769451f1159f510d0c822209a10a1f0a0f507cc1f2544a37a0d0a05638f851e3baa99626291213bae0560bf9d163f585523ba498b874811e71294f29c2808602382f6262a0f60d4909a35e974a137952153cc3da0fb83f67d4a0ba845a9bea394e3f848a05638f89910d0c83e874a37a0479c4a13384fe3988d3634aa56284298620d0a11641b879e83d957a55494f2397557b35e968e5649692656965d3f5e1d23f555234f187164f055136108502483a05553ce996a384fd774f82fa0d4985138fc43e1129f524b99d3d147dafa6c08e3e448851e3974e3f12784a255b89329c54ca710fa0552dec47693d4b472d1821287e82fd1a1d52252741f307c8b7a86f8686932a27e659990e11ca2c92ded8fa07c8ca61a3a4da908991618a96ee544966a176a0b916ecb7a02c839507cd8fa38fa05607c8fd6908990213798ad07cc75638fa0561998f728388fd616e81f143ec0760bf41f30d290fa63d8be284581f24fd865a52141f35709da655e865a53c81f2593557b55e96ce07cc0ea0f79c4a07c9f51570c17606fa10a24b986e196973543ed722196984d3f5d3aa38fa05613595a138fc75613f983a5708fd6838994238f9902195984d3f5ccc2121848a11b847a769a1268049fca04b8c0a2dd84023f590fa31d887ea8da109570c4fe60e8756577962e56895c21a0996e58a8e3f38f863965bc5ea181a0b9570d5c241f85ce838a0ba11b8e5e150863d650ea5e5f1865a5bb58fb6be9b0296158f7650811e71298fa03a98f5659d78e505966a54480ea0559c4a74f9963775a3a1652c076a84594304794ce6319c4964de13a84548f393597f223c982d647c8f25125523548953552fd36a54080f252f52db4b6949e03c9495528d4a223d949d4b6c0ea4b6591749e862a82e590f815990b13484de4f4589b74796c9613d84e00498995c8d7220049759640d78e00497c163ed43203d93d163dc0ee5a158c74df80f254b58af520988f004944961fd506004951961dd3860049371617c42274f58571209fc9614c11e71281c25d29369611d4521c59439610c3527a2583f1208e5960ec35a7a2582b56385de56c57972d497955f6c43a77a57cf7469f1a1089ff141cde7e41c9de95e5cfea5d5578b7469f1a115a0b55d8c3c27b557573578c5514bc65a14b574b5d293be03d94055d2c0ee03a965d5d0c6de1b69e895c9e02210e9f195bcc9d227396f15c7cdc61758e15147c54a18f421f087851e93b56eb6ff81aa7634c732dd83967718c715b9ce06811461b31b86195b8c5d60d556bb37185d642e569b2b087dd588cb3a0d746130958611536c0ee03c94d9584c65a5b846f71bd9e6d582cb7631d55c74d69b4d38fcdde38f54cb06894c949ec6aa49e5543333a185034c9d2034550f0f49b4951eca1a5c951d754791d50c6ca8e0c652b301a92b1361c3d236141230a2812120aca1a20a53cf2c993cd459ceca45947ab13d87a94c6c8de51e51ff28787e9453c87e47f470f1a9a399)))) (q (q (q (ReplayFast.packedGroup 6 0x39683b621e887e712a10a1f4a98a38d86da18342ab34a9afa6c081aa06c9c4a8429e8a1f487bea62811e99082c60aa8b821b68e451e8c06e0d89afa6c098d51b1cb3e34aa1262059afa6c0847e2e2a342769877611aa012108812e74f885e218a10a83d887e01c8b3a1c890463d286c671287baa55a6d209c936d1b1c0a206e817d189d6b2147d6ae24493c910cc5020e686c6132436384981f201ba122147836280484321099d3e3479f510d8e1223008816189a9aaa68846a886a1162c58b5e7f2a0f62da847284a83621bf9da602b87a2206c3ce82e855214e899277447a33318c02206a8f5189e1223009f522cb845674f847211a9da67f286268458cc60ee898a350a0f5189df521159d3e11a9fca2dd84727698b2e30088163588e5a189a10a332887e31d87a244b4d632cb8c02350a0f6262885a332a109350c0728db451f849a122300806e2059c4a3c6851e804836610c9d3ea6fa1162c68b6a886a0f684e8d42016a3da0fe98aa82ea12a14e8d62829451f712a12230081f201b881611a9fca3c1a1162c68cc60f48d422629d3e0138fd676981aa049851d3c1c1f211a9fca029836201b8816a6f8b4a74f8386886804e024a0f677486fe11c9da606a81260568f463c0904e3c1a9021ca81ee0f2a12a829854282e4f1b7129f523c690ca7f2498b2168472262a109432e1260eda122109a0120158b2e3f5a36e7694fd711c81f13c6e1227d4842616ea011350dc4a3c6a0f5264e0a6235c72a358a6f1189cd421f4a642a62862604745bb11a81f1000cb722f0910a4438f124128396000872107cce6207c806e55e9afa6c098d6745451fa40a0c6056438f02d811907ce05601b8816712851e26481f284281cea659d3e4c8838e84583f61e784ae76984964949fc912bc04e049922e6f2438f712806e815851e26481f2842a99674f804e4c881ce2059af66bf8b9e12b9fca02983c23f5a12633e84a676981260568f463cf8f023cc8f4a16e838e43280fa05f92fa23688d6522a52e51f4fd70f080a6a659d3e6208fca3cd90ca1e48b2b886a0f512bcc162d5836e2e284ae4d684922c4852a18d41f32d5836e01b8816215885e83d9d3e4c8805a0708c1607ca12634084a676980a2049815a3d18f3e4138f4a455a1162df817e21e84a249141f301b885e74f81c2215a0f601681f28458d262ca9fca02983c26208fca3cd810203e8776397855e774829282e8e2e2fd4b2b2e2a4226e044af33e8b7e3038b560db84b2392a1ae12b9245264e05684889921129d3d264e1221479c4a81589923f5a10a2ca849a7f2a9be84590f2a33950d2cae1268868b293f5dc4a01b8816216a0f62caa1261269fca2cda9be8454b2b83d8b2a712806e205a9be84583f63c6e13a455a58e1c4481b3ef87a343f8c35147dc4a01b8f1a745a0567d483da01588162178862842a0f60738b3a1e48722448905a3ce87a20409da60298819144d54244943438c88bea0e1a21a1dd8dfa369809283da12a1449dd107cccd253c406f07c8342147806d3bec07695b451f14780766be9b0295b4e3f9c29121147e996147498b4539da5147df52262a1162c9955238fa10a712851e6be9b023be87e2023a56d3bec79e2a98eba3f0915e341a0f68498b6a2f0910e41291563bac8fe4f0498b262851d03fcf3203f4e3f1478d3638f8b4e3974caf8c78cae6364e3f6be9b025d5498b6be9b023578381147e99614747070168b221e8a79ea42451f712a0567d483da0159afa6c0851e84281ce262a116339879e2c994fa7f2837238f87e21c1874a2d4877a1d88d5e4d28b1138fe1168159c4a84281ce1e78eba5098d562328c9e50a498b2cf898a448a0c284c8c163158e5e2f48731262e05684281ce7d483da3ba93c1147dc4a8159f520f680562a9851e8458b2626287760d78b260f680563ec8fb63cd90da1e8a90a769917a849498b7d48b26712a0560f680562558d028498fc284ea90a442911a3c48f361e891222629da5147cb3e3498e3d01bc34214780763f598aa059a21a84aa33e775a0f61dd828a08b9dd225c8bfa01b8ef93f5cfd67d450af16a89ed3f5e12201da70a93d4d8b0ac811a1ed87ce3624f2301da96d3c6e122815843e7d44ebb3f58e3b23f91cd147c3421478d1f62a8e69092c24a5134d0f93f8045329d8827719609147e1220d081f27d4851e329498b620881b1259fc9147df52712a122109a01214783b6206451f8489f52109a01211da1262cb9c4a2a9851e1dd898a842a70a021808e774a0f6343a1164ac8711343e70a023a0f61dd84768498d42253887a300847211a9da67f290aea408f223ef498b1dd84268048476849805611c9da602881ba0408f2a3c4a902206c46a7f2451f8488b2e2a9881a842a70a25580860239dd283d92b2147481b206a0f6208c08e9c2481b3baa12220696791c4ccc6a41451f3308d42347a116849879aa414343208834283d851e1c4a53e2fb47130d0a0f6208871294f80991c4c34283d851e) (ReplayFast.packedGroup 6 0xb74d5b866906e35647a717980f61e9504727e904520bc17620b8f560559215276c4ea91647a728589da1e94a572848176295512f53da2da4c65127059a56e04c89d20c7511b240890e5db510f52d801255351030a2910217696f5432d44650750af12983252a2ca8a468461f05a861d416cdc692b504f413957d414c8ea20b46431a48641413d4ae0049549411ca824144fd70719c013ddc1be0729b593d9c1c671c4f4744092553cfd87e5264f3b0cea50a2b24f1b3c680ea03c95353c6d43a03d93853c1d8764d74eff3dd94d5396d4da5a44e4b25c9775362c8fa50247d71f58d89169c5a642b4e47092947d302c85e25548cb5e38c0a23b88ca5dc4e3793c981261288c66194d8b83e9c3a1e6a0e523ce8a223c4d1f3628d1e38d4d8b3629c7538ddd8e06ca041362dcfa06f9d2d358c89e0514d1f07281ae7664d0f6709a6a10e990533ac1329604be32f88119337dc8274a897274e4ccf0ef83c682c405f0179bfe320dcfa071a041302d77a231979d301c9d20b74bff9298e912f1e43a0694b7b4f5a8ea2428e0a5a24b2b48a9c9d1bfc15e89b82f5084c6fe0849f952b5d66a4ef88fe5984aab0b0a6d10b5c2d67bd9bfe0faa045183c0fe1839bfd1b1c7d201fa9e5108c4221b14993768841a762498b3209881183c60e81043a30e89e49030c0ba03046ff08486fe7bd48d72548aaa25548b30ec9e1121dcbfe82b44277fca0b61099f19215c90e457482720991467ea482720983b63379f19209dbb20ec9c21206d3c659e80ee53147d71f5a0ea1e79c351f5c78e1e49c3d1efc8f623f96851b6c5521b683011eec9c259b47076b68a751bfc3b66ff46c75ba9cf9183c1ba763405f144805d182caa233a45bb945831d161e5160cb453b4828a75144c1ce0709d2d03fc0fe70e81be6dd43a30e89d6512bc07e6b5448f3fd89bea11448306980c63d944332738e91017db62072805d108c4226d881ae6dd442306d81c271d40c703181a5100c1ce79d43a306d9b910d9c3a2343436310fa10d0d0c0be01d8d890b5c2d66ec83f67d042d70f783da70f42135d983da0eb9bd107cddea10f9e7d07bc2c279f412f1e6870504ac7761e4821283b40ff07381b6766406f2dd91fa15e404f07c80fe04b8d0607b957a2d59c4a0b5a11601383d2615404f07c80fe04b8d0607b8b560b5a11655e9c4a01b8816a659d3e04a804e1209fca0298342215a10a071879e056aa8a040434301b881607c80fe04b81ee55e9c4a3418b560b5a11612084227f242d72df834107bc0fe07c812e3419afa6c09f5207b983e0d89c4a1209fca0eea1162cf87ba392a32a1f58e1e27b82d6804985e01d82b10d8df520ed985507bdf5204b80fe07c806e07b9c4a0d882d6804985e1209fca7d488521239da60d9a1162dc85ba6aca2150d9cc0e3418b3e2dfa9861ee901a22c8cbd07bdf5203f81f204b806e07b9fca0d9a10a0b5a01261780a60158816218a0f62ce87921c8905a3ce810206e88250d9df520d8c12e01b885e74f82d6a0f42ab886887504bc06e07c80fe84882aa845812e0d89d3d04bcb1a205847680483663018b7a7d4812e62aa21a84aa0f61bf84827f28b72206412f11da012301843271284827f28b721209fca11da0120e69da604ba2163ef858610044332de9f5220584827f28432842950e443904a4558b2910cc81621684232cda0f50aae12203f81f20aa9d3e07c80fe0d8c47655142d707c847603f42ab848a9be2de9f5107bc0fe12081f103fc1f201b88168498362108957a71280fe84581ee7f283d20aa9d3e04a804e2cd857a83d8fbe2158f4284281c605642ab2da9c4a205885e218a10a83da13a3338b220b5915507bc0fe84581f20d8842255e9c4a01b8816a65a21a74fa0f684e812a2c89c1e06a912503fc1f20d8842255e9c4a2d5a12601b8816a6f9d3e0e1a21a04a804e024a0f677486fe10ca0120d98c0a03f9fca2dd80a607b8fbe15e83ca82e855614ea12a8298b3223541ef0d986fe4128efe1ca81ee548a12903fc4220d881f22d583860249dd2005957a712a9be74f804e04a8d2a01b881611f8ad68d0a966769860a1dd80a20aaa0ba056829203f8f4510cc4220d881f2a6f9d3e55e9c4a01b881611c846a7699fca90882aa397a196155877682e83ca12b44230d8a12607c806e7d4843284585127f2860e7698472804842274f885e21885ba842a0f64158cce1e3911a2f1460f7d4843284585127f283ba2c98362849806ea408fbe41285ba74f80628db45bb2c988162178862842a0f601c9511144e12610ca1167d48b260d881f201b881616ea0121089d3e2178862842a0f601c878e1c89046435851110cdf520d8a12607c806e2058d2a2cf86c67f2860e804842274f885e218a10a83d87a271287ba93e8432a618e5a0e684ca76986ce21f8ad218947a32ce80720ed80a61e49b1aa3d460f01b81f20d89f521b19fca34aa126205847276980ae1e89d3e04a80620aa815a3d18f3e3c08f4aa40817e)) (q (ReplayFast.packedGroup 4 0x23f890a57b531b23996194becd762f64b0b1968b094ace43a9644b0b2c29eed4aac57207d8565498c4a687645f317c85da4ff525329f8a7a0a5524762393a948bca0e03aa4ba85652172828bae91c91bd482cdc24e951fb48291fa8519761443d10e561520b47e9bc60eb9be147edc1a8519f1547cd89a56851d356b816e5b651cf4b6938d468c7fa5a8518f1fe95490a1ca7aa09426b8c996a5007c02e007421f2448285043c10e087826a4985003400918d362c912362517b23997a1142ce32142510324b87e142bc9062ea9d79416c6965bc48cf499847627545b75d085b5010c04242b89d505ec8ce05e4fc3234882d38dd1d260a4bff3aa8bfd277c5e24164963179910123cc8f238d412f0fd812d1c4cb1a1c4438b1338389034c9de034486f2188fc1071c1c647c467f258886d0e9c67e0e9515f0f494f9267caa22674ab729f8ab5198c3c64ce438b0e28661009c1a2009a60d1bdde5a1bd8582784410f28f810d453c8ee501458f195858d451d5ea05b97d1163d02a163a2128aa8a522939a093d5e16a5594dff76fa06e25ca0951fdc90a23f976d08dc28e37f9069076c6a28f9417b139815605d87f6076817a3d58a525bf410f181827208d810e) (ReplayFast.packedGroup 2 0x28288e2186a2dd07cc6de1b881f248ad22a10da3a948adde21119dfd463dc96727843672241f307c85b5220c8828084b2b48aa83a2ca4ebb39693dd38ed18e55f48572158eba50c991e51f4beb6de8bea15c4a4f293852d215ce3a21545bf255828a03a85bd215c85660488f66125323))) (q (ReplayFast.packedGroup 1 0x1a580414dbd02a40ea4268bca8d94d6c446106a0068038e067fc500323a88de5df48cb40088c94d2d34a114844e728534b722845a77f533b) (ReplayFast.packedGroup 0 0x43))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,1034912703640801398823),(1,44646509),(3,18969802313220),(7,52504201),(9,11153934196356),(13,66952863),(15,34290114207),(16,66928799),(19,131132),(23,3753198696999712785),(27,2021525393107865097),(37,55399466),(42,8459669884412440),(48,8670640303837831),(49,14177458265738),(52,30918659735),(57,27556889119),(63,7328125829538321),(67,7085414972735129),(72,7929694120066585),(74,1116631215547548426336265),(75,3912690120793609),(78,2217904611242100202123),(80,55617552),(81,27702433451),(94,7775924272657),(102,32260022326),(113,7183187455253001),(116,8953900354279489),(117,34284607647),(118,34273574542),(119,17556951106722),(123,8316245487441980),(124,17692631593636),(130,41101321749),(132,6203878968162345),(135,3982512187776012),(141,521465870074520850940085676553),(143,145115121196138077561203200518),(144,64072388),(146,4330717656757084688),(148,9857674859519495),(151,26267909127195),(154,4474760959417929753),(155,13837351069831),(161,2183901753896103977),(165,28507678796),(167,19257708261908),(168,67239583),(170,16245767621260),(171,4439367421650092697),(172,24869933700),(178,4331704827912488098),(181,8174890999904297),(182,3898159618364614788),(184,2291705568179814943),(185,8740407098905),(194,9858297366852113),(195,9021514938612273),(196,4476191175622161),(198,1173497048748112227342),(202,17545251864196),(207,8175442374248489),(208,4006599574488423049),(209,28369829518),(213,2183724728223035409),(216,8319468705964581),(217,6838366306374788),(223,31720032396),(224,16317984118961),(226,6485212725006887),(227,26881102468),(230,23794096777),(232,6203463698511889),(233,16385885167758),(256,7329352576672265),(264,6202226479495185),(265,8316179056719928),(268,34426707155),(279,1740343359097169481073169),(281,213),(288,2272956331818531495562),(291,17624188952269),(299,22457692297),(315,4476745495630367),(322,2374898719926325940265),(323,64309908),(324,7327978187137545),(327,7895470747982888),(328,14113579025561),(331,8743762542106),(332,11697516995189316),(334,8248427032451213),(353,3501489495469528196),(355,22076023144991),(357,5588936221332884502),(361,4006810751190003367),(365,25952548912),(366,3500504195612087428),(367,2217651705477819806225),(368,6838846670842509),(380,8738238883967504),(381,34421456082),(386,1163698193149439382459524),(387,7330463116982289),(388,11302507237633561),(390,14539888238304782),(391,34279889423),(393,8459670134234152),(400,66938026),(401,3176313734648058376),(408,2165675699791482383),(411,13080366472719),(413,812775604409310125064),(415,4258836271964177567),(417,2291078250188440113176),(418,8777844433973413),(433,16039733447305),(438,13287735773836),(445,1215431726121681981304368),(447,3699788616699288198),(448,16451657373322),(449,15283694116924),(450,6836922119427204),(451,9024753373889695),(452,12674016471191592),(454,25924320150078),(455,63282893),(461,2039044389960695313),(463,12735291396742),(464,8600682262505613),(470,9575656574951948),(478,4277589541349825160),(488,2002453400643193353),(489,730036072737579217430),(490,2183723078955577873),(491,19662099984910),(494,17001680832648),(495,7895054135087121),(501,8177094318133820),(509,3681987377532010513),(514,2217904998407647366286),(518,7191376222507017),(520,27432146573),(521,6485353944873001),(522,7444210364093853209),(523,1443936746293706257),(533,16522792767569),(537,14786179920862793),(538,20218438504487),(539,31862131341),(540,12674429056479793),(541,3753480243902445609),(544,8316179862026296),(545,1172794100384710537745),(547,7327705597223432),(548,7572182285841),(553,54365839),(556,5851608951050789),(559,307625441653523849238044684),(562,4042487292441436736),(563,34290098847),(565,4331844944099613831),(572,8459670166540369),(581,529828845200978394488836),(600,8738942860153369),(605,23380216818244),(607,17131724417160),(610,1035019521534734376969),(612,8315213198680590),(613,47270107665),(614,14538925758234129),(615,17005842365599),(616,28398206598670),(617,41759374),(618,4331351193964811791),(619,12428826978315801),(620,3418181939239948),(629,66933919),(630,4617887823578812945),(631,10915478740159513),(641,47274312265),(650,55918233),(657,130809),(659,8739870227994),(661,2182526810302725649),(664,7824838290868272),(674,1118157697169370673174),(682,12735559834249),(683,8734904181791),(685,7572182309390),(693,7895343912222760),(696,25168269336142),(698,19323208351257),(703,32274501324),(704,25303962917393),(706,6482668092669465),(711,8354667478227141),(714,22860087436),(717,7225763712521),(721,31326310597),(731,4476193597595150),(734,4330680616959124008),(750,34548842673),(751,10387644708318248),(753,4294653475393705094),(758,4265293525315097),(760,8777501352725636),(762,8742248285565076),(763,16315023723145),(766,22280832846357),(767,8988608282592418),(769,7614348917024904),(770,8460565936967821),(774,157449),(777,20217631886863),(779,8458432382542353),(783,1750216430449094704),(786,4349860170336395425),(796,2273762503968181766),(798,20567081503),(799,31720032416),(800,3753196968252285449),(801,29493690908185),(802,16662522611874),(805,56991437),(808,17555460275854),(809,2021525393110224393),(810,34279359650),(811,2111383731701033481),(819,8175426774258215),(822,17068248608823),(823,4402419562538366988),(826,16314605050500),(828,27824829063),(835,14523474974780),(836,64047753),(839,7330463118030865),(848,2003121418784229903),(850,3429221758189727280),(854,2365532184883574704816),(856,14389804357263),(857,33215563924),(859,17618531535365),(860,63785108),(862,3826243860230852632),(864,29851486861),(865,2021525327349566985),(866,7190821237727808),(868,53821579),(877,66962079),(884,8775571979441286),(886,59089049),(889,8458013627142153),(892,7984500742729),(895,2254761083292252940848),(896,31998188174),(898,27836912305),(909,6767927623971358),(910,2291727616120811716632),(911,9021241693379204),(912,17143959761079),(913,4331351125245600272),(914,1958964514964410499093),(915,3176308505523016201),(918,4582704558108582409),(924,65372832),(926,2292128671981924400),(927,26267917540414),(928,32405557919),(929,17556010027170),(930,4295746327947567696),(935,3813873326170081869329),(941,8988393785081486),(942,8950594840055817),(943,15721588245),(945,24204447889485),(954,7043551098867752),(957,11263474170352145),(958,15283963107977),(959,8739488605949961),(961,4474759320361250832),(962,34558303977),(966,8739488605950473),(967,16593392080073),(968,16039726617222),(974,30253596302),(975,2291077968713463398424),(977,8738942885098041),(980,2002450922709458442),(981,6349527113598550552),(985,1625876454459603950601),(988,34423014048),(989,2562979757172204040),(992,4582917730230369832),(995,33317481488),(998,31721608352),(999,34288008375),(1000,17626465404066),(1008,2784865535147537),(1013,1755616011789292020237),(1021,16385488820934),(1024,4330505721725354001),(1025,1921636923615767436297),(1026,65378969),(1028,26892124809),(1040,17551706396831),(1041,2996110820120584),(1043,2291726909272274026520),(1044,14538921593028113),(1046,66954911),(1048,14539888233579039),(1052,16239850231868),(1053,2183723078947451409),(1055,4041639696592306751),(1061,6801875431088164),(1062,14595412502537),(1064,2254039801739206746124),(1065,4638653771858428096),(1066,13246932362756633),(1067,2183901753897947704),(1074,4474761657628786704),(1076,9856648233628182),(1083,1043991536896405153809),(1086,38867589),(1088,8495404427872392),(1091,2347211256681482207256),(1094,3681987379679494161),(1095,9058904406331553),(1096,34405962916),(1097,7824970893564548),(1098,8315282064964668),(1099,1211226878399102362333713),(1101,27426641056),(1104,4473985260826165823),(1105,2347210834675980878400),(1107,3609641778018549776),(1108,34284608201),(1109,22279223282185),(1111,1034912703361480397316),(1113,33483485361),(1114,17619069466632),(1118,2217327018047162318865),(1119,4476739050561561),(1122,2291438540496316174400),(1123,12116681627660),(1124,23376050819604),(1127,23380213668425),(1128,4331350976666566696),(1130,3753480931387678761),(1132,31721605260),(1133,58305226),(1134,59853461),(1139,7047752506686473),(1140,4584394030761689640),(1141,13357121879701),(1142,31721608356),(1143,4476739050561567),(1144,8953900371606604),(1146,31721608332),(1148,8741144862703656),(1150,9019316205850665),(1151,1097585026463819270525060),(1154,2292093690538897937),(1155,63012913),(1156,44646413),(1157,2183901753888494097),(1158,28398218411039),(1160,4618591512634364424),(1162,16241461903421),(1163,2039043769464269841),(1164,111306),(1165,195),(1166,14521590422153),(1168,17072550654041),(1169,7895339359322128),(1170,8775229331048584),(1171,2364718854468794593809),(1172,28507685469),(1173,8738942885065256),(1174,66938015),(1175,17623653385378),(1176,8424554648407211),(1177,66972910),(1179,7473269964059214),(1182,17066897736249),(1185,33317487153),(1189,4185826495331062281),(1191,17556547684514),(1192,6676408712721),(1193,9058976347293836),(1194,32797444243),(1196,4294724118210482820),(1197,8175441031544873),(1199,64612595),(1201,16520080302632),(1202,14503741393772592),(1206,7047752504058377),(1207,8390129546748476),(1208,130791),(1210,7328126363509257),(1212,4475091664780817),(1213,1755616995645369373193),(1214,8628499261713945),(1216,2039044389820183057),(1221,4602132313604660248),(1222,2217325821778511281169),(1223,29976777868),(1224,3681985041069784081),(1225,5857215542374697988),(1226,32800548880),(1227,2292093904228482104),(1228,14317318129744),(1229,1034857392292954656272),(1230,4476745504038414),(1232,1035019521879539994128),(1234,16239850231869),(1235,3910212324706831),(1236,6697147373222924),(1237,97427),(1238,4403688677870721585),(1243,22071992163854),(1246,65367711),(1267,3947874892925455),(1276,23666968736),(1278,16382930536094),(1284,8986886527348377),(1291,8988467078207629),(1302,3419213807233032),(1307,16791217707124),(1308,21640813087),(1309,8050397425685),(1310,1953810393606383202496025),(1320,1885176344807300673553),(1322,4476191176408593),(1327,7050088975183881),(1330,32401104543),(1334,8947292801606153),(1337,6204150064892424),(1368,3320497155124253221),(1370,4475093413555743),(1371,15283963664555),(1374,62212745),(1393,4294759441364491396),(1412,8734904175647),(1416,20075358734852),(1428,4472889415843353),(1440,4602333653609758225),(1446,2374467466799923413640),(1454,2183829662864010800),(1455,66972879),(1464,2183724728223034897),(1465,4185541234463371824),(1470,8177645568496324),(1475,4475987439157791),(1478,1021823814835202903576708),(1479,13237652943831607),(1481,6486041119715341),(1483,15283964418692),(1484,66974415),(1486,13357118196868),(1490,13769681941001),(1492,4331350711309991953),(1493,8460566477251788),(1506,8316178245122104),(1509,16524542321861),(1510,32808988850),(1514,1700276840813511594508),(1516,34418831553),(1518,57611174492),(1523,6485628823828536),(1526,11291484774925),(1549,4263987174453780),(1553,4474762202281445904),(1559,17610992277029),(1564,13237654830219801),(1570,47276409424),(1585,4042272598797856777),(1602,30089970225),(1604,11266773109731345),(1606,4042275347587439168),(1611,27970322512),(1613,9023168515707452),(1616,4583551739348680223),(1618,20438653577),(1622,4476739048717849),(1624,27420334729),(1635,2217381489511067848768),(1664,46481049),(1740,91295),(1741,13837352907399),(1778,9293627406424585),(1843,6676136600078),(1892,2292093695651249166),(1909,39917193),(2012,2300951271014707333256),(2096,53560973),(2128,2217796525470205970568),(2135,18973426985476),(2149,17074301014193),(2160,81459),(2161,1984404021099373068),(2170,32405560992),(2178,16591647244960),(2185,984109663875323186975876),(2192,33483506383),(2199,17073763356869),(2220,9857680237408788),(2224,27554791967),(2234,17622037535392),(2239,16799417837709),(2241,16383207111839),(2243,20080190573060),(2266,2069753352429886537745),(2267,2003119425784651268),(2288,8742042118480525),(2299,17625668504248),(2314,63297761),(2324,63292109),(2328,65389215),(2361,127713)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a4a43205b819a58d85d6282a17635d932e9a4960e4608a7e5ee5193627a17658ca36690c98869b781991fed7921fe97c942fe176397a2c24eb8d7690c95e258d9632137819a28286525ae49af26ba169422cece64c50471fc883791988350a3cdc20a348c704ea4e6402941a523948a23191e60be82f641193ae420c68e170504704e88c60bd81fe31a86563da9381231c13a0ce834e4eb93823e493d50a3c8c61c58a82256904686e9082422a38e42f828e464500b04e83523b7a35e2a589b63fee2ea9614b0b3988e5e2bf8b063058b4e2c4413b04ea98e55c813a9a9901a19aa68e6249896589819a14f8b09009c02616e48cf3a88ef104ee4325ef813a589868e936957251f84de0668256174934618d9356119863a14193a661e823a0bf83166258652064cffa06443171a3863a4d593a6023816208ea6662a892e200d873214e89ce2339441064c6529eb413b066813a5ef9572174864e51f84de59486c262586121a4a406624413b06697be0c5986604e96c6402902a884a3826af861e625413b0c5986661280126249346369822e1889ace3e58e6615c98a22d5808a011a5d206481395b1d8025ef431706682625ef864e51f84de3f081766128316884902a402d7be40294ee624422b8bd8199086c22a0868025474c572a658e65352c096352841210399c1352da6a10799b5347c5520bd465b5cb87e1166c086635a56d09acd4a48f859a11384427bc99b6052a9b20be834a0d497a63b686d67be8a769a391d2347859a113844248f814a46c901a60f94ce19681562449f02210826a53151d3052923e3b49d15347c59a113923e110814a46c8d1e73297a61998d4a7bc86ea0cf83fa6ea80be9339a0d352c59a113923e11097a61b89de1347d23e05291b23479d163b4a979347c59a113923e110814a46ca77a7ad97a63b48eda8caa8d62fda43a101866613182faa069096a3283ca6ea459b48f96c67bd859a05291b23478ed216da0220f983b2732a97a7e54d1f0529d15166e4325b1859a3b4a055166d23e0529d16199863648f814a4068ede5b18d0ea6c866680e983e055850629d82faa06859a5629642039964d166e03a48f91b23b7a77a40682faa06834a1b8a02235294ce1608496474859a3478842565465b5b5819a196a81a56956c7052843a5e98ed23b68ede9a298125b1583f4f793ba196866a4e3583b4f684e65b454cf533964e17896c95b1d6c613993d24f682faa06983305b938d5b1d6c65b482faa06982f05b95a5604d23e9de862e7cd901a8b184da3b69812066582b17785da55f581313684d6523865a19a93ad5e9c14a5e5d23e74557671da88b95d8dc4a6fd842a6da57532d58386024a9960bf56e73c68efd37fe0b6381a10d337ccde37f84421119d46755897272150a31b882f537fcdfe11690a1543d50e5d4842e40796e680857537fa9fd63819fe1337e89e337844a773a0ee25ca11d5d1e0fe7cf843e81043e30a483e2a648105513d22a79f9dea10f9e49307cc1e2c4523748d944d4e9d2364e9470b48d8709064d236064574348d9d115ced236a02410f48d810d2ffd2362ff46ff48d86fd0d9d2360d9460b48d860916ed23616e458748d858532ad23632a470f48d870d3e8d2363e8452348d8521497d236497573748da3115c8d23689e571b48da4755bfd2365c6473348d87315bcd2369454dd348d8dd15bad2365d156cf48d97390b2d2360b256b348da225261d236261455b48d8559537d23653756af48daa495a8d2368a152ef48d92ed170d23617041df48d81dd363d236363568b48da26d091d236091566f48da38958ad23685f4b1348d8b11011d236011561b104a015543e08a543a02d582c4525829c2e0ec9bdd582c3e20ed9fb5558d60a0f99561582debe0f39f19511e0b25119f410d8d60a7d08362811560b5828436114a089582df761119f0557ac4126e955a380b95a28224ccf57a83be33383c6111a0d557ad5ea7f483f27ed55eb11195df1069f8d570e08a811845a74255a30f39fa1561df4e7e084467c45553114845a72d554f3ff97525055547a54833d550c15e0588321510da7a926994d0c8d23694583214d2d34a107985d4d2df5210a9cd541cd34a41c4e4767599da29d424b510824a39188d22399849391ce46510dc5651088e223a9449510dc56510891260b424b619824a23f98314cbca0a195932d190c3760de86412b2d2322b255230dd836e9de55130ce82f5097d0328c5902a8aaa212441825e9104e5348d83769be4ca73948ca5543ce0682554fb47694f71b98c7d53cc33a0be54b7a2a8359526c4527c5423367782322578a9e289544f6b3822e99da6223e54dab36a868a15c4ff70be8e662178ff5475c6828b2432b0218329289cd820bf497b3688a262a8895e64c8e663b2979508fc23e25e45330bf8532399466b48d86693fdc85264b4cb732d8ff5142c50a47e4e4315ca9aa390466b19a8336475a7a93dae9463de8f69511c3b27f053a71018709) (ReplayFast.packedGroup 6 0x3b5a7151acdc2a55886b258283d20fe9eb91acd60a70a9bae0f39ba1156c55a1ac8cda6ea46b310f84466ec455b7049bc210d9c41067c4527c0404b24c849e1258472453a52e376804a156819e46aa2c618a455b0d4a209067cc9e11c914e2b4819e1ac8a72012893216281a2127893294b8376206a4fa4578559206c932376a52e2a9881a2b6938e00493d929cca963c7a37a3c98a723488d8246c4adb0558932376a52e6348aa64b68e5a2b69f56195801259c4adb30a8d229588e5e18d909a35d8542995a0d25974ad311c9211246d2da20680123bf404b11c804a484448f5a495925a3995a530438b59788f6598404b401914e11c849e0678c9e21e8aa633086b20e2804a10d843e0eb848e710a11a07380a662080563f28f3642c810224687761e488162d1a0ed123c932376a52e3488ad20d48636397a2c6150925682e404b0e28c9e067847245386b24018932127887a3308b76348a5624b0848e356863639791621509356394804a2b69c1681c9dc280c80a62ce87920f84adb70683b62b64b77327819e11c914e1ac887a31d8b767048cdb1149bfd31de04e114a0912ddc3b60158cc22b6c57a01b8fbe2b699810e2cc9e067847245386b24018932376a52e21e8cc20e29baa7c380a62dd9f163bb8d227c28c0231d806e44c83ca3c09ef2336839d0e2cc9e067847245386b2401849e21e8cc20e29bb27d283c201b8c027d18d227d446b324c8dda1ac91b234882fe4b0a5591acc0764aca9990e2c44624c838a3549f566f08eee1ac81ce0f093bd0e2c932376a52e348a5624b0848e3568ad20d48636397a2c6150838a4959f227c79bae35e86b25d250074538472125849e3278932489925a4a59ebe7ad9ec211084461ac9caa7b48d2295892c21238d5a2b4a99a7b183526e881ce40152974a59f961149fa23489fa54a5c43610f9fc63489fc9496df9e7b384367f0522711c8b9e484ced69ba51e710d9f5d46dc4366ed518f10d9f5945ed17a46384425f6517b4639e4a1139de1458c22208e8e51457c76a897514f1278ed6397854a18d50c304c80ca011508f0298b96620508362d98b229d4a6369f8a61413da8a6a38a75301c9b63014f774ba8f75307cb7e307489b146860615847032268701245c78e0198b222078915401c142501871650241bb06f81b26d741ab06e81a93d9d0060738f650a5c8fe0a54f574a58f560fa9ef112fc4be1304f570fd929538ed91a23f914d362ce3a362954d38ece3a505890204e4e3b23f88fa5064d8b38e8e7290e8d8a5e44e73267917a5064e3b04e978e90e899d325d66e4994af72bd891224295fd2bdd39a24193ad295c2ae0d6499f267979e23a9415267c912238940d1c3c6a68b9870e3a68c5226744bf16884bd06ad2ea40181aa74149fb33da87a2ae48032008a75275e9ca0e149b32e68b1125dcd5e635a889224cb221e6915d10ce25625d431755082f909dc43252b82765609226406951649689d61199382149956613783164e9823a0bf443309d958248989fa5458a4655f84322bb8af636c974284d954a04e8a7e2828ab24e090f6137903e53b92fd10cd38248982765608432224813a5aba135224c432316827656088924c5443309d9582291957e10c8eae04e816e26c8e665428d76559a29a44e49b310c8e5609d9582291957e3ab813a4e0816e48989b259b8c563a8864a4a8955a90e95322428ff526cc9fa54582765608a4655f813a4e084de05b8c163108c12484954a26c816a05da9da556443309d95822a792263a4843217d966d27ec276406958109dc9fa295827652b8e3a545a432066a382325902a0d68ece53a957d27ece6e3988c2a3978d76295827652b8e7254c89fa552947255f9932559906e2a087164678df26ca9b2e43088c629d908e23da5ad27ece7254c8e6e3978d762958e3a545827652b8656039813a23184de95aa4e6559957e47989fa5ae819939cca5609d94ae39c80e6868813939cca5609d94ae5529472908957d325c27652ba3824378e3a5458e6e231877e39c4a572958c96295954a09d94ae38e8e6e04e8a7e90c819a8d389f63d54c972a9a26a09d904d295ca562a687fe325916226d8a75325ca5604e87fe2a68c9646d9565325c27652b8e3a545970e85a8c5a43789a205a8e01295c27652b8e3a545955a295813a4bc9381295d55a39b8aa692588c654ca26a09d94ae38e951655f91e6295819909dd22609d813a0a0d51242094f109fcc9645842774cb827e09d868e48982825c8823a8f542830a0819a2748e3a54593822a98aa239b954aa07899605590de438a2aa409a5868a78ef298d8c2aa45532f1a393820cb816a068955a239936e47993820668e3a54586523bd94d13d5d1d25594e7355f898e3d54e3b39ca6a64028aa61aa8e3939cd2fe19a94ae40280e639ca7fe55f51e715d92fd033c0ce01151d38d9898e3bc47fba638c6a08b87fa3bc82fe464cda618891d142fe99615c47fb874a42204e90be1fe8e5e85d9192)) (q (ReplayFast.packedGroup 6 0x147c8c20f38dba147496b23a88e231b9485240c4761b980da48f80063b78cea13f86de7ac9e666679e1e7a0999a7808e560ec844e0f381ea7294007332800611d9e821149e010b4c2d24ad430323593c10b6de6278682da0c083b2a6a9dfd235c90624393d10f3d2c604e969e24093d1036c6e603683ce0b4cb560b443cf03686d21b983ce314a78d0f3c0da13f86e623586e603686d22ca83ce217a78d0b4c2d20e148d788c8e563fd432711c832521dced286547d32ce83b28db43cf78d9e761079df5044c0c204443932a990090b6c2da79843037989e1a0f29b990b6de1a0f39ea90b4c0920228301036d23e33a86d21b986de1aa94f611d84720368dfa3c982d20b6839277b9e027569dda1608bbea4043931aa84527a38ec678642db33a86d21b986de13386aa78486f60e49de90b4c6de1b98f2633a88761b78cea1b992b625a90721f4811e03694f60dd86e61b78efe0b48a423c7822e0b640db1b980da41c4877209960a3c040db53d8ef63b7847211d8cea13f86e6058887603689be04688d625a49bf1dd896a216a64226f9dfe75d9eb27a59e1a7aa8b2235049bf26f9e027569dda77ea902a33871126fc45279e9e127a09d6633193cd25addf67a7845279d40db33a94f60dd847204d8ef6058896a1b786e621d92723d1847613f82f60368a7525ac9d2272896a33640db05881360dd884e9a2884607d858a1f8804603696fe3a28de5036c9be27180d93d1c16204d84720dd8cea13f86e62fd82f63d18a76213a68a21181f60118a1e9eea8813d1c9d225aa8820114f277799e621149e593c6e0ae83284527c9487733a84fe1b986de3c68f26558944699088753c9c6de1b984fe33a8f1a3c99de6114a0ca7eda6420eea14d3c9c6de1b984fe33a8f1a3c992b69909df53c9c4520f983b2853a6427f34f1f6cd86fd3c6c8265829de63c0ddda0f29b853bfc2d29c24ef71b986d29e34ec716083930e485f939ec59a15c4ceb11a8c1f1b486391bfc6fe0be4acf2d591b927cc9f25e24a737b79ce61139ff129ad34a7fe4a5f1709511296cc128e18e5d28cceee0d48f71285d2322b149f35549d221139f2d276dce61079cb50b4c07602182d1246c54e18d48d319486c240a903a8aaa2f29dca29d224ce626698599221c6568e0902a3bd4837051a7da476482f02d8a71077cea60778e5d1ceca7e3b141bb09881b91aee56a47446770dd93a516dc5b679645f70168891179c372430452f0dd8c1d13ac08a33a448f0de8d6a2c4436721ba53e1d2431b0dc8365097cac626da4522a58e5e29d85f6051853a8f241bb06e8a5e296852d06eca8e373906a7bb41733b58ace874a4522a9817206ea4b63c141bb09781723b5a1d29148aa606e94c6004a4b653541bb05c8ed68de8ace874a4522a981ba03ca4b61a141bb13a825e19581723b5a1d28de811e9149c5270684866df81763c0953e549aa3606e425f05c8ed6874a37a0478ace914935e52594a252792da0c689d905cced6874a37a0478ace914817209792da1239596564a4a28d9873a488959d123ced68748ace8de817209792da1238a16047a4523bf85e657b88d20c645e73b58ace874a37a05c825e4b6811e3bf848e28588de0c6ea3671b425f874a37a0478ace914939e4e6938e03da4a28d9873a488814105cc48e285a4522a9831a05c93c6004a4b64f6417309386563b5a37a91485e605c87ae4418a522998a6a13486c239e902e40c825e21f90268c581fe43482fe509814a20d4173179a21240a81710c6c6561238a1605d87ae884902a0c685e641e431b195848e2858ed68de8ace874a4522a9867628ca5320c688c220b967919dc176195891a864968e22196a5123ced6874a37a0478ace9148aa624ca726890a5622b189f23c786560938f1a3c9891a7129c6e12386ba06f8675123ce6e656848e23d96a53c9c6563b580ea3bf9c521218f013c6c11e0508f264f698469a18f1a7164f273e494724f14f1f3b58932958a1d28de811e2b3a4523c7939e4e681424e3a6869bd4f1f3b589322b189b6012a1d28de811e2b3a4524b68f1e6fd8a965d8841e95b808a6f14a173b5a37a2b3a45292da1d204786aa2a98a163c985e603a9c3290c86293c9d59a5ad80125a54a1751993a23e493c90c6ca16093912e1d4817636f83193c7d2da45a4f0324c8c9e9c54eff13a80ea7064e833b58acf54494f2021833a914a266271a5b20c7428f53c814a0cea1de3a0a452502941e5018a123b58ace87a81d6a08936a50394220a38141396d4e66ea49633d1927a2589255017c08a01f805d258c9625464d7b46d9c05356d4a6237949d336c0da011442f70b842e6fa4c775d294bd109c42631d9ede1149ff531dc41e10b9f2d2ddcada66d8b4767884466704adb2b684361149a912b6daea10f9a69007e1d600795c52b4c012074488f4ed812252441bb03c888d06ac1aa16281ba3dd9b71067c19e81f41ab06a8f6529ce55a43e8115206c23a0888045012c04a24c8c9e) (ReplayFast.packedGroup 6 0x5f048ff13f91661d689625bd84fe68088fe26fced687448ff56c8c7a5bb475b13f8962911822e4bb9a0226f85ce17a93fe572976a5d38172450975a4a8970e85a973e31690de43d82fe8b089a23d8814a5ca816a23fa3f61d6971126fe44626f85d656a96da5b081729b796c926fd58a595965a05c8c7a593497f31d9c31235c11e31d85891fdc7f6648470f8da890a45c46df45197c51a9e10e2cda0ed19ac19609382564e4453f1b78d0e110844e66d419714f936a065938a19a8eaa09d84e23a993863ab937e46b86a64d7877e4d9869e42d8c5a4dd88e29fe8c2a5ab8e651a9c53e4da81964e2866a3aa82761388ea64e18eae4df8a0a46b80364dd88e22ae90e6421818a35daa4e4d98dee25f418b00d86a62a78e6630aa7fa3168ea232889ce3788dea0628a765d0a7d9170c2fa17082f519ac53e4da81964e291ae19a9386235937e90d93661df935e1c38e61235c66a065938a46b8aa63e88db63c1466b065938a46b81dd14fc1964069389065c1964d7866a4da88d614f816e4e18ed239880e60c0453f19a936a199853e1bcc6f200186e914fc66a14f9369235c66a4da937e2a58ede0d497b226d8a323fe466b1aa81964d78e6e19a93862358aa605b82f607f890222489be35d8e668fc8d32836913526fc16e44e9a9605048930bd82fa6688891240cef266899a63fe48d7065937e3c18172240827519ac1964d7a4e6119937e0508a7a27da4328d39365065c66a4da88d6276827606584e24d9865226f938625e814227d88d21739361276e4b619a936a4e189da194a2be4d949db19a936a2358a0a6a9871a26fa2be4d986bea9384461108d764a6a3f211994ca4dc814266f937526fc66a4da88d66a9868e1b085d68b1936525fd1ae1a996ae3a849034df91ae240938a25aceae3e849034df88d64d7a4e64e184ee4d848d74df91ae0a04197065a34a4df46bb1ae8141065d1aea2aa4ca065937605a818a2388b6e18681424378dd26229385185c0b6011427329086163778daa09c897ea68889921de7fe507483b8a9a74515aca823238e5e39887f235d8c2a0bf919e0528839019c066a6585691bec96627289ce3418b9a5c6456b0bf8ace019c0661528e65019c0660bf806666a98aa15a442b8868429143c22e258442b10a8546157855227289b61be87e655e850d1becb4a5e6450f019842b14382fe27289b6a6f8d121f942d30b4842a29c46f75b280e656a43031bd830200186faa218e5d1bec4fe0c046e70bf891a397430348f830274588761bd8c161b98c5624083020be8b3e2d386d22bf834a40686d673286461bea81a23546df1b78d0d235e2c623549033b4a3ed1b9ceda1b948d722c95460e048b353596da47c95aa0b9965521dd23e0c09d160c0923e1b891791d3c66618e46f70c086f648fa7791bdc302001923ea1046ef67c99f629d46e70c09d151b7d8fe10d98ed1b4d46e7328e0674586e2191c6465c9844e1109ef1191dcf6746843672d45b7810844e7c0451f10d9cc1132c42e6b79ada357430314f83010e7ce5a10d839d0fed9f210d9aa90e7d5ea6ea430319983fa0c08006397430313283fa1bb86ea14783022d5808a974839d147c3fa0bca8ba15c44cb0fe84ca001851ea2e866663a451f1328cfe00183fa14786d60c0808a0e7451f132800644d44cb39783fb39583fa9ac442f10b8d5e6a1841268e442f02584126a043fb395a0c213f8b0aa658a5a0fe8a766be809610799f10feca9a29b8a960929a5a6b78e461079a390e7e5b2130439b53e8e560c043830fe86450c0c0060c094fa9de8d4a6398e790c9cd5e6358c550c0c0069de94fa35298e616690a10b6ce02a7642d32769d19036c42e708405b1e691560169325019c55e39940071b486e600199460bd400713f8006019a68e06640671b786e60b48f2633a84fe0368ede00180660b686d213386f61149dee1609dd90b4cc1e13f80da3b780060198cea1b986de30582d248f8382a608ed23ac87fa0be88528808a76066982a65c406704e8b7a0f340073b780da2308cea13f86d21b986de3b4923e3ac800631f8e5601983ce2358c420c9830224496850c9cc7e2ca8862382839e1f8839a1328cbe2e383261f6439f31f8b2a2189b828ca8b86132839a1f7832726d89ba39e40671b786e648f800631f8e562ca8ed203688c233a84fe1b492b6a6088766e0a32a8f08b86132839a1f789b639e40071b980da48f80063ac8ed23b78cea13f86d21b784ce11d8472240896a14782da4ad8e5621d9b82a358b66205832601989be22c85b5019c7764ad9de677b9dda3c09d5a781858202b87c6722839e77c80663ef8b321d349bf13f80da3b7847611c8eb2240896a1478cea1b986de113832672683b272343271b786e633a80da48f800613f8ede11d84723ac890225a851e0b68e563b492b6a3588768be8e0a1b483260dd88c204da3c226f945e61a986e5859a0e4aa920a02196b255549bf244946a51981428a4a432370828617c9375))) (q (q (ReplayFast.packedGroup 6 0x483a3de133882257691b21fba57e06747ef13388225768ce620c83622df901a1fb48670d4833604e816e4eb483b135883a48396d20d4833660b813920ec4ce46c91daa66855a073819e20ea70a02385e27dc8ac22c2483b13391b2476a99a15684de20e882257685e221984de135920e5b4835246848672f58bde29d8c220b2483b0bc8956663a2ba03b8275204c81210f84467d248333388cd620448232b68b45204e11a10d9f7d1efca96a7846bb008850119cc4e61388101178c36e0dd91d9177d09229d419f5d1819e11184367db45b716d9d050d3d0025e8890e5dc420b3a68e96303966d040c20a050898e082814250781020d3a28d0a3ce66397971a3bc420b0a3883a082428f082822e09c828e170c34e507428f14686063678682a88425b17085de2a9828e09645df914825a170e22a1ef43172638101082c7be040c4660508102507825a170a282082428f505828e432425b20885e250285de507825a0c585c21ae45df507834e177833a09645e350785e20d381021ae45e350788225068196096a4965018baa2869422370827e50388da21992d63fd43172a9a34a432a26a422a22a0408141096d41a09693e23718196178825650584660508a7a42b94060c582fe052a16a92f90e243980de40990868c5a33685e829e2e78d7625c8e6630aa9f2230885e20c94090c5d416119814206585e20958a1a07fa705096c25a8bd9421096cdfa5068e6e3bc8dc239b941606591c63988e5e35d825a2a8a2be4f885e266e940a6cc868e15383160bf8102635895e050425b0d68891082d3965088dfa11e820a505a7fe14693e1082d39637e8196508847a505825a1928635040d4221ef941e06588124e5835a11e941a3c58a0217886722ab96128e081ba08180b245b8f7a89ca17a3188f0e0408c1a08248131ef941e06594222a3895a0ce941629ea16a43790e6421a316204a2be4f88bda8cd947a0a78f0e35d8b9e50181fe0378e664a6a9f20bf481306587be507833a5058a7a3bca2be39792fa4f845c320e88124f888764e591c61704877507819617882565088dce0c182e650590ca11ea49650694062a2827e503483b2048823507a2920d3c3320d3939605b9415204c7be88a941627d942229e93e285da34e4e547bf06591c61efa26a5058a4690c94224f882e64e585c31a385c11efe4e60d6a4b68af8da6a459b321a3875a149863a0bf867601d808a005816215c8afe4ef85020ea85091d6db321a381f618e823a19d424736482451b9ceae39846df1ef850e23b93d11accc7605c84ff3ae84fe50f80ea54e45df4e59472507446f56a96da59c93da5b292f25ad4023008846e4758021171cd5e6358539143d6863ba967911bc46e8b141d39148aa60748f3e03a958e598812259c41d39148aa605c81d244380ea56b81225b6447b3a0a4522a9847913fceba53680f6065447b06590ca05c888e07444275aa88f65a4438b0d682f90d1d6ca56a96569b796c10b4c3761028c950aac55639940230b480220aa8e650cbc85a20842d30088d3239782ab15098dd036c4720df403b0e293bd008c4fe036803a008836e0dd8ff2459850e109a74e0b440db45985de0aa80da34d8c3a0cb847a1b78aa21a394ca18e853a11c83450cbcd320cb846e1b9432f0b48ace0bf42d30b497cd036c2aa03685de0cb875a1be432f27c842611d846e11ca99a9c2808617186de2a8832e2748e621028d469f88539171c42611b8812903846a11c847626f9a0297f8e623518d3e3c688ba1ac88390aac0da17784fe914a24e31382aa8a98d1a351875a1098f1a11b847236e85c6680881221d865219393b658788e658b4877232a2c221d9391232d07e5d748778b088e656f483b3e0883a4ee88e6593483b194864e56b481382aa0be1149f1d171c81210940db17784fe17180da9148c4e0aa875a109846e11c881304d88120d68f25204c32e05896f10aacc4e0aa8d46a8d40db17185de20e8e822a884fe0368d3234a8d363118c3a21d88caa68811e7758a6a869881211b84720cb89d229d48cb25f87e28868a6a11b84720cb89c692348770368d3634a8d322a884fe658897e1f88b1e36040db21d996223f8e6213f8d1a3518d3e1f888d631d88ca036846e8c148ff886808e9c2842520ec5c617786df13f86de34c8d0634d883a0d6825e012a71612186391b7c6de21dc9f21bee8e239946df3988e663b598aa0d6a0da10945c717784fe26f86de11e8e623998d4634f8f9662a84263c6846aa6686b22b5447b3e58d32397883a30e8c4634d8d0634a887611b847a121863e1be848e171976614e48770bc863a11ca99a97f8c0617188ba14e46df31392ee68085de26f84fe8a98e661c78d460aa875a1098f1a11b863615382f61b788fe4e593e221d941523fc70e09b92351d6c08a27542ab0aa89f1177c4fe45989621d685de59c89be13f966a13f963a4bb9a0259da7fe38d45df13f91661d6896291188fe17797b64bb9a025f495e626fa6de) (ReplayFast.packedGroup 6 0x240fb76881b2812811671081b67d183da01580a200791da182828a03e8f2e3ea832e207d62283b460b76881b2812811671081b600781961bf860a82d46ff0a49dce0bc9e7d182c1b28129da20459c4200791da0cba0ee04ba10e06d9f460f6860a20993d5182ccc248385f2848411706c801e045807647681366ba9aee95f81650dfc34282d4117045801e01d81b2476a04a1789da2316a0fe35381be21fa99a36ea452517837e2f8a4b251986fe269816e4e8437f76881b2812a0fe06f8c5a7d1801e476a99a36e887e02f9fc60eb93c9045c01e01d81b28129da2316837e83f81be21f8cd6518a1d622e8dba215876e37681150dfc37e7d181b28129fc60eb9da200791da0cb934e83b437f007807606c91da04da04a1789aea6bb80bea79a4b201187ce1ed826695489ee37787ee79f40af0d49e7d007dda27d191b20df801e46c80ae056a98902bc37e46c9f4684380ae0ee88ad02bc37e46c846a7d1a10e2c99d3601880ad06cc6ba056c00684840af8db9fc5007c3767689d36316a0fe06c887e22c9c4202ba10e4b7891683b8082007802251840af22c9c427689d3683f81b221f8062049846a7f180ae3d483b205fa0b63d38f42182a0ee2078159182c7c6182a12122cdda283f9d3606c812683f88b20ed88ad22cdda23d488af11a9fc5229e21a83b48932d0848d223c3c242348670fd83da843a9be7d1482734ea121002c0fa3ca8f363c48f4a4358fe6a40800a2b884fa7f18656124a0dd208c3c21bd480b0ef85824d0470701fa9522bb83851c0c5822dc93351bdc4967f146d3911814116dc5b6a0d418315781823959d1516dc5b610d844273141832d386d206086eb0198c55060c55e21482f206046df6398d4a16646d33958c4e021855e38f44eb273888d132e0f68159da6845a12604b9c49019c06631083023058c3a6968d5e1078502352441f2728c0e13a842a20240673108c123038c1630e841e2a586d21b7897610a806688184c91b8c2f22b246df3038c1210786d22a58c420c08c1617186ba352441f3048c0e107a63a310830230595d694f874a1719232272842a352a9861f6442f09285024cc441f31083023048c3a57588561c18c3a310841e2158c16019842d107c6de3108c3a3048af20c08c1657588560c98e4610780951b7cc4230e8c120c095d621587051b4c8b622988ad143c6de14393c6242969d189c9927634617021816517cc6e203a45db008944d14ac07604c8615149c8461c044db270a63d104c13629da57e419439b4af8b11061c2f603a86ba061944e1578e66061e99a214a996060d67e29d995665a843665e400b060800a06143933bb83910e0cd3a254437b33395a109ad1da47aa9baa6f8b5e03d424304c848107ce04a8438cd284640f754380f64d6961a37f40f74078446104a01903ac0ea02ac0aa9a240eb0018d1e6bc40ab00181f202a8e5646c40ab07c8e5609083361b886d60e6813607c80065768b7602a81622e8a57e149819e5b380eaa3280be131826a0cd835203d8eda0cfc626a3a88ea04e426b3c2833d03ac0aa058800657682420e68b7604d81f20bc852695f819e2e88d82102834a0cd835235a837a156826a03a80061b8855a2248a1e49287e22618bea2e287ee58290960f29eb509ac55a067834a0cd835203d81cea29879209a87e22618626a3a88ea402426b4b680e65a140f74f480e64e340eb09a80ea03d9432039939909ac19663180e635640ab0018b7609095da0e68d8229d840a0d486d607c8d6aa66852a09a8b42123852e2e284c6358819e00186e2156834a0d486d63b6a2c61fb83ce02a882603a960a17c909509ac1f209083520018b76576839a360a99a14a855a102853a29d87f21b59f560bc834a0cd86e235d86aa0d8838247c826a71387e24409242494a1422ac89c2438a9de40984da14688b260f8bda468816ea9c95b914ac0063888ee63899f7220844db06594c6a9c827509ad6e647c816e473424300181f2395944d07cc39a07c8006090993a1ba42431b8a9d507cd8a607c8c160908302a638ede0de800614f82fa0bfa81a3fa86d61b881fe146852a19185da4a98b3e14b8b123b48b8a131816a09a86d203986f69318a7a85a90e68c584da21995a69c38275136c4da087938d1b4c26a40284da53345db00181f20c082fa1b88646a06a98e3b786d223280e63b496ca55d85da5d648cb07c8302a638ede3b486f71bd94b217695c9090c1f209083022578006218884a63c8a75136c4da5ea46eb18b86e9114c45294041f307c88c9114d586114843e81448cb00191da46c862e63a489322083ee393488f272896626c487728390ed20ece72267813920cd56a2948a4d182cd3e38c8bf5033e4ee16180ce18246771a3935619d8639208e5de215819d0e0c3823d547ef133882257691b248383520cd87ee04e883220e80e629d88461ff931a067483321994891fbd20e0cd84e613687ee60c98391fbc4e648383360d4948249184ce20895da)) (q (ReplayFast.packedGroup 6 0x784a647691ea04c9e7e0cd82f2016a12283f85f21b581ce82da0de71084ae14aa8ca7f18c9e160827a066405b000a11a228813203e8336848a8ca34585f271082761bfa0b5007c1b28129aea6bb9da206d81be06b9c4283f81e674d400b31a8275000c00206c8059000c1b2000805e8124003000a0fe007800a3168d4e354a9aaa6f9c428869d364a981c683b405f000a0fe335801e4f5405b812800283f800a31681ca06f81ce137805e74d9da27109e7e04c928202da9aa0438d4e3628dda0ce8bc696440030009c4206ca04a01681b676881c274d800a01a9fc6886a9be018928101ac00271081b2812805a0709d3606d9da204c800a02283862bb831a4cf405b79f800271088c2007800a01aa0b6a4f93d201682f277382920659b464e3816e4f68a420b789ea1a2a9b9016c1b2812806a82d801e01693be1ada0de47a80921249fc5024c01e84880924f58d3a8438002710800a17d88a5024c1b2812801e01684e24ef406b0aa8009016de7e03e800271081b2812801e002833684885f282d806a02480a20709d3604c81164a086fe83b881609d8d3a249a10e069809e01640a3024806a84885f282d80fa1aa800271081b2812801e065898a0a49fc677384960bc91e9024e12217ca0b603e800271081b2812800a31681f21398b4a065829246e9dcd01ac1b2812835284885f282d80fa1aa8002710801e0028c5a76881b60658292773809215782f28479d3601a84fa9bb81f101ac1260009c4206ca04a06d80a2848801e3f88fde4448f323d288726f2817e843877621e8381000c1b2812800a01aa9aa843800276880fa12b9fc684885f2036a0b503ec34a03aa121000c1b2316800a01aa9aa07ca10e1aa807e812801e0439d3647a80fa848a0b603a834a12784ae964a0de7f187761f0880a83b81562c88001043c07e0db81324a0a85e90ea8ca19e83360c8406b0469fc604380b606c806a47a800a01f801e316838e3c887761f0a10e07ca0ee2c880022059281046c00a0db81b201a91ea043852a02d807e6ba9aee12ba9e628f82661eda55227b84aa16c8631043c1b201a91ea002807e812801e6ba9aee8a29fc612ba9e61b183420a287761f0a10e82da0ee2c8a90a445900e1c1826a15d85fd03ec0b604640db0028c263ef8fce3fb90da21ca11e1579dce152a0a215f836901ac1b2316800aa6a81f2843807e812801e0e18b162d7a11e79f806a76880da7f18c261988fce37f90da4048776a4240db06ca04a483800aa6a8c5a312807e0e18b5e847801e0db9aea02f84aea7987061cfa4ce0b187b624b8e42043941237f846d01ac0b63949acea84406320586a5007c1b2812801e01888667104063002801e812806212b9fc60f180d9018c00a007806a82d8556847828a0af9dce01892e6886881651da0ed018c06a82d82ce002801e02282b281280623169aea6bb80fa84383c67f180be12fa55103ec00aa6f801d01ac00a007a04a0fc80d9007e04a002806a71080fa82d83f200740fb0028062768a04a74d81ae03e411b1cf9e7d03ec556154a21a337932901ac062768a04a74d81ae47a800a31683ee0fd83c282da10e7f18b4a12485520e1a21a13485560058cdea5981421808f9e1818315018c00a0189c4201a80fa812882247a40fb0028062710806a11f9fc60f2a0b600286da1ae406b03e808a0fd83c28439fc6032a96693f85e5018c00a01881b281281320db852a01a80dba6fa10d01ac07ea84826602d811a28f9aea6bb83f20f1a0b67f184aa0b0a5529e985a61d7a8c9018c00a06ca04a47a84967f183c6007e9aa843400b7d1800a007806201a9c4202d812a03691b104adaea6bb8f2284383ba0f9837e7f1406b0f683b601a40636bb9aea007806246c812a71081e701d972d04ac1e67f1800a01891b2812801e7d1805604a9881079c00a018815b12591d904acfbe3ea881e045c85a020c08e96c4063056801e2eea121007c1b2002801e710806246c81ee65240630029f4682d80620f583b201ae04a11f9fc5018c00a0079c4282d80b67d18062773806a04581e604a835e2cea0ee1f18082046412b00284967f19f463e98f1204a41e70459f460189dce01a800a0079c4202da0fe316a10e4b78b262daa30e3eb8fb615c8f6e4368bc21dd878e83b80822d687469668e5225b828a079820d018e0b61338fa6045801e710807a00280b61258e527f181e607da0a215f886a3ef80623fb8add133c00a82d9f463c481161259fc604ad15a44a411706c91d9018c0b67d1835e0189d360bc916231f401f00780fb06ca049007e0fe7d18c5a13381ce33583da0078d4e4f5401f00284ce47686f613391b27d183da83f81ce0159aea6bb908e1e48129002df4600781b281291da0459c4201583da03ea04a83f9da206d9aea6bb800a1bfa0b61679fc6423879e1e4a10e04ae0ee6338129167e04a83f9da221f81b63169aea6bb93ca22e876e1248636360859e83ba96604ba10d002e0fe335887e06d80a2) (ReplayFast.packedGroup 6 0x519a768189a723b28a7606687f2244898ea45a05a592a1e229ea16a590aa7643841ef02a86ba58e84de075964e051864a195958a25e964a85a90ea908a91619d914a3b2801608ea3d606696420f38afe733a8de0ea866d079c58e1b0414702a81ee0669656075964e58e84de1ae81e602a9656075964e58e926a4bb8146596958a470816e8a494b9051c0aa2a881d6593963a5958a0a49a92ee85d965a18a9a6229d8466592a16a43990f6421903e9a486c235d864a4a6a3f218e94ca05141ef02a81d6593963a595926a330891213d86ba07b8356192863a57581f2562a4da18a9a6280d8a763bc8c2206292e21cc41f3192863a05b812632aa0d907bc0aa075964e58e9656079d27a85d8c7a56241d702a963a31a81e607b958a0cea462075862a258965a05c819a4ee84f61ae9e4507bd3ba07996422a981ee004965507bc0aa079964231a94ba58e8a463b3965a05c819a42294aa59296464b0963e047a68649341e702a963a914819a4ee81e656281ee5958a4694b965a24894aa59141ef02a81e6562963a914819a4ee84f631a94ba6569076596915258f41e702a93ba914819a31a94ba58e926a0ce94f2297a462925864a59587aa58f41d31da8cb5071c572886a89d053c29279282f276d412702a864a07180aa05383060d68656193864a8b19402049a78d053c656193864a8a48306039814e181822e8f8412702a84de192951e0c1812607480e60d6852265041d302a82f62408c4e8fc80221579229049c1d20398125074c0aa19281c78b19941049c0aa240802279240f702a836e0dd80f500ec03a05840ab48f80aa04986ca8e58127398812619986f1049c1260bf8e5e06086ce246412704986661bc923e9ac82f211a847211d830221888521bb8d6e62998d66d49b2a64f9aca1f49a11058c1c604ac12a0589f5104ac12a7e141c7815812a82641b306082fd06be9963e6417f139a1c5058c43e00041270498301053d76a05b95cd04bdd3211295c104ac446526412748f80fb1d380f703e80f61ae885235298a629d411b1a38639043d51253c885e21486e103ec6ba9de409f3a1809d03dc6ba47640eb0d38101009c15e0588025036ca7618e89ca9d640af217885228540a316885ae158409f59b8ea1018c022476403b745912202d80ae1d5a93a0288302a66a70a47e80860368b4e15b862e00e8d021318d62027403b74591229c2808e01887e200e850e05c842601640db4488c1639780da1288c921238635036c0a24488c16745a70a02180b602b8376a4e8d56036856218b84c635884ea29d40db3978da6745912202880b635580da02ba99a47e8756a4e830203a805a3a0a1d224c81d263885c503ac5ca2308e5e35d9d16448a70a02182f6a4e806a2518a76227889613183a61a38a5647ca36636f925243383465b640db745a93a24b806a17140b702b9d164488c160dd80a23498062a6691fa02d8bd249740b7143804a0974063018a10902bd122305837602b8b8a49740af44884961269d160288d56a66832e13280a274591221268d56a6684963308c2a02ba0768239f1682780da7068b3a01ca46a2da80b5036d1221269d16a4e8cc230aa0768239aaa7c5a09e2ce80720d08b6a70683ea02dc79a9f240af10d9f666f19f7a7e2812e76140a37458852a4e809f29d806b0fe9af9018c30e821405b28c8c6a0168ec201a405b398a37a31a81963a0a45230e805a040817250f94564ed91f6093806224c814e89081425248e5e2a0871617b8d7689481fe15a8731018ce8205c93b6093a37a50fa452515946a8d981421c587a64f7405b3a098d23268bfe00893f9007e86281183ae7d040071a58585000c0060008062001805a1aa8c6a000801e848806b3b88479016c0023308006007805a0968392848405b0168003000a11a01a848a81280062a9801e1b988c68488ede19c40935248ad24ed406b00186e60018aa6007800284688c601a863a11d8672812406b02b8005018cec2848405b0008c9a8464007016a12203a86d6837833617ca0b600780fa065800681286aa01891da47a82f20229dce0a49c42a6a84ae843837a7f184ba1c08ce696c8132964a0fe247a8c9018c01e016a12203a86d683785f282d800681286aa000a11a129849a7689fc60ef8582a3f8fc640893d21978002846805a1299da284880ea1b5a0de001a04a1aa85f282d849a7f183be160a8fe3f1900e05b85f9016c0028469aea6bba1ce1aea04a178920e000a11a3248732399401f01681b28128002846a122345801e483405b06ca04a83f81ca06f81ce74d9da2710805a31a9949016c1b281284e6000a11a06ca04a83f81be76881ce7109e7e12d80b6016873e017c4a6476405b82d81b2812a0fe79f81ca74d82f284881be76885e20739c4214a80b600780028469aea6bba0de1ad805a342a10e0fc8c9ea3c870e93b84a612c87764769fc61608b728928fce4368bca15280f5016c83a22a8a75007c1b281285e2000a11a03e84e6)))) (q (q (q (ReplayFast.packedGroup 6 0x7f913a5dd417f02a95d20098012036977e501976e29f899643890ea409914a05e8672a9c8b0203889aa73340db92d80aa009918a0b3402793980aa036976e00995d231a95020489781036c17e1ff89222a58a7603689ca498a4f905fc0aa00995d2501a4525df92d2038834e05f978613986e63ab8c2a3148c4259b8e923a78c5a4b2417f02a8026574a4525df9406038834e31b817e31b84e687182fa266913e0c48cee1928c2a116845618e86faa5084767d2417f052817d009e46202a8e825df94064b494f2297864a5448086052833a5e0822236d978637080265db911a0c08f3a0c785ba25289e686d84e630c8c5a22f430305a973a76480e1009c0aa4b48025082c6923ab86e684d8b4e08242970c08012119a17690c82950c0ce6e09c87fa63282660048a7a27da16a43782da08b8f9690c9192580a34e5c442db269818e0b6426702a8e6e37e82663308ef2004830e0c6816e8a483010c6ccc22828dfa4e68af613d91be43a914a3988c2a2ec8cf5099c30239b82661fe430f85d830302a8dfa39b80120c0835a0998ef21ef830e470819609d8e620be89123029ea50c3c0aa39b8dfa0998ef266880122bd9ea68ba89550c0c0aa37e8e6e00483023308ef20c342db05a82d90c3c30e932816aa2a933a038430f282830e06594e213d85d6234430f28285ee0c3831713888d10c3cdc24f9a15a439908642a430337e830602a8e6e0998ef257f82660048a0a39b87fa397827635d943617ba692460871a8bc8652622819aa2a8c2d0b6c61a038429757d81425c188328b0829509cc26690fa4b609842670048dfa90f8272099a17654e85ee8af84665c5980e09584fe92f426790f8dfa09ca1768af826617585ee53842670048dfa90f82720b684668af8aa228282665c1a16a439802219d9086137823a9a482fe35d808e399929a51094ca171426728282650b6d43e0b6a17606542db0b686528af93e50b6c5ee6a986c213493c1063c9a633c9b46063968909cc0aa09880120b6939a0b3835a00882723978e668fca37e1378d2e41b932257da066820897208b9db909cca0a35d8272460a2f285aa44657d4273a9382710b7c55e51342db098801205b82cf0af82fa0bd8086008a70a44d42bf0bd8c4e8fc855e176427390c95b5098c0126098262580943a4bc80e209c90de8e082b390c971109ce16a265980a2e997e5098c2628afa1765c4826b1749535098d826004a2be119a1765c492420999439004c0aa5de827257e82625c2864e004952e09a981650c861253a426302a977a09c95fa8bd826109cc2724c282ab00d82934168caa410427309ca2be5c2427360680aa5de801254b9b3214194321378191004c0aa09a98165de930a85d95fa098801232a97dd09ac0aa5de826a09895fa606a17654b94326cc84de14181924de9709064c6521748256064426309c952e606943213796520984273606827260580125f79432137968613b85ea04ea12e3e1427308b981a09c94325c288865a1427b1958f6909ad30a077426390c9709086c4de1389435062c0aa14040e303897f2062a4e65fe418b02a80e25fc8c6a549818a57c824e5dc85ee50a930600497d691497f613d919625a97fd062c0aa03897f231a95265dc85ee50a93063a094f25448a5e5fd81fe192991240ca3160a7a34a5c040e303884665fb40e302a942a5dc826a549821a5fe8a0a09895f22a19306256a16a43790e6421a31609e9702a93971e0c28f0e26b882a35d8d7e03897fea00891213d818909ec2628af95f109ac26285d95f1086c26257c930609a9526269821a6d1426b02a942a263977249b826257ca5125ff937a5c085d2099c4de2344263098952609a97fe0b9826509ac0aa0989526093977290f97f629197fa05b85ee50a82f607f8875098c26a5ff826231e97f909ae2c2427925249ba34e099e4325c042634c181dd096c5d2234420f0988a0e1749275078cd2234981e107ce0426ff879280f407f01d807e46c41ef0079f960f79ebd079e0560709d3d078e0f6712879284241c702a819a244814613c81c617a8bae6228a0a0d5921627e90e643a864a36f8c2a421914a431955e35d8c5a2338e69071c466066891205184f25d392ba85a90e243d90ea3f68f6245281c607981ee5da864a18e83fe32a972a055a1f230c81e20fa8461071c0aa119974e85a90e240990de29e92ba066891205184f225881c64a8973e07c976a3bc970e2688c5a8b08f9605a972a05290460b641f31a480aa051819a13c84665d392ba071896285a90f63d8891202a863a140a2c23e5814a4b992f607841c702a896208b85ca19286ae04985024b8a6661cc81c507bc19a24486c24a88c3e40d903a5cf97123d7914a8bc845e45d9729079c65607941d73a9a94d051d3ba05181d62919659075c1ee075868e56241d702a963a075964e05192f2591a4b6263819a5928a7a85a970e43790e231689a2409816a38082da953964107bc0aa07b86ba58e84de075964e) (ReplayFast.packedGroup 6 0x2a90a5091c0aa59a423f02a86b908ac0aa0d6422302a941d087c0aa599421b02a8ef1083c0aa18a41df00892122d28172008804aa6e91e905cc0aa24c81de3488cfa9c5805a01292c20028d2a634a45294b8ac628d8e5e20b81820bf92824cc88f6478817254180ee396839e6ec840e6fb41df3b580229ba41db12381f9071c1c6886802263c91b214f8fe902dcd2202d41c702a886207181d61ae8b75075c95e10a9015071c84e05fca7605ec0aa575412300f894d043c0aa1ac40e31f88009036cd4e3958d55009c8faa37a87a1ce401364d8d2e1f5400b043800a09c8025002c10e00480da0029822048981e05e95fe05f80e60388ea6668417f0368122607800a6088a9e07540e3036800a608812260780e22a78ea63fe40e302a80da50d810e004817a57f800a60881226078dd60d680e608c92525a09732038417b0368122607800a9449821048c0da00298224c38caa04880da0029822043801225088f205e905a57f816e662417b04880da002982205e904257f417b036800a6088a9e043801205b817a85482f9048c0da00298220488ba22a78a76203817a00d95fd05ec10e004816e05dc2f618582f9048c0da002817a608410f02a80da002810e6088e1a2918db609d981e57f817603881225f88ba205ec9ce5af4177009810e036800a6088e1a09d8db657f8a4660785ee50d821a05d817a71887ad05ec10e0368026002982236d95fe1938229043c00a009a45220f97ea043a1de890833a038960650f8fc2193a4325c5410f02aa452002883e5fa8c6a54e9826048800a3a09605036c10e19080d9043c17a04380da009817e386801285d823257d8a4658085d63718286564417f0368a4605e810e03681c6076949e082817a095810e05f9399076c2aa03641c700985d609a417b90c810e56d80da00d928e0a4410f90c817a4f9817a009810e1df943a29180d9064c4e2083410f043801105ec306036802613d8192071864e05e80123868a4654d94ee1a1902a88490526af861e038417b00981c619392a203896e206480da5cc817a911980a85a8a7a9aa90e229990268b0aa725f941c70648026036a43233094e24a38e1a00481de07141930098306093810e004930290c928e0368026077817e17b9711043c0da1908209036c00a50f800a009810e036960690c971619384e2004820e54e8cc21cd96e21729826369a9168b08f9608b8572019a889043c026002a4325c580da581864e1388c6a54ea4e6609861253b40db0028026138a4325c58192004a4626098dc60028c6a54ea4626098a1a4c494f2297864a54480860ce8aa20099126036810e97a4193002a4325c5802685d953a50f85d2095922e5a4417f00480aa0a2a9f621d417b5cc9535051cf9602a8389002c00a8a49a9605f952a05e949e05180129d78a7a8d392cd051d49e009814609d800a2a9a26a1a1827e06594aa038417f0098192138817a00281da89aa43205f41db0098192138817a00282f607f9a960048a0e90c825a56d97064a4928a195824e2ba8c8664a8a7a85a913a5c3829a469a24643790e23178c6639d82ea0bb89a22f38dca094823d064c17a051800a0bd81fe00995fe09e981e89aa43200482e6066417b00282f60be808619d41470518025002c026002814705c8271002c026086a43202a819205e835a009817a004800a0768a0e0968cc24f9891219d823a8f585be051417b9398179076c17a06494e2939802605e898e064952a004a75e23485ce53041930098c6a0a5400b009819205c833a00295fe90c9652066419305e8026004829626382726018276280825a90c819905ec026076826605c8c6a0ce821a05e819247792cd05ec026076826605c833a086a43205e41db02a8e6e00981da05c833a31a981e19c960254d96520ac41db0098e6e098400b05c8009064c026527960231a826505fc17a58096525c4417b009995a45f95b5055c50606440db17b90b9009c0aa00984665dd402702a817a5e08da602a817a5e08026004a16a439a31643781565e180da4b48e5e3b2977e0b69502501817e5b7830a597417f8af80d905ec0aa009801285a90e68c580da05ea17654094069c3965d05ec0aa03681fe05e976e8f5867505ec0aa03681fe0098e3a6d19502004a16a439908643890268af96de85e8d7625c8531055c0aa05580da4b482f60ca82f9055c0aa4b481560779781055c0aa05580da009817a25480e20048ffe0cc950294390de9098aa24b4817e5b786a2076869e05a8c5a2ad888a5db87f229d896619f8cb258a417f02a802600480da0cc950294390e68c590862a8a17a0a78d7607f8e660bf886e171a2fe3929b2105ec036036415746680db036a43e05f80aa0098012501976e26590e24098a7e255977e03695d205e8156a9c80e208787f253f417f02a80260048ffe0368a9e57492d20398ff60bd8d7607f913a5dd895e0918dae3658802817929d036c0aa574802600480da3ff817e0398ff60bd890235d8da2)) (q (ReplayFast.packedGroup 6 0x939a916369802608a822e3e5862242f402708f811a0168036a4597520168036a458c168af83329088eca9398da605e80c22bf8c562d480de29d86761a384069f6801608e81a20bf857209a83aa65884c61428c5a4f493d600993c5037c05a00d898e050a4223b28da614f82f203740c30168036a45898e050a4223b28da6030853e0bc874a037c26a51040c305e81ea1d682fd02cc48211c98f1024c79a002405b02c8c6a0658dfa632820a04085ee2a9805a0ce8a96039800a28b80de3978e662b080923108c5290c810e0c988063fa82fe20687661f780620308b820b2410f632820a2a9805a23181021388c6a08f820e698409323181021388dfa02440df37e98ca02c820a2a9805a23181021388c6a065833a0378093024995a45fa4324e440df35d80b2039800a28b8dfa632820a2a9805a23181021388c6a06585ee286833a2a589360438e1242e91821928f8a18da2c6153854219a8fba037823e9249a6228940e7039810f63280b2082a4329d240e763280b20828aa601688c62ea8102138833a0438c6a06585ee286a35246091863e2903e1b0864a95aa2c618d814219a895a417995e3ee878607fa94a0bf8c2a0398e65043ca8e2a493b5039cbaa1dd854a150a61e039a94a30a8e622b08f19039c7921e19aba41740b3049833206580b2055800a040a2be9d2810e52193f6039a2be002810e4fd86520958466050895a17b8a1a04e814a35da69294e96ba45ba39e8aaa38e165a29e3298e7d052e2be4fd865211981420028aa2399a3f24a6906e51287161a3811a10194ca6c185dd043c466050895a17b8a1a2a1a33229ea16a43790e24399026421a31661c8e1651e8d76043819a516a3f207f814a4fa40b3065815605a816e065815604085ee2a88dfa3978e6608684668af80b252193f6194868e0468676101a1a61848f5a17786be1b0843667240b30508c2a040877605ca1c202c41738af93ea19da1a608e93ee5eb82fd05bc15637e816e397a3f2086416f065815605ac77635d810217b8a1a119a2be050a74a384916e460a39e8aaa2f23e2a16a52193f61948e7e8aca53a5ae89de081888d02cc2563718a8617b8a1a0509252256a16a92f983643790e6014a39e20a908616480b25c790f20f48b95055d8ca0aa412737e98ca08a829205593aa491a44608b923605089fe049800a09b86064f4990a4fd94ee4779032521908690fa27204e41270558dfa49193aa08a82926328caa911814227f8dfa521812605ba43205a85d64fd416f08ba3d68fc871e36c945e1d481ba4fd8386226416b284a0ce04e415708a815637e8292911814285a90e6421816e282938e17a816a35d92069a493ae90f93b505ac16e4e3a4460508a7a3e5822e6328e5e39991caa65874a4e4857235ca5420b093ae34ba3725c6415705b8dfa08a8292002a446050938e85a85ea2ed90e642192ae38392024e4414b23b8df21c58d7614c410f2568a0e2a1879a1e2879e10c823688f40e76cc84e2055403700d80e652491ee08240e700d8c6a065805a04391ee08884e290c93fe59482824ec4037088928600d948a520a43e11994920508a7a27d814a065a1768a4822e3e593b2039a34e4ff851a22692e618f414b520822200d846605089f6522a43e524828a09693fe8af851a08a863e0afa0d900dd48247b8222330816a2a7814a0658a0e13881724ff85d2119814285a90e643da31640fa2b21b081fe192864e0bf92e299993b21cc905a00d85c63994173330a2f605a414b5208cc206290e2409816a088a17608ca2928bd8f964ec814203993fe0528a7a27d945205c88faa9b418b281a16a064416b06281961b49482524818a06591ee522816a519818e4ec8a7a27da34e3e3416b07793b22698a2a05a8b6e05041df31b88e20888656486970e0b890de064c142002873a1cb9451062d492086948252282220a28192062946623881de943816a437a4ca41893b1062c21a0a281925248222062824e195829e4ec424f0a2821a06282620649482283948a088a8aa4ec824e1e042635229482524816a0779466086828a0648222098827e7a484867ab4263086819208886ae09f82610a7c16a520948a90d94920a781df238861a077429f0689465064d3fe06482ce06582221749482283948a0c582a252441931a3864a06582224ff948252281924ec418b52294820a7818a0ac93fe0b6868e4ec88321a494910b6c196088948228382ce00d831652442cf088822a4ec864e7a442b308886828f9822a4ec9e92195a436524429f23888fa24194660a79451077d0de943418b088819617493fe077869a088822a0629ead0a7e1ae00241df8f9822a7a486ae7a241732998a4a949a171043caa62318a46522406328b87d9012c04a01840eb31a810d018c1de05c806102ac0aa03a429b02a842d0a5c0aa1fd429302a85c10a3c0aa0a3428702a870d040c0aa040427f02a94b509ec0aa258427302a8d8909ac0aa483426702a8e8d098c0aa8724253) (ReplayFast.packedGroup 6 0x2059dca84084961279fbe6208fbe4128a2683986361ca854a8414083011802600781ce62f98c2156803ea6f8a7621380c1011c026011860e007a04207c9bfe242808203b81c609d8c6a04e4047139890e8104037053a021007c0260078046013884200d808e05f4047011804f1be91b1011c02600d808e108801e013a77a63c8045013c02600d804e023da6a0709905013c0262d5808e4c7975600d804e007408f009801e00da88e013cd2e0794037108801e6ff98be6309b6200d84160009bee87880473588a75004c01209a403f000855a10692e66fb4013030801262f98c27128d2e156808a5cb401313580c206d804e0048d2e000843e106804600f9282056403f24e849600f8009011dd967678626760879a4b9893a0024033009a056712803a06d928276940232179a5a95b4013008801234b8d4600c804601bc8465768b7629d40470048d4600c802234b91da00095da0d8855a2dd832e102853a440800a046879a10fa03d00cc01200ca4522b0893e00287966e49e7a1e69e7100cc0220048d4600c885a24e800a011805f6ff810e81140470048d160088032216893a00280e603788462058d2e330804662f98c229d40470008c026208fbe43f80466b99ae229d40472c68c3500fe0061e69ffd00cc022022801234b80023458d4633092e600f877600c80465779f95011c046811a04e2c68d85011c41a00981b696c9d8900fc00a1e5894603780e621e8c0201b80336ff841a6fb40230048d2e351800200c800a00d80263518d2e000812e1e6803e070802274a403f008a03d00cc00204b8b1a330877600980322dc8bc24428f1243c80376ff844a6d840336f49f960709cdd008e21a46c401300880c2009860e007808e04c80120d9836e2d88d4e00c87960268a221fa91fe279876608981fa5ba8d6a322403307180c1004c022009860e00780120178d4d007c01e1448c81007dbfe70e81ca6d840172af9699004c14a0048d220058b3e08f801e00bda6a0c9401f0048d2209a401708f80262a88a962a79a6e696822a1fe84f2033401308fa99600980122a58a9a6719a6e6b983de09a84de34b824608788e66b74013005823e0078032004802e00d826a69a98d500dc23ea65a99a8009fda8019ee20f783cd00bc85ea6680963be401300c801e052801200d885e00b894e2708a3e28e803e08a403708f80a2009403305282f208f80265448abe2b08032004860e136a26200a824100ccc6a92c811e1d98062aa680c9007c01e34b823e00980e2011860d007c14a0bca99600782c2683402b272895e1d287d9007c076775a74d005c14a08fa9960ff802a01d801626d89ba2af82c6652a4b2775811e08a803228e87ce161a74e09980fa8758035005c02a08f80160ff801ea17aa3a00a801e0478c6a21b800a08f8c0a09a8101007c02a08fa9960ff801e2178d2e6968d4a3be401f05282f2007875eaa687da032c8623958741007c23ea65801600780ca033802a01d83fe00980d621887da3529332278833e31a8111035c23ea65801600780ca033802a0358c6a92c9dd61d980622c78035035e9960ff8299033c0262a58a9a0cf9add032c23ea6580ca671840e69b40cb03287da65489ca17140cb00a814a0bc886205b8bed00ac14a004823e00a80c900fc03e08640cb004802600b80a318380c2011c132218808e059402f0bc885e34b8ac205ca5dd005c14a0bc823e0119a6e69a80a2004802e005a7be218817100bc01200ac9c22af8a3a28f8a2208a874a030885e34b8122086401705280123578372032801600a802e1d991fe1f989ee34b8ac22d4966e5cd8219032cb92052801208f8d5e0dc82f295480ca035833a932869aa2a8132033885e34b894d033c0c21368862023874a2d480ce1238b0d035c02608aa2622b0a8f218340cb0bc8151028e99605282f22aa9a0d011c1560ff823ea65933205283fe01180be92c83320b18076a7982f2a65802606f80a2218815e5be840e0699d81028c0be92c8c6a01da9e608fa99603287da1d780d6092a8f233f80a213040cb9118bed011c37205282f2009801205a88c207380fe03098be63081320328862023804505ac14a004823ea65816a4cc40471de874a2d48d5e01189e61d881da2c3416b0bc885e05a81731d2816f3958b0d05ac85e34b8ac22539a5a08fa1427dc89b628f821a29d822a50b889e3ad4013002886e00480c2217911d052c23e0099e4a0529b92100815734b8269052c23e06181ae4fc414308380d60ae8d660ab412704981423939bfd050c3ee0f59bb1049dc227c683da808411b15683621e69f39043c79a80f401f00781ee7f040e300480e1040e042811878e80f40130788011039dc4683c879a84440df6f49fba1e69fc1030c7e21f58009016c792002403720d8a75009c0260bd8036016854e637405b00d80260bd81820b7403700982f60be80863978e6600d8c4e34ca70a1b7854618f403700982fa39982f605e859a09a823e65a40270168036))) (q (q (ReplayFast.packedGroup 6 0x28be60748a761b8806a24380aa23784de510985901ada8210d99d5005c06600e8862217805a0078a96969801627298d5019d23e08f8019016ce62007803a0038e5e2d380ae1ba401f00e923e003823e007816201aa93a3978b4e0c9401f00e923e003823e007805a019881603d8c522178862214805205e96a20c98b8a2df826a66d90822989a8267f87a26a640671ba8b3e2d48052253a1427dc807d016c06600e401f48f823e2dd91da576809600e923e08f91da04d95da2dd8e66003805a29d8d820148846149a1427dc89c2499801d016c2524b88692224863500ed23e003823e46ca77a305805a3158b3e2d4805200ea1427dc894e745807f27096be086403b08f923e46ca77a305800e0168c562cf8b52014803a2b082f9016c23e48f91b2016804f210804d01bcac245e405b08f923e46c8c529de800e000802616d81aa129849e0b4805a212805201b803a09c821a1378e3219186ae3f5935101bc23e48f91b2016884a014a77a00981aa04f806e31498f214f800e94b802e0be94f22af80c602c87ba84f406f1ff805b48f823e013d8f214f8a7500ec23e5e5400f003927e00e400f08f800e006403b003803708f804d003c23e313975200d803a3488d2e016800e967a7760bf405b08fa9f221b805100dc17a907804a00d94de31aa4e690c85c603a820e09e98b900dced6397823e06c400f00080261f8800e13784420a58035003c7e2002805a01b800e702406f1e3879e701405b1f8805a00240531f8800a000806e014807e1e49c0e10d9bbd01fd1e681a406f1f8800a000806e01f879e463800d01fcd7a000406f1e3879a162403301b80321479d0101bdd2a7ce843a80f405f01e849202f863607d96cd016e07a703879281a40576398d4a85440537da843681e40470ad807a1c28229004c17a1d98806004403f2be8afe2c1875e875a5d28628cba2d48b4eaa6806228e828d00ddd426d99d4e1f8809100cc4421139efd00bc1b2397402336397360e6401f0868161006c17a47691b22dd8e663698d9a36c8e62008855a000801a1788a761028d821cc92e20868c8a007803200b836100cc5e234e8986016819d00bcb9e1e680da00288461048d628fd4023006807e008867608a944d008cb7647691b205ea99a01f801a00985e285da29248d822e04282c2226a85ea79800a1588a7618ba57e1ff9f56131819e242890e237828641f8f7e61b401b513817a47691b22dd85e20bc840a3998e623698a2690a873200b8abe2b087ee1dc819ea29802202ea7660d88062006402f05e91da46c81362dd944e178881a31a8e663988da6289a42a2af8ac21fba8a692c8023067855a1e4a492002401fa298446a2984367d8401b1e38009004c81a0bf400f819879a81e400308f801e000836600380c20008b3e0098012000801e008801a69b802d008c00200798be6308325006c1ce6b79ada0c940130098002348a05684281ce712400f0098002007885e00c8036004a03e003801e00080368119ef66ff82d621780663158b4e814801a059808632b9db5006c0020079a6a006802100dc85e2cf8d261ba4033000801e217808a2d5816605e80323498c56107a15100cc002007817a217808a05980260049a6a854400f34b8031000c03600f801e000817a003a9be017800a022865900fe21a00040370078002a6f80460098012045885a0cb862606d803d003c002009801e69a81d6a6f8011000c0460098002007855a476832e00384e6135843e06d80125139d82129881230084967af80a631c8e6e04a8d3a2b08251003c01e476855a5768b760118026178805201b8b8a00d800e04980f212580d200283a29da87b238785aa023814237d8caa6284037014806e01187ca3998b8a2d08e2a2fc400f2dd95da476805200d9db601b855a7bd805600780460cb80260208fae3db8e66026a01e85780ee00287b2003409b2e28892025cc2229d403700780260bc84960e8400f0009ef62cb805680f95da2dd9db60208fae3ec8f6e41587220038816628808d003c0027bd8b2e015888200d800e0f8408f169a965020c0022609ef501bc002476801e014849a81380460cb9ef62cb855a015805e0d882d69f18711014c01e01191da0cb8052002805e1569f9608495da2dd806e021972d01bc02600280ee76d9ef601591da000a1e63e98fae3c48f6e085a15ea27a01e2d08d6a14b857a81340531569f9602982120009ef62cb80560078046476832e80f81361dd8052059808676d806e2fe8726114a1e60f88fa63ec88823c48fd23cd8542041a01e08085162b9839501bc0027bd8b2e015aa29014c01e01b80470078026183804602082f2000808e15691da07384a676d9ef681384960148b2e0849f9667b8579023c01ea6fa21a03040836e481ce79240470118776007802618380028109c3a06784d6106a002129a1021259fbe6208fce4368712a6fa0f9011c01e009860e000800a011841a0209ade6b69c3a0679e7680092820bc84a6) (ReplayFast.packedGroup 4 0x1d8802100ac85609281a200f401f08f800e005a77a10198f214f8c4e00780261a394ca177401f3b5804a0974017003823e0058d2e7454017003823e9de84065488002005801e25380261a381a2161807a0bf40270038145007c00e08fa77a30580163158b4e01b8e5d005c00e08f804d001c23e00380022cfa9aa14f98f29de8c160018d268788c55001c23e000a9aa02d800e08f8002a6aa77a30582fa0bf807a06082b62cf8c5614f952200b84060178ba200584a60a98eae0018229005c002a84823e000a9aa9de83a6131862e1a3822a94b820e159400f000802608f800e0dda99a3058c5221788622148016a6a801e298817a5a88a762e28b7e48e99fe64999b61319a9a0e980722ce862e65a9a5e0bc994e8db8ebe0ec9aa248782c238b820d007c002003a99a3138269005c002003a99a313826a000800ea66885248c8862217823e05f802a0058009003c00ea6580f9005da7a6a0878e413400f0008076059823ea658055000c23e003923e00e801e016806600086ea2cf8b520148ac244d801e016823e48f803a019800e00086ea2cf8b520148ac204d8175000c05a0198e560078eae3b38a9600e923e0038002009823e217886221480526ad8016)) (q (ReplayFast.packedGroup 2 0x55b4013003823e548802200585b60019cca14f817e21280321e3800a0048061008c01e08f800e00585b69de8406305952200080267459b321a3802a3148022086809e010853601182fd008c016003823e16d801e009802a0019cca14f98f29de8fea00c878e0028c52305952228e87da) (ReplayFast.packedGroup 1 0x1800200d400708f800249f8019000c00255e800608f800e14f98f29de9cca305801616d801e00880123158b522d380326ad878e002892a))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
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
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  intro h16 h22 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u94 := (R u93 (R u90 (R u78 (zu 29 1 [28,25,13] (by decide)) 78) 90) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33964 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 4 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R (R Z1068 u23 23) u29 29),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨bk109.1.1.2.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z164,(zb 48 4 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z164⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(zp true [11,31,35] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2065,(zp false [5,23] [46] 0 1 (by decide)),Z2065,Z2065⟩,⟨Z2869,(zp false [5,23,33] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z463,(zp true [11,26] [16] 1 0 (by decide)),Z463,Z463⟩,⟨(R u90 Z1440 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3056,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3056,Z3056⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [31,62] [32] 0 1 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [26,35,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3320,(zp false [17,23,39] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 11 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨(R u22 Z1109 22),(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1972,(zp true [37,41,59] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u126 Z2768 126),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 55 1 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.1.1⟩,⟨(R u90 Z1337 90),(zp true [11,37,41] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2096,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z2096,Z2096⟩,⟨Z2885,(zp false [5,33,39] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [14,31] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R u93 (R Z1518 u77 77) 93) u125 125)⟩,⟨bk107.2.2.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3102,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3102,Z3102⟩⟩,⟨⟨Z810,(zp true [41,59] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1780,(zp true [26,38,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3373,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 37 0 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u87 Z1181 87),(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,(zp true [41,47,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2813 u23 23),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z324 u23 23),(zb 59 4 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1365,(zp true [11,55,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2201,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,31] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 (R u87 Z1609 87) 93),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨bk45.2.1.2.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3237,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1843,(zp true [31,35,59] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk113.2.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3434,(zp false [17,53,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 3 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1198 87),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2049,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2049,Z2049⟩,⟨Z2840,(zp false [5,17,33] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z365,(R (zp true [7,31] [16] 0 0 (by decide)) u72 72),Z365,Z365⟩,⟨Z1411,(zp true [14,26,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.1.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,23,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z608,(zp true [26,62] [16] 0 0 (by decide)),Z608,Z608⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2481,(zp false [27,51] [46] 0 1 (by decide)),Z2481,Z2481⟩,⟨Z3298,(zp false [17,18,30] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨Z995,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),Z995,Z995⟩,⟨Z1876,(zp true [31,47,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2651,(zp false [3,17,53] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3501,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 29 0 (by decide)),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u22 Z1097 22),(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1939,(zp true [35,47,55] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(zb 51 2 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1278 u26 26),(zp true [11,31,47] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2069,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z2069,Z2069⟩,⟨Z2873,(zp false [5,23,57] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [11,31] [32] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1446,(zp true [14,37,62] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3075 u64 64),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [35,62] [16] 1 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(zp true [26,35,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(zp false [30,53] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(zp false [17,23,57] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 3 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1113 22),(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1979,(zp true [37,55,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R u126 Z2777 126),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z260,(zb 55 4 (by decide)),Z260,Z260⟩,⟨(R u90 Z1347 90),(zp true [11,38,41] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u72 72),(zp false [9,23] [46] 0 1 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2890,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z2890,Z2890⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1579,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z819 78),(zp true [47,62] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,41,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3388,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 4 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1185 87),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2022,(zp true [47,55,59] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),(m.conC 7 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1384,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1384,Z1384⟩,⟨(R Z2206 u110 110),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u90 Z2976 90),(zp false [6,23,39] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z579,(zp true [26,35] [32] 0 0 (by decide)),Z579,Z579⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [23,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3258 u125 125),(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z958 u23 23),(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1850,(zp true [31,37,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3460,(zp false [18,23,27] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 3 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1212 22),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2053,(zp false [3,39] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨Z2847,(zp false [5,17,57] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1419,(zp true [14,31,35] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.1.1,(zp false [17,33] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z612,(zp true [31,35] [16] 1 0 (by decide)),Z612,Z612⟩,⟨Z1660,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1660,Z1660⟩,⟨(R Z2485 u110 110),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u126 Z3303 126),(zp false [17,18,53] [] 0 0 (by decide)),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z999,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),Z999,Z999⟩,⟨Z1882,(zp true [31,59,62] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2660,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2660,Z2660⟩,⟨Z3519,(zp false [18,51,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 30 3 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R u22 Z1101 22),(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1959,(zp true [35,55,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(zb 53 1 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1284 90),(zp true [11,35,37] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2077,(zp false [6,20] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2877,(zp false [5,27,53] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [11,38] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1455 90),(zp true [14,41,59] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3089,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3089,Z3089⟩⟩,⟨⟨(R Z773 u77 77),(zp true [37,62] [16] 1 0 (by decide)),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1754,(zp true [26,37,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3333,(zp false [17,27,33] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 34 1 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨(R u22 Z1118 22),(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1988,(zp true [38,41,62] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2790,(zp false [3,39,53] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z291 78),(zb 57 3 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [11,41,47] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1599 93),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk45.1.2.1.2.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u72 72) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,55,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3399,(zp false [17,33,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 2 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1189 87),(zp true [11,14,37] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2032,Z2032⟩,⟨Z2827,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z346 87),(zb 62 3 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1391,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨bk43.2.1.1.1.2.1,(R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u126 Z2984 126),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [26,41] [16] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1617,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [23,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R Z3263 u125 125),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,(zp true [31,38,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2633,(zp false [3,17,18] [] 0 0 (by decide)),Z2633,Z2633⟩,⟨Z3467,(zp false [18,23,53] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,(zb 47 1 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z146⟩,⟨(R u22 Z1216 22),(zp true [11,26,35] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2057,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z2057,Z2057⟩,⟨Z2856,(zp false [5,20,23] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1423,(zp true [14,31,55] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z616,(zp true [31,47] [32] 0 1 (by decide)),Z616,Z616⟩,⟨Z1670,(zp true [26,31,37] [] 0 0 (by decide)),Z1670,Z1670⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3307,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3307,Z3307⟩⟩,⟨⟨Z1003,(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),Z1003,Z1003⟩,⟨Z1886,(zp true [35,37,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2671,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2671,Z2671⟩,⟨Z3547,(zp false [20,23,51] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 31 2 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1966,(zp true [37,38,55] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u22 Z2750 22),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 54 2 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.1.2⟩,⟨(R u93 Z1293 93),(zp true [11,35,55] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(zp false [6,30] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨Z2881,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(zp true [14,55,59] [] 0 0 (by decide)),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨bk107.2.1.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3096,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z804 78),(zp true [38,59] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1771,(zp true [26,38,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.2,(zp false [39,51] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3353,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 2 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1177 87),(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1994 u110 110),(zp true [38,55,62] [] 0 0 (by decide)),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2809 u23 23),(zp false [5,6,23] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z305,(zb 59 1 (by decide)),Z305,Z305⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [11,47,55] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2175,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨(R Z2942 u125 125),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u87 Z1603 87),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,30] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3232 u64 64),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.2.1.1.1,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3418,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 39 4 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1193 87),(zp true [11,14,59] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,(zp false [3,23] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u87 Z2831 87),(zp false [5,17,23] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z357,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),Z357,Z357⟩,⟨Z1401,(zp true [14,26,31] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u43 Z2225 43),(zp false [17,20] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z599,(zp true [26,55] [16] 1 0 (by decide)),Z599,Z599⟩,⟨Z1627,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1627,Z1627⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 Z3294 126),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z991,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z991,Z991⟩,⟨Z1869,(zp true [31,41,55] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2647,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2647,Z2647⟩,⟨Z3495,(zp false [18,27,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,(m.conC 10 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z160⟩,⟨Z1220,(zp true [11,26,47] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2061,(zp false [5,17] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨(R Z2865 u64 64),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1433,(zp true [14,35,38] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨Z2242,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z2242,Z2242⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z708 78),(zp true [31,55] [32] 0 1 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1674 u94 94),(zp true [26,31,55] [] 0 0 (by decide)),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3315,(zp false [17,23,27] [] 0 0 (by decide)),Z3315,Z3315⟩⟩,⟨⟨Z1007,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1007,Z1007⟩,⟨Z1890,(zp true [35,38,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2678 u84 84),(zp false [3,20,39] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3559,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 27 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨bk109.1.1.2.1.2,(zp true [35,41,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z165,(zb 48 5 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z165⟩,⟨Z1254,(zp true [11,31,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2066,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2066,Z2066⟩,⟨Z2870,(zp false [5,23,39] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z474,(zp true [11,26] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R u90 Z1442 90),(zp true [14,35,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,27] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3067,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨Z724,(zp true [35,38] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,35,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.1,(zp false [30,33] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3321,(zp false [17,23,51] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨(R u22 Z1110 22),(R (zp true [7,37,41] [] 0 0 (by decide)) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1973,(zp true [37,41,62] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u126 Z2771 126),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 55 2 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.1⟩,⟨(R u90 Z1341 90),(zp true [11,37,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2097 u72 72),(zp false [9,17] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2886,(zp false [5,33,53] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u90 Z505 90),(zp true [14,35] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62)⟩,⟨bk45.1.2.2.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3103,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z3103,Z3103⟩⟩,⟨⟨Z813,(zp true [47,55] [16] 1 0 (by decide)),Z813,Z813⟩,⟨Z1781,(zp true [26,41,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3375,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 37 1 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.1⟩,⟨(R u87 Z1182 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,(zp true [41,55,59] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2816,(zp false [5,9,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R Z325 u23 23),(zb 59 5 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1368,(zp true [11,59,62] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨(R Z2202 u110 110),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1610 93),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [23,39] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3242,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3242,Z3242⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1844,(zp true [31,35,62] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3436,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 5 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1199 87),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2050,(zp false [3,30] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2841,(zp false [5,17,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z366,(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),Z366,Z366⟩,⟨Z1412,(zp true [14,26,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z609,(zp true [26,62] [32] 0 0 (by decide)),Z609,Z609⟩,⟨Z1656,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1656,Z1656⟩,⟨(R Z2482 u110 110),(zp false [27,54] [46] 0 1 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3299,(zp false [17,18,33] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨Z996,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),Z996,Z996⟩,⟨Z1879,(zp true [31,47,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2652,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2652,Z2652⟩,⟨Z3503,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 29 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1098 22),(R (zp true [7,31,47] [] 0 0 (by decide)) u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1943,(zp true [35,47,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.1.1,(zp false [3,23,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 51 3 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z189 u72 72)⟩,⟨(R (R Z1279 u26 26) u29 29),(zp true [11,31,55] [] 0 0 (by decide)),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2072,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2072,Z2072⟩,⟨Z2874,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,31] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1449,(zp true [14,38,47] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3077 u64 64),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [37,41] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(zp true [26,35,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2522,(zp false [30,54] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3325,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1114 22),(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1981,(zp true [37,59,62] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2783 u86 86),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u22 Z263 22),(zb 57 0 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1348 90),(zp true [11,38,47] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u72 72),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2891,(zp false [5,53,57] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1582,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1582,Z1582⟩,⟨bk45.1.2.2.1.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u126 Z3195 126),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z822,(zp true [55,59] [32] 0 1 (by decide)),Z822,Z822⟩,⟨bk43.1.1.2.2.2.1,(zp true [26,47,55] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3392,(zp false [17,30,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 5 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1186 87),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2023,(zp true [47,55,62] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2821,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),(zb 62 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z2978 126),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [26,38] [16] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1614 93),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [23,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3260 u125 125),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1851,(zp true [31,37,62] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3463,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 4 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1213 22),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2054,(zp false [3,39] [46] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2850,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1420,(zp true [14,31,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z613,(zp true [31,35] [32] 0 0 (by decide)),Z613,Z613⟩,⟨Z1661,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1661,Z1661⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u126 Z3304 126),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z1000,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),Z1000,Z1000⟩,⟨Z1883,(zp true [35,37,38] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2662,(zp false [3,18,39] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3525,(zp false [20,23,27] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 5 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1102 22),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1962,(zp true [35,59,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2731 u125 125),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 4 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.2.2.1.2.1.2⟩,⟨(R u93 (R u90 Z1286 90) 93),(zp true [11,35,38] [] 0 0 (by decide)),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2078,(zp false [6,23] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2878,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,55] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1458,(zp true [14,47,55] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3090,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3090,Z3090⟩⟩,⟨⟨(R Z774 u77 77),(zp true [37,62] [32] 0 1 (by decide)),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1755,(zp true [26,37,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3339,(zp false [17,27,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 34 4 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u22 Z1120 22),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R Z1990 u110 110),(zp true [38,47,55] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2792,(zp false [3,39,54] [] 0 0 (by decide)),Z2792,Z2792⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(zb 57 4 (by decide)),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,41,55] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [19,26] [16] 0 0 (by decide)) u84 84),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨bk45.1.2.1.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2575,(zp false [3,5,39] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3412,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 3 (by decide)),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.2.1.2.1.1⟩,⟨(R u87 Z1190 87),(zp true [11,14,38] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2035,(zp false [3,17] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨(R u87 Z2828 87),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z348 u72 72),(zb 62 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [26,41] [32] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1618 87),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2435,(zp false [23,57] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨(R u126 Z3291 126),(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,(zp true [31,38,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2639,(zp false [3,17,20] [] 0 0 (by decide)),Z2639,Z2639⟩,⟨Z3488,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,(zb 47 2 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z152⟩,⟨(R u22 Z1217 22),(zp true [11,26,37] [] 0 0 (by decide)),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2058,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2058,Z2058⟩,⟨Z2859,(zp false [5,20,27] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z406,(R (zp true [7,55] [16] 1 0 (by decide)) u72 72),Z406,Z406⟩,⟨Z1430,(zp true [14,31,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z617,(zp true [31,55] [16] 0 0 (by decide)),Z617,Z617⟩,⟨Z1671,(zp true [26,31,38] [] 0 0 (by decide)),Z1671,Z1671⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3308,(zp false [17,20,39] [] 0 0 (by decide)),Z3308,Z3308⟩⟩,⟨⟨Z1004,(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),Z1004,Z1004⟩,⟨Z1887,(zp true [35,37,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2675,(zp false [3,20,23] [] 0 0 (by decide)),Z2675,Z2675⟩,⟨Z3550,(zp false [20,23,53] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 31 3 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.1⟩,⟨(R u22 Z1106 22),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1967,(zp true [37,38,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2755 u62 62),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 3 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R u93 Z1299 93),(zp true [11,35,59] [] 0 0 (by decide)),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2086,(zp false [6,39] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2882,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u90 Z499 90),(zp true [14,26] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(zp true [14,55,62] [] 0 0 (by decide)),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3098,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z806 78),(zp true [38,62] [32] 0 1 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1772,(zp true [26,38,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3357,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 35 3 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.1.2⟩,⟨(R u87 Z1178 87),(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1995 u110 110),(zp true [38,59,62] [] 0 0 (by decide)),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2810 u23 23),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z309,(zb 59 2 (by decide)),Z309,Z309⟩,⟨Z1360,(zp true [11,47,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2176,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z2176,Z2176⟩,⟨Z2946,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1604,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1604,Z1604⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(zp false [23,30] [46] 0 1 (by decide)),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,⟨(R Z3234 u64 64),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1837,(zp true [31,35,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3420,(zp false [17,51,53] [] 0 0 (by decide)),Z3420,Z3420⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1194 87),(zp true [11,14,62] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2046,(zp false [3,23] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R u87 Z2832 87),(zp false [5,17,27] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z359,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),Z359,Z359⟩,⟨Z1407,(zp true [14,26,35] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z602,(zp true [26,55] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1630,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [27,30] [46] 0 1 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3295,(zp false [17,18,23] [] 0 0 (by decide)),Z3295,Z3295⟩⟩,⟨⟨Z992,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z992,Z992⟩,⟨Z1870,(zp true [31,41,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2648,(zp false [3,17,33] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3496,(zp false [18,27,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,(zb 47 5 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z161⟩,⟨Z1221,(zp true [11,26,55] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2062,(zp false [5,20] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R Z2866 u64 64),(zp false [5,23,27] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1434 u26 26),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3047,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(zp true [31,59] [32] 0 1 (by decide)),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨(R Z1675 u94 94),(zp true [26,31,59] [] 0 0 (by decide)),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3317,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1008,(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),Z1008,Z1008⟩,⟨bk45.1.1.2.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2679 u84 84),(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3560,(zp false [20,27,53] [] 0 0 (by decide)),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 27 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨bk109.1.1.2.2.2.2,(zp true [35,41,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z176,(zb 51 0 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z176⟩,⟨(R (R Z1275 u26 26) u29 29),(zp true [11,31,38] [] 0 0 (by decide)),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2067,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2067,Z2067⟩,⟨Z2871,(zp false [5,23,51] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [11,31] [16] 0 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),(zp true [14,37,41] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3073 u64 64),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [35,47] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,35,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3322,(zp false [17,23,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,(zb 33 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z35⟩,⟨(R u22 Z1111 22),(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1975,(zp true [37,47,55] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2772,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z247,(zb 55 3 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z247⟩,⟨(R u90 Z1342 90),(zp true [11,37,55] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u72 72),(zp false [9,20] [40] 1 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2888,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2888,Z2888⟩⟩,⟨⟨Z512,(zp true [14,37] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1572,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨bk45.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3104,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z815 78),(zp true [47,55] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1782,(zp true [26,41,55] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3382,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 37 2 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u87 Z1183 87),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,(zp true [41,55,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z340 87),(m.conC 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1369,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1369,Z1369⟩,⟨(R Z2203 u110 110),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z565,(zp true [26,35] [16] 0 0 (by decide)),Z565,Z565⟩,⟨(R u93 Z1611 93),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3244,(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),Z3244,Z3244⟩⟩,⟨⟨Z936,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z936,Z936⟩,⟨Z1847,(zp true [31,37,41] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3437,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 0 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1200 87),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2051,(zp false [3,33] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2843,(zp false [5,17,51] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z369,(R (zp true [7,31] [32] 0 0 (by decide)) u72 72),Z369,Z369⟩,⟨Z1413,(zp true [14,26,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk43.2.2.2.1.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z610,(zp true [26,62] [32] 0 1 (by decide)),Z610,Z610⟩,⟨Z1657,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1657,Z1657⟩,⟨(R Z2483 u110 110),(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u126 Z3301 126),(zp false [17,18,39] [] 0 0 (by decide)),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z997,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),Z997,Z997⟩,⟨Z1880,(zp true [31,55,59] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2653,(zp false [3,18,23] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3505,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 29 2 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u22 Z1099 22),(R (zp true [7,31,55] [] 0 0 (by decide)) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1955,(zp true [35,47,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(zb 51 4 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 (R u90 Z1281 90) 93),(zp true [11,31,59] [] 0 0 (by decide)),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2073,(zp false [6,17] [46] 0 1 (by decide)),Z2073,Z2073⟩,⟨Z2875,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,35] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1451 90),(zp true [14,38,55] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.2.1.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3078 u64 64),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z750,(zp true [37,41] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1744,(zp true [26,37,38] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3326,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 5 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1115 22),(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1982,(zp true [38,41,55] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2787,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z269 u14 14),(zb 57 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1349 90),(zp true [11,38,55] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2892,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2892,Z2892⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1591,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z828 u72 72),(zp true [59,62] [32] 0 1 (by decide)),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1807,(zp true [26,47,59] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.1.1.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3394,(zp false [17,33,39] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 0 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1187 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2025,(zp true [47,59,62] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u87 Z2822 87),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z344,(m.conC 6 (by decide)),Z344,Z344⟩,⟨Z1386,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1386,Z1386⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [26,38] [32] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1615 87),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [23,54] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3261 u125 125),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z960,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),Z960,Z960⟩,⟨Z1853,(zp true [31,38,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2626,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,⟨Z3464,(zp false [18,23,39] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,(m.conC 4 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z139⟩,⟨(R u22 Z1214 22),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2055,(zp false [3,39] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨Z2852,(zp false [5,18,23] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1421,(zp true [14,31,41] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z614,(zp true [31,38] [32] 0 1 (by decide)),Z614,Z614⟩,⟨Z1668,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1668,Z1668⟩,⟨bk49.1.1.1.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u126 Z3305 126),(zp false [17,20,23] [] 0 0 (by decide)),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z1001,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),Z1001,Z1001⟩,⟨Z1884,(zp true [35,37,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2666,(zp false [3,18,51] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3528,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 31 0 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1103 22),(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1964,(zp true [37,38,41] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2734,(zp false [3,27,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 54 0 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.2.2.1.1.2.2⟩,⟨(R u93 (R u90 Z1287 90) 93),(zp true [11,35,41] [] 0 0 (by decide)),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2080,(zp false [6,23] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨Z2879,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z496 78),(zp true [11,55] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1464 u84 84),(zp true [14,47,59] [] 0 0 (by decide)),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3092,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z3092,Z3092⟩⟩,⟨⟨Z775,(zp true [38,41] [32] 0 1 (by decide)),Z775,Z775⟩,⟨Z1756,(zp true [26,37,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3351,(zp false [17,27,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 34 5 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1175 87),(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1991 u110 110),(zp true [38,47,59] [] 0 0 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2793,(zp false [3,39,57] [] 0 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨Z300,(m.conC 2 (by decide)),Z300,Z300⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,41,59] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1601 93),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3413,(zp false [17,39,51] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 38 5 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1191 87),(zp true [11,14,47] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2038,(zp false [3,18] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u87 Z2829 87),(zp false [5,17,18] [] 0 0 (by decide)),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z354,(zb 62 5 (by decide)),Z354,Z354⟩,⟨Z1395,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u90 Z2987 90),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z596,(zp true [26,47] [16] 1 0 (by decide)),Z596,Z596⟩,⟨Z1625,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 Z3292 126),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1862,(zp true [31,38,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2645,(zp false [3,17,23] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3489,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,(zb 47 3 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z158⟩,⟨Z1218,(zp true [11,26,38] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2059,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2059,Z2059⟩,⟨(R Z2861 u64 64),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1431,(zp true [14,31,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [31,55] [16] 1 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R Z1672 u94 94),(zp true [26,31,41] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2505 49),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3309,(zp false [17,20,53] [] 0 0 (by decide)),Z3309,Z3309⟩⟩,⟨⟨Z1005,(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),Z1005,Z1005⟩,⟨Z1888,(zp true [35,37,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2676 u84 84),(zp false [3,20,27] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3553,(zp false [20,23,57] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 4 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1107 22),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1968,(zp true [37,41,47] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨(R u126 Z2762 126),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 54 5 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.1.1⟩,⟨(R u90 Z1335 90),(zp true [11,35,62] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2087,(zp false [6,54] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨Z2883,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [14,26] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3100,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z807 78),(zp true [41,47] [16] 1 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1778,(zp true [26,38,55] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3359,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 4 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1179 87),(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,(zp true [41,47,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2811 u23 23),(zp false [5,6,39] [] 0 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z315,(m.conC 8 (by decide)),Z315,Z315⟩,⟨Z1361,(zp true [11,47,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2177,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z2177,Z2177⟩,⟨Z2949,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u87 Z1606 87),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3235 u64 64),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1840,(zp true [31,35,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3432,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 1 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1195 87),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2047,(zp false [3,27] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z360,(R (zp true [7,26] [16] 0 0 (by decide)) u72 72),Z360,Z360⟩,⟨Z1408,(zp true [14,26,37] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u90 Z2992 90),(zp false [9,23,39] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z603,(zp true [26,59] [16] 1 0 (by decide)),Z603,Z603⟩,⟨Z1636,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1636,Z1636⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [27,33] [46] 0 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3296,(zp false [17,18,27] [] 0 0 (by decide)),Z3296,Z3296⟩⟩,⟨⟨Z993,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u72 72) u84 84),Z993,Z993⟩,⟨Z1873,(zp true [31,41,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2649,(zp false [3,17,39] [] 0 0 (by decide)),Z2649,Z2649⟩,⟨Z3498,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,(zb 48 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z162⟩,⟨(R Z1226 u23 23),(zp true [11,26,59] [] 0 0 (by decide)),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2063,(zp false [5,20] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2867,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z455 u77 77),(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1435 u26 26),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3052,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(zp true [31,62] [16] 0 0 (by decide)),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨(R Z1677 u94 94),(zp true [26,31,62] [] 0 0 (by decide)),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3318,(zp false [17,23,30] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1009,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z1009,Z1009⟩,⟨bk45.1.1.2.2.2.2,(zp true [35,38,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R Z2680 u84 84),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3572,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 27 3 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u22 Z1096 22),(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk109.1.1.2.2.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z182,(zb 51 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z182⟩,⟨(R (R Z1276 u26 26) u29 29),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2068,(R (zp false [6,15] [40] 0 0 (by decide)) u16 16),Z2068,Z2068⟩,⟨Z2872,(zp false [5,23,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R Z483 u26 26),(zp true [11,31] [16] 1 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1445,(zp true [14,37,55] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,51] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3074 u64 64),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [35,55] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,35,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3323,(zp false [17,23,54] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 2 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨(R u22 Z1112 22),(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1976,(zp true [37,47,62] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u126 Z2774 126),(zp false [3,30,39] [] 0 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z251,(m.conC 9 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z251⟩,⟨(R u90 Z1343 90),(zp true [11,37,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2099 u72 72),(zp false [9,23] [40] 1 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2889,(zp false [5,39,51] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1578,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1578,Z1578⟩,⟨bk45.2.1.1.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z816 78),(zp true [47,59] [32] 0 1 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1784,(zp true [26,41,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3384,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 37 3 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.1⟩,⟨(R u87 Z1184 87),(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2021,(zp true [41,59,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2819,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨Z341,(m.conC 1 (by decide)),Z341,Z341⟩,⟨Z1383,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1383,Z1383⟩,⟨(R Z2204 u110 110),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z2973 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z567,(zp true [26,35] [16] 1 0 (by decide)),Z567,Z567⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [23,51] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3246,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3246,Z3246⟩⟩,⟨⟨(R Z957 u23 23),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1849,(zp true [31,37,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3439,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 2 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1201,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1201,Z1201⟩,⟨Z2052,(zp false [3,39] [40] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2846,(zp false [5,17,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z372,(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),Z372,Z372⟩,⟨Z1418,(zp true [14,26,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z611,(zp true [31,35] [16] 0 0 (by decide)),Z611,Z611⟩,⟨Z1659,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1659,Z1659⟩,⟨(R Z2484 u110 110),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u126 Z3302 126),(zp false [17,18,51] [] 0 0 (by decide)),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z998,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),Z998,Z998⟩,⟨Z1881,(zp true [31,55,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2654,(zp false [3,18,27] [] 0 0 (by decide)),Z2654,Z2654⟩,⟨Z3506,(zp false [18,39,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 29 3 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1100 22),(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1956,(zp true [35,55,59] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(zb 51 5 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1283 90),(zp true [11,31,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2076,(zp false [6,20] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2876,(zp false [5,27,39] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u90 Z488 90),(zp true [11,35] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1452 90),(zp true [14,38,62] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3087,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3087,Z3087⟩⟩,⟨⟨(R Z772 u77 77),(zp true [37,47] [32] 0 1 (by decide)),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1749,(zp true [26,37,41] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk49.1.2.2.1.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3328,(zp false [17,27,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 34 0 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u22 Z1116 22),(R (zp true [7,38,47] [] 0 0 (by decide)) u72 72),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1985,(zp true [38,41,59] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2789,(zp false [3,39,51] [] 0 0 (by decide)),Z2789,Z2789⟩⟩,⟨⟨(R u78 Z282 78),(zb 57 2 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1353 90),(zp true [11,38,62] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [14,59] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R (R Z1593 u23 23) u29 29),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨bk45.1.2.1.2.2.2,(zp false [23,24] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,5,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3395,(zp false [17,33,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,(zb 38 1 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z88⟩,⟨(R u87 Z1188 87),(zp true [11,14,35] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,(zp true [55,59,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u87 Z2823 87),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z345 87),(zb 62 2 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1388,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1388,Z1388⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z2983 126),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [26,38] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1616 87),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [23,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3262,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3262,Z3262⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1856,(zp true [31,38,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2628,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2628,Z2628⟩,⟨Z3465,(zp false [18,23,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,(zb 47 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z141⟩,⟨(R u22 Z1215 22),(zp true [11,26,31] [] 0 0 (by decide)),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2056,(zp false [3,51] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨Z2853,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,47] [16] 1 0 (by decide)) u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1422,(zp true [14,31,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z615,(zp true [31,47] [16] 1 0 (by decide)),Z615,Z615⟩,⟨Z1669,(zp true [26,31,35] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u126 Z3306 126),(zp false [17,20,27] [] 0 0 (by decide)),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1002,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u84 84),Z1002,Z1002⟩,⟨Z1885,(zp true [35,37,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2668,(zp false [3,18,53] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3545,(zp false [20,23,39] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 31 1 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u22 Z1104 22),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1965,(zp true [37,38,47] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2737,(zp false [3,27,53] [] 0 0 (by decide)),Z2737,Z2737⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 54 1 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.2.2⟩,⟨(R u93 Z1292 93),(zp true [11,35,47] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2081,(zp false [6,27] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2880,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [11,59] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u93 Z1503 93),(zp true [14,47,62] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3093,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R Z776 u77 77),(zp true [38,47] [32] 0 1 (by decide)),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1768,(zp true [26,37,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3352,(zp false [17,27,53] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1176 87),(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1993 u110 110),(zp true [38,47,62] [] 0 0 (by decide)),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2795,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2795,Z2795⟩⟩,⟨⟨Z302,(zb 59 0 (by decide)),Z302,Z302⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,41,62] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2155,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2155,Z2155⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [19,26] [32] 0 0 (by decide)) u84 84),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1602 93),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk109.2.1.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3211,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,35,37] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3417,(zp false [17,39,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 39 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1192 87),(zp true [11,14,55] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2043,(zp false [3,20] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2830,(zp false [5,17,20] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z356,(R (zp true [7,11] [16] 1 0 (by decide)) u72 72),Z356,Z356⟩,⟨Z1397,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,20] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z2989 126),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z597,(zp true [26,47] [32] 0 1 (by decide)),Z597,Z597⟩,⟨Z1626,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨(R Z2457 u16 16),(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 Z3293 126),(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z990,(R (zp true [7,14,55] [] 0 0 (by decide)) u72 72),Z990,Z990⟩,⟨Z1863,(zp true [31,41,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2646,(zp false [3,17,27] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3493,(zp false [18,27,39] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,(zb 47 4 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z159⟩,⟨Z1219,(zp true [11,26,41] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2060,(zp false [5,17] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2864 u64 64),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1432,(zp true [14,35,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(zp false [17,57] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [31,55] [32] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R Z1673 u94 94),(zp true [26,31,47] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.1.1.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3310,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3310,Z3310⟩⟩,⟨⟨Z1006,(R (zp true [7,26,38] [] 0 0 (by decide)) u72 72),Z1006,Z1006⟩,⟨Z1889,(zp true [35,38,41] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2677 u84 84),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3555,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 5 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1108 22),(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1969,(zp true [37,41,55] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2763,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2763,Z2763⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 55 0 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.2.2⟩,⟨(R u90 Z1336 90),(zp true [11,37,38] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2092,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Z2092,Z2092⟩,⟨Z2884,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,31] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3101,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3101,Z3101⟩⟩,⟨⟨Z809,(zp true [41,47] [32] 0 1 (by decide)),Z809,Z809⟩,⟨Z1779,(zp true [26,38,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.1.1,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3372,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 5 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1180 87),(R (zp true [7,47,55] [] 0 0 (by decide)) u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,(zp true [41,47,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2812 u23 23),(zp false [5,9,23] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),(zb 59 3 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1362,(zp true [11,55,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2178,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z2178,Z2178⟩,⟨Z2960,(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2960,Z2960⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1608,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1608,Z1608⟩,⟨bk45.2.2.1.1.1,(zp false [23,33] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3236 u64 64),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z883,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨Z1841,(zp true [31,35,55] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3433,(zp false [17,53,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 2 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u87 Z1197 87),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2048,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2048,Z2048⟩,⟨Z2834,(zp false [5,17,30] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z363,(R (zp true [7,26] [32] 0 0 (by decide)) u72 72),Z363,Z363⟩,⟨Z1409,(zp true [14,26,38] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,27] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2999,(zp false [9,23,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z605,(zp true [26,59] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2480,(zp false [27,39] [40] 1 0 (by decide)),Z2480,Z2480⟩,⟨Z3297,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩,⟨⟨Z994,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u84 84),Z994,Z994⟩,⟨Z1875,(zp true [31,47,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2650,(zp false [3,17,51] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3500,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,(zb 48 3 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z163⟩,⟨(R u87 Z1236 87),(zp true [11,26,62] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2064,(zp false [5,23] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨Z2868,(zp false [5,23,30] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨Z459,(zp true [11,14] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R Z1437 u26 26),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3054,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3054,Z3054⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(zp true [31,62] [32] 0 0 (by decide)),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,35,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3319,(zp false [17,23,33] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨Z1042,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z1042,Z1042⟩,⟨bk109.1.1.2.1.1,(zp true [35,38,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2681,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,⟨Z3575,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
