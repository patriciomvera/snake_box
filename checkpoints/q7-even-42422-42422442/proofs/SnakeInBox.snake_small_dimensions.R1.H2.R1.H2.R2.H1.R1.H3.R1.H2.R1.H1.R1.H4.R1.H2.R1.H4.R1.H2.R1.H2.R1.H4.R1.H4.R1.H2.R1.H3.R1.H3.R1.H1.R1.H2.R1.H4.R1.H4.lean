import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s11684 : Store4 := (node (node (node (node (node (lf 57349) (lf 1630279) (lf 92369915805724) (lf 900818889574252596)) (node (lf 112159649513604) (lf 696403) (lf 79171279896592) (lf 1044951123436044330)) (node (lf 10551960965571011592206) (lf 1925351) (lf 8053309468) (lf 936825693676109836)) (node (lf 4094042149) (lf 1720444884832141406) (lf 8053440542) (lf 127550328602672))) (node (node (lf 10000343173) (lf 5302231115) (lf 13086670878) (lf 918844282663174216)) (node (lf 5435957257) (lf 1827033) (lf 79172354179088) (lf 5239505895649074839560)) (node (lf 1466531) (lf 15638257863) (lf 116553870065692) (lf 81367618945044)) (node (lf 31339638579237) (lf 3227961) (lf 954873077803057182) (lf 114356994572348))) (node (node (lf 1122313) (lf 100949364644900102929432590) (lf 107214464090164) (lf 116555749523540)) (node (lf 117110136283283) (lf 6510288921) (lf 900803493189894168) (lf 8560036922513145774088)) (node (lf 31338833174565) (lf 128108407095464) (lf 109959619084316) (lf 90163980402724)) (node (lf 99517749035156) (lf 3408225) (lf 116556688949278) (lf 99517749035156))) (node (node (lf 7379382255801213173892) (lf 44535388905489) (lf 900799095143366672) (lf 116008409235476)) (node (lf 1677893641) (lf 6510321749) (lf 900803494800850968) (lf 6272631652368769122316)) (node (lf 57727649128457) (lf 1657386792662138928) (lf 92362600939550) (lf 91263492030502)) (node (lf 11946770586) (lf 3416479) (lf 954855486422417448) (lf 11946770586)))) (node (node (node (lf 1335429) (lf 13490512007) (lf 13086670876) (lf 98963563479092)) (node (lf 113809185431691) (lf 1728659) (lf 756683908678221840) (lf 14965768240)) (node (lf 2080579601) (lf 1925315) (lf 92362600939548) (lf 76969840934924)) (node (lf 26941189316623) (lf 3227913) (lf 98962489376798) (lf 127550328635440))) (node (node (lf 11074117765) (lf 13893197963) (lf 116561319460894) (lf 109958679756872)) (node (lf 114358941237388) (lf 1728711) (lf 756688302966538264) (lf 7674476113383164837896)) (node (lf 1026919682362613922) (lf 9076870068535266164902) (lf 8456093724) (lf 81371645575188)) (node (lf 64324987412517) (lf 3424585) (lf 109959619084318) (lf 64324987412517))) (node (node (lf 92918464454791) (lf 8191291231262545068174) (lf 116561319559252) (lf 8456634464)) (node (lf 117110136283269) (lf 14564368537) (lf 83569326407704) (lf 74770549178376)) (node (lf 26940786663433) (lf 1925325) (lf 113258154016796) (lf 801730897652367396)) (node (lf 31339772796967) (lf 3375473) (lf 8053981214) (lf 31339772796967))) (node (node (lf 11476770955) (lf 62128917192777) (lf 79171279880208) (lf 116009482977316)) (node (lf 84122707067016) (lf 6241755165) (lf 954846690329395224) (lf 6272640659568023879692)) (node (lf 128104447385737) (lf 135256239390898) (lf 92365419511838) (lf 93462246850602)) (node (lf 1630403) (lf 3441023) (lf 98962489376814) (lf 1630403)))) (node (node (node (lf 1335431) (lf 44535120437257) (lf 13087146012) (lf 109957605818422)) (node (lf 1187857) (lf 118761551708356) (lf 79173293359120) (lf 122609505796144)) (node (lf 6509797401) (lf 1908965) (lf 954855485616750620) (lf 6272631656766815633428)) (node (lf 7583703081) (lf 3440927) (lf 109955995058206) (lf 1071984262045827120))) (node (node (lf 13221798021) (lf 13758980293) (lf 10939727902) (lf 927853680941187148)) (node (lf 12013707411) (lf 1630359) (lf 83569326391320) (lf 666607515668217864)) (node (lf 30239724216359) (lf 62129453998121) (lf 6442893340) (lf 747687702123823140)) (node (lf 31339638464533) (lf 3457359) (lf 954876376337989662) (lf 31339638464533))) (node (node (lf 110512261111943) (lf 44535523156041) (lf 13087260768) (lf 950352989259120652)) (node (lf 954862087049461892) (lf 679963) (lf 756688306724732952) (lf 1071931485487235080)) (node (lf 57727112241161) (lf 69826572574799) (lf 116556688949276) (lf 90167738564644)) (node (lf 66524279136309) (lf 3178869) (lf 7379508369780556333096) (lf 66524279136309))) (node (node (lf 13624270987) (lf 114912858317001) (lf 756683904920043536) (lf 950352991003951142)) (node (lf 118757524684936) (lf 778271) (lf 83571340214296) (lf 765688906493804556)) (node (lf 127554691563656) (lf 8121147447) (lf 98959536537630) (lf 1044928579018031146)) (node (lf 117111747322053) (lf 107212047613968) (lf 113257214492718) (lf 117111747322053)))) (node (node (node (lf 1597579) (lf 8560262142083443769540) (lf 107213658325022) (lf 8053850166)) (node (lf 1140957193) (lf 729159) (lf 918813495263854608) (lf 14966226992)) (node (lf 319523) (lf 1876133) (lf 92367432777756) (lf 738671710534139924)) (node (lf 16308936883) (lf 3162407) (lf 7516635166) (lf 114354578489400))) (node (node (lf 11208302727) (lf 13758931085) (lf 92369916264488) (lf 954876377143345230)) (node (lf 29139004497941) (lf 6510288981) (lf 756688302966554648) (lf 8560027915313891016712)) (node (lf 126455112851618) (lf 128108541542600) (lf 954873077803057180) (lf 765702100633337892)) (node (lf 64325524299813) (lf 3359063) (lf 113258154016798) (lf 64325524299813))) (node (node (lf 92919001391241) (lf 62127843434569) (lf 684626314640162832) (lf 116007872462860)) (node (lf 3691241495) (lf 1728715) (lf 83569326604312) (lf 639588116121894924)) (node (lf 57728185999397) (lf 16040935654) (lf 8053981212) (lf 90167738597412)) (node (lf 11511308765289616048152) (lf 3424633) (lf 92365419626536) (lf 11511308765289616048152))) (node (node (lf 112709673787531) (lf 114912791199944) (lf 900799095143383056) (lf 116009885728810)) (node (lf 1269899) (lf 1925349) (lf 109955994861596) (lf 801717702841729036)) (node (lf 3288686605) (lf 13872496543863466164312) (lf 113254932529182) (lf 936842186350624810)) (node (lf 7822338331541218279556) (lf 107212584484888) (lf 8456503342) (lf 7822338331541218279556))))) (node (node (node (node (lf 1106053) (lf 5302198343) (lf 107213658325020) (lf 918833286473154612)) (node (lf 112159850864772) (lf 1745107) (lf 79172353638416) (lf 116009886187562)) (node (lf 2080612377) (lf 1990887) (lf 8455962652) (lf 1044912086343614476)) (node (lf 3288637453) (lf 1720444884832075870) (lf 8456093726) (lf 130849266139184))) (node (node (lf 11074084997) (lf 13893214411) (lf 109964249595934) (lf 927851480844189768)) (node (lf 79724190736521) (lf 1777863) (lf 79172891050000) (lf 6272523563778688778248)) (node (lf 3557105701) (lf 15638257831) (lf 6442827804) (lf 81367887380500)) (node (lf 64325255864371) (lf 3244349) (lf 109957605818398) (lf 8560226106682844512324))) (node (node (lf 79791760605869320014209030) (lf 131405666967695) (lf 109964249792584) (lf 116556286394452)) (node (lf 99516071190661) (lf 8120901705) (lf 918817891967811608) (lf 765686706665242632)) (node (lf 22542605918217) (lf 1958123) (lf 954875276826345500) (lf 936838887815643172)) (node (lf 12148162724) (lf 3473761) (lf 7516979230) (lf 12148162724))) (node (node (lf 7379454317793297612932) (lf 62128917192781) (lf 918813493921284112) (lf 122605479002132)) (node (lf 3825410069) (lf 6510321741) (lf 900803495874592792) (lf 738667307924226060)) (node (lf 57728185999369) (lf 1657386792661942320) (lf 900812289282998302) (lf 1044926379994775590)) (node (lf 4094074909) (lf 3359103) (lf 92366493712424) (lf 4094074909)))) (node (node (node (lf 1597573) (lf 13893165191) (lf 109964249595932) (lf 98964100350004)) (node (lf 113809185431687) (lf 64327135043605) (lf 79171280027664) (lf 116011630624816)) (node (lf 6509813785) (lf 1925283) (lf 900812289282998300) (lf 882782497342455820)) (node (lf 3288719401) (lf 3424537) (lf 98963563118622) (lf 130849266171952))) (node (node (lf 13221601413) (lf 1679437) (lf 13087014942) (lf 109959216627784)) (node (lf 114358941237384) (lf 2023635) (lf 83565970948120) (lf 639585917098639368)) (node (lf 1026913085091496068) (lf 1908841) (lf 98959670804508) (lf 6272640672762163413028)) (node (lf 33538930286629) (lf 3375437) (lf 954875276826345502) (lf 33538930286629))) (node (node (lf 110510650499207) (lf 8781650092566125297806) (lf 13087146080) (lf 8456700000)) (node (lf 810731505810817156) (lf 14564270233) (lf 83570400149528) (lf 74770817613832)) (node (lf 57727649128487) (lf 1876173) (lf 116554675683356) (lf 801730901410463780)) (node (lf 11437512781245968695318) (lf 3457393) (lf 8456634398) (lf 11437512781245968695318))) (node (node (lf 13624254603) (lf 53331750363153) (lf 79172353622032) (lf 122606552743972)) (node (lf 972861642219094152) (lf 794719) (lf 954846691403137048) (lf 747674507178983436)) (node (lf 92919873962120) (lf 66528305913909) (lf 92366493253662) (lf 93462515286058)) (node (lf 1663171) (lf 3473791) (lf 6442893358) (lf 1663171)))) (node (node (node (lf 1597575) (lf 99135754527527676485877828) (lf 13087211548) (lf 113256140750902)) (node (lf 1140973581) (lf 972894631594852500) (lf 7527172381168909221904) (lf 127557509644336)) (node (lf 6509797393) (lf 15638241477) (lf 92365419511836) (lf 738671705970737172)) (node (lf 7583703057) (lf 3473695) (lf 113254932594718) (lf 97860561862706))) (node (node (lf 7231862348606289805445) (lf 13758980237) (lf 13087211550) (lf 954875277631717452)) (node (lf 12013756563) (lf 2023575) (lf 83570400133144) (lf 6125057697579801018376)) (node (lf 88859811084653856798556166) (lf 66527500509225) (lf 7516635164) (lf 8560036937906308562980)) (node (lf 64325255864357) (lf 3490127) (lf 113256140750878) (lf 64325255864357))) (node (node (lf 84122371432581) (lf 53331750412365) (lf 684626310076760080) (lf 1004396184787566604)) (node (lf 954862087250813060) (lf 1007691) (lf 954846689523777560) (lf 74770817679368)) (node (lf 31339370061861) (lf 69826572574767) (lf 7516979228) (lf 882795691481989156)) (node (lf 66524279136297) (lf 3252619) (lf 810740298346299432) (lf 66524279136297))) (node (node (lf 11476885643) (lf 114912858316945) (lf 79167924453392) (lf 116009885630506)) (node (lf 118757524668552) (lf 1827023) (lf 92361661333532) (lf 7231889365801174908940)) (node (lf 128654337392778) (lf 8523800631) (lf 3624255518) (lf 93466273382442)) (node (lf 125908377215173) (lf 89619861585936) (lf 116554675683374) (lf 125908377215173)))) (node (node (node (lf 1335443) (lf 7969930299079227113608) (lf 98966985670686) (lf 8456503350)) (node (lf 3288473613) (lf 974919) (lf 918813496337596432) (lf 14965768248)) (node (lf 1351843) (lf 15369543845) (lf 98959536537628) (lf 765693303735009300)) (node (lf 1089970077883973778) (lf 3359031) (lf 8053506078) (lf 127550328635448))) (node (node (lf 10134610055) (lf 936861435992506508) (lf 107213658783784) (lf 113257214640206)) (node (lf 46732801187861) (lf 8120901717) (lf 83565970964504) (lf 738665113464373256)) (node (lf 126455045701766) (lf 128108541542568) (lf 109957605818396) (lf 7674611236765148987428)) (node (lf 64325524299797) (lf 3424599) (lf 116554675683358) (lf 64325524299797))) (node (node (lf 110511187435657) (lf 62128917192783) (lf 79166850695184) (lf 122604942229516)) (node (lf 10268893331) (lf 1728667) (lf 83570937217048) (lf 6272559594774731063308)) (node (lf 57727112224777) (lf 16040935630) (lf 8456634396) (lf 765703199339659302)) (node (lf 1466539) (lf 3449251) (lf 900812290893873192) (lf 1466539))) (node (node (lf 112709673787525) (lf 114912791199888) (lf 918813493921300496) (lf 122606955495466)) (node (lf 4093878299) (lf 1990885) (lf 116553869934620) (lf 76969572433932)) (node (lf 4093992997) (lf 13872496543863466033208) (lf 116553870065694) (lf 1044928579018129450)) (node (lf 8412634141899923931268) (lf 107212584501272) (lf 98962489393204) (lf 8412634141899923931268))))) (node (node (node (node (lf 1138821) (lf 13893181639) (lf 13086605340) (lf 927840485727911988)) (node (lf 1171471) (lf 1728707) (lf 79172890509328) (lf 14160429104)) (node (lf 2080612369) (lf 1892547) (lf 92362064068636) (lf 1071933684510490636)) (node (lf 4094042125) (lf 1720444884563640414) (lf 98959670804510) (lf 107756703416368))) (node (node (lf 13221568645) (lf 15772262603) (lf 113262784528414) (lf 927851481917931592)) (node (lf 114908697043081) (lf 2023641) (lf 79173293703184) (lf 630578717843881992)) (node (lf 99517145063557) (lf 16577781927) (lf 7516569628) (lf 81367887446036)) (node (lf 33538661834789) (lf 3309885) (lf 109958679560222) (lf 33538661834789))) (node (node (lf 79791760605869320014209028) (lf 113813078204559) (lf 113262784675918) (lf 116556689047636)) (node (lf 117108257235077) (lf 8120901657) (lf 927825091356770328) (lf 765686707202113544)) (node (lf 57727112241189) (lf 1925323) (lf 113256140750876) (lf 1044925280483147812)) (node (lf 12148162708) (lf 3490145) (lf 8053850142) (lf 12148162708))) (node (node (lf 9597722763) (lf 53331750395921) (lf 927820693310242832) (lf 950352990869733412)) (node (lf 3825410057) (lf 6510321693) (lf 918817893310365720) (lf 738667308729532428)) (node (lf 92919941079177) (lf 13577312605488242360368) (lf 918826688060915742) (lf 91263492096038)) (node (lf 173726931255324) (lf 3383707) (lf 92367030583336) (lf 173726931255324)))) (node (node (node (lf 1138823) (lf 1646665) (lf 113262784528412) (lf 98964503003188)) (node (lf 79174434898054) (lf 102762089264516544363790356) (lf 810727104206766096) (lf 122608700391472)) (node (lf 6509813777) (lf 8929278100447367282850) (lf 918826688060915740) (lf 1044912086343712780)) (node (lf 7583703087) (lf 3391773) (lf 98964099989534) (lf 7785119792))) (node (node (lf 11074183301) (lf 12249052440094493458444) (lf 10939662366) (lf 109959619280968)) (node (lf 114358941221000) (lf 1728663) (lf 810731499300290584) (lf 6272559592575707807752)) (node (lf 1026919682161262724) (lf 66528037642313) (lf 98962489376796) (lf 747687701318516772)) (node (lf 33538930286613) (lf 3359055) (lf 112157702848542) (lf 33538930286613))) (node (node (lf 92919001325703) (lf 8781650092016033906830) (lf 13087211616) (lf 950349690724188172)) (node (lf 954846693886673028) (lf 1007709) (lf 83570937020440) (lf 936823494652854280)) (node (lf 31338833174537) (lf 15705342156) (lf 116555749425180) (lf 90163980468260)) (node (lf 11437512781245968597014) (lf 3482023) (lf 8456699934) (lf 11437512781245968597014))) (node (node (lf 10403045515) (lf 62127843385361) (lf 79172890492944) (lf 116009483075620)) (node (lf 118757524684948) (lf 778319) (lf 83570400690200) (lf 747674507984289804)) (node (lf 127554691580068) (lf 13724918087123332661300) (lf 92367030124574) (lf 882798990016774186)) (node (lf 1613893) (lf 3506559) (lf 109957605818414) (lf 1613893)))) (node (node (node (lf 1204363) (lf 128107132035269) (lf 13087260700) (lf 116554675683382)) (node (lf 1140973577) (lf 118761551708308) (lf 900799096754339856) (lf 127558314950704)) (node (lf 6509764625) (lf 15638241445) (lf 92366493253660) (lf 738671706507608084)) (node (lf 1466419) (lf 3490079) (lf 116553870131230) (lf 97864319959090))) (node (node (lf 2617368583) (lf 14027432133) (lf 10939777054) (lf 112157703012428)) (node (lf 7748434236364146507923) (lf 9076798002143725928598) (lf 83570937004056) (lf 738665108900970504)) (node (lf 127004935774343) (lf 128108608430249) (lf 8456159260) (lf 765702099828031524)) (node (lf 64325255864341) (lf 3375445) (lf 113257214492702) (lf 64325255864341))) (node (node (lf 92918464454789) (lf 62127843434573) (lf 684626310210977808) (lf 116007872364556)) (node (lf 1237015) (lf 1007643) (lf 83569326538776) (lf 1044909887320424456)) (node (lf 57727649128485) (lf 62129856700463) (lf 8053850140) (lf 936838887815741476)) (node (lf 66524279136281) (lf 3375481) (lf 810740299420041256) (lf 66524279136281))) (node (node (lf 1946296333) (lf 114912858284177) (lf 810727101253795856) (lf 122606955397162)) (node (lf 2080612379) (lf 12986944728738600517712) (lf 3087253532) (lf 8560054939110678544396)) (node (lf 3288686629) (lf 16577872102) (lf 109955994992670) (lf 93462515351594)) (node (lf 117111478853765) (lf 107212047630352) (lf 7516979246) (lf 117111478853765)))) (node (node (node (lf 7158066364012550996100) (lf 8560262138234951729288) (lf 107214463729694) (lf 7600977402648716738632)) (node (lf 5435957261) (lf 103367511432038938879508502) (lf 927820694518611984) (lf 116012436029500)) (node (lf 1368227) (lf 7047274535) (lf 109955994992668) (lf 765693304271880212)) (node (lf 1482805) (lf 3424567) (lf 8456159262) (lf 7785119800))) (node (node (lf 11208351879) (lf 100949364644900102929465414) (lf 13087014958) (lf 113257751511118)) (node (lf 99516071190675) (lf 6510288969) (lf 810731499300306968) (lf 747672308155727880)) (node (lf 1384489) (lf 1049465172316979368) (lf 109958679560220) (lf 8560054952304818077732)) (node (lf 64324987297813) (lf 3318163) (lf 116555749425182) (lf 64324987297813))) (node (node (lf 110512261177481) (lf 53331750395977) (lf 756683904920027152) (lf 950352989393338382)) (node (lf 10268893319) (lf 1663131) (lf 83571339870232) (lf 666609713886167052)) (node (lf 31339370061833) (lf 16040902862) (lf 92362064068638) (lf 765703200144965670)) (node (lf 1466523) (lf 3506553) (lf 918826689403387944) (lf 1466523))) (node (node (lf 79174300680324) (lf 114912791167120) (lf 927820693310259216) (lf 950367284923760682)) (node (lf 4093878285) (lf 1876163) (lf 6442696732) (lf 76969840869388)) (node (lf 2885984269) (lf 13872496543862660726840) (lf 6442827806) (lf 93466273480746)) (node (lf 8412670170696942895236) (lf 107212585041944) (lf 900818887963639860) (lf 8412670170696942895236))))) (node (node (node (node (lf 1204357) (lf 15503794375) (lf 98966985670684) (lf 954862083492184116)) (node (lf 43433863667727) (lf 1990867) (lf 79173293162512) (lf 14160461872)) (node (lf 6509813789) (lf 1990891) (lf 810740295393411100) (lf 76973598965772)) (node (lf 4093943821) (lf 3514795) (lf 900818886352863262) (lf 114354578489392))) (node (node (lf 10000375941) (lf 13758980235) (lf 116559171977246) (lf 954873078608461896)) (node (lf 79724123619464) (lf 1777815) (lf 83564897206296) (lf 630578718380752904)) (node (lf 810740302977712260) (lf 15503777959) (lf 8053440540) (lf 81371645542420)) (node (lf 64325524299827) (lf 3547567) (lf 109959216431134) (lf 64325524299827))) (node (node (lf 84122371432583) (lf 8781650092566125297862) (lf 116559172075604) (lf 8053981280)) (node (lf 117110136316053) (lf 14564368585) (lf 954846689523646488) (lf 7674611221371986198536)) (node (lf 31339370061863) (lf 1925291) (lf 113257214492700) (lf 801730897383931940)) (node (lf 12148048020) (lf 3514795) (lf 8456503326) (lf 12148048020))) (node (node (lf 10403029131) (lf 62127843418129) (lf 954842291477118992) (lf 1004396186398179364)) (node (lf 84628054252196339615170568) (lf 6241820701) (lf 927825093638864920) (lf 8560027917512914272268)) (node (lf 128104447402149) (lf 1657386792259289136) (lf 927833887449874462) (lf 1044926379994841126)) (node (lf 1614019) (lf 3408255) (lf 92367433236520) (lf 1614019)))) (node (node (node (lf 1204359) (lf 40136939708425) (lf 13087014940) (lf 98964100481076)) (node (lf 113259295359110) (lf 102762974726248130400632852) (lf 79171280093200) (lf 116012436029488)) (node (lf 1946361873) (lf 7852564549) (lf 927833887449874460) (lf 76973599064076)) (node (lf 62125695688745) (lf 3408159) (lf 98964502642718) (lf 1071964470836232240))) (node (node (lf 13221666949) (lf 14027432139) (lf 13087146014) (lf 927853679867445324)) (node (lf 10403094675) (lf 1826967) (lf 954846689523630104) (lf 666607514862911496)) (node (lf 1368103) (lf 66528037642281) (lf 116553870131228) (lf 747687701855387684)) (node (lf 64325524332597) (lf 3440975) (lf 112158239719454) (lf 64325524332597))) (node (node (lf 110511187370119) (lf 1712209) (lf 10939777120) (lf 1004392886252634124)) (node (lf 954862087250813074) (lf 1007699) (lf 83571339673624) (lf 1044909887320358920)) (node (lf 57728185999399) (lf 1957999) (lf 116556286296092) (lf 1044925280483213348)) (node (lf 31339772813353) (lf 3506545) (lf 92365419561000) (lf 31339772813353))) (node (node (lf 11476787339) (lf 62128917192721) (lf 79173293146128) (lf 122606552842276)) (node (lf 972861642219094152) (lf 1040479) (lf 83570937561112) (lf 765688905688498188)) (node (lf 127554691580040) (lf 8523817079) (lf 92367432777758) (lf 936842186350526506)) (node (lf 46734412161093) (lf 3539327) (lf 113256140750894) (lf 46734412161093)))) (node (node (node (lf 1335435) (lf 114912455598217) (lf 92369915805726) (lf 7516979254)) (node (lf 3288473615) (lf 117112082825364) (lf 900799097828081680) (lf 14160920624)) (node (lf 1297089471120080912) (lf 1876165) (lf 92367030124572) (lf 738671706776043540)) (node (lf 12148170899) (lf 3293473) (lf 6442893342) (lf 97864319991858))) (node (node (lf 9597689991) (lf 14027432077) (lf 13087260702) (lf 112158642536524)) (node (lf 1220629) (lf 1777753) (lf 83571339657240) (lf 7231862342004387381256)) (node (lf 92370185240710) (lf 128108474212521) (lf 927851479636181020) (lf 765702100364902436)) (node (lf 33538661720085) (lf 3391829) (lf 113257751363614) (lf 33538661720085))) (node (node (lf 110510650499205) (lf 53331750412361) (lf 6641512492847125954576) (lf 122604942131212)) (node (lf 3691192343) (lf 1826971) (lf 810731502253277208) (lf 936823494652952584)) (node (lf 31338833158153) (lf 69826438094895) (lf 8456503324) (lf 1044925280483246116)) (node (lf 66524279119913) (lf 3408249) (lf 810740299956912168) (lf 66524279119913))) (node (node (lf 5167620109) (lf 114912724066449) (lf 79168461324304) (lf 116009885696042)) (node (lf 1269907) (lf 1892581) (lf 98959536406556) (lf 765688910251900940)) (node (lf 4094042155) (lf 66528306077753) (lf 112155286683678) (lf 882798990016872490)) (node (lf 8412670172896167502018) (lf 107212048171024) (lf 8053850158) (lf 8412670172896167502018)))) (node (node (node (lf 9463472261) (lf 8560262142083443769480) (lf 10939187230) (lf 918844281589432392)) (node (lf 3288473609) (lf 1777875) (lf 954842292282884112) (lf 122609505796156)) (node (lf 1400995) (lf 16577798375) (lf 113254932529180) (lf 765693304540315668)) (node (lf 33538930286643) (lf 3522871) (lf 927851479636181022) (lf 1044949469739221052))) (node (node (lf 11208417415) (lf 100949364644900102929465358) (lf 98966986031156) (lf 113258154164302)) (node (lf 117108257235091) (lf 8120967257) (lf 83566507835416) (lf 747672308692598792)) (node (lf 26940786663461) (lf 128108541313192) (lf 109959216431132) (lf 90163711967268)) (node (lf 99517816152213) (lf 3375457) (lf 116556286296094) (lf 99517816152213))) (node (node (lf 110512261243017) (lf 62127843418185) (lf 79167924437008) (lf 950352989795991572)) (node (lf 1253401) (lf 122059885199514) (lf 7600959361861928157208) (lf 666609714691473420)) (node (lf 57728186064937) (lf 1657386792662138960) (lf 810740295393411102) (lf 91263223595046)) (node (lf 12013887643) (lf 3187075) (lf 927833888658145320) (lf 12013887643))) (node (node (lf 112159850864778) (lf 114912656949392) (lf 954842291477135376) (lf 1004417077522071594)) (node (lf 85837127663780156267462668) (lf 1876131) (lf 7516438556) (lf 882782497342357516)) (node (lf 4093992973) (lf 14093884496544902529118) (lf 7516569630) (lf 4026990640)) (node (lf 8412670172895966150788) (lf 13086474268) (lf 900818889037381684) (lf 8412670172895966150788))))))
set_option maxRecDepth 524288 in
private def p11684 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2066011812a89670c041a6448b821612ca22fc48b08e6041c22f47af807a04da372c3510af113d6255810b09e91af601c81368c6306fc0f044d1807a023a254c569022212e20d8c4a9020e13420d6c1ad03621d6210bc2170f5d0dfe1b7837e84a7094c31082570c611876131861c8c4b095412c861e8c3b096c134861c84a7094c12e8624857b0af412b82f48d730d1c18c834c8d6b0cbc19685da8d6700a4040450388220cb420544cf8a06133608884ce896b0444265415782ae1714372855482af12d428081110999050e0a1874f0e66053435c4143828605040ab86c082871b540a187668bab0a441e145d18baa0cb42e8415b82b605540a581610d65056e35a815b028a1af235ac8190d691cf639e877b0eae05d43c4473d903e05dc0c0873c903f1d140bd87708dcf1b9c3ab870d03061e22373c81f0e060604373481f830e06143a2481d800a0054066481b8006003c066400b8032002c0404443889a0cb422147c3863204aa1bec7c306f920660a8872c896b041c08584b48a67041c2994817802a034240ac06b0e7201f2409c3190251137601380d081ff0ba403b80fe86431374190480b805e00723e2c2e304c60bd23b5c02d052d1d062c683710b090a4e016803105250b4e169823c864f0b1c1934739804e00ac14947358d86038438d46fd80aa012400e46f1854e0ac410e420b8416022c1244453821a114a377c02910211b9608184ee8a6b088411f43b986e20dbc29a42ed85da0ee2183c30706991b8e04386e1901604020bec6e10dc605f43b581870ddd1b8e0ba818303021bc20bec17b02fa1bf2370c6e10e821b8c0bf87348dc31b9437081850e711b960bc81770dc91dce3c6870702fe1dca26dc32d0f8d0c861b984da863f0e143e282f4856b0c8418f82b488af0434085845690230c64096480f891a162408484d689230dbc1b884908f871f0c17a44dd86de0dc426e43ef86de0dc430d439f800a05ca069c39f07dd033e0698007019d0c8e191813a901b01bc00e480b872609023eac06f02e50cde19a833706190de63ea83789013019403e437b83a20dea403c205048d201602c817087830b8415c825d03de0f02401c0ad015601e4400c08b00391ffe18b81fc8ffb016407447fb86360f7a159c2b301e107b60f6828c86870d0c1a643b183da0f12064c0c9051d07ee01581fa87270ec41c947f985a60dfa3fbc0150195018600680608fcf07543f347f5844e08ea3d3c22505bd1b5e032808087b70b841b583da87830a341db83c105e90e1e1c383ce87b70bd43d3828e87b30a5c3d781c687a70c4c0fd43bd80620c6c096422f86a60e120dec22f05bd00960108025052506ee16486d6826706ec0de4119823204ca147c281051d0bd617582f487030bbc1c0410185e204021c1c2ef07050dfe177837e84830bb4120423d85da08f211fc2ed047d0e261e9838887430f4c1d0429d87b60a721ddc3db07b10e5e1de8396853b0eec14e47cf85d61f3a1adc2c706b50e16177838487670bcc1d9412d823604b20fbc1e703ed07f60f381fc816b0a2405a4129823604a2095c11b0255049e08d81268277047409d4139823a04e209bc11d026d0a5e141829685270a0c14941f983ce07e20fdc1e703f50926179824882e7047c0b9424b85e6092a123c2f3048d0936179824c833704840cd47a582421e923f9c0db01d51fc61028275043d1fbe13b821a839b035c0e641f3850607ca0dec1b5037a1d3236bc0ed01e202fc36b469785161a5a3f6c2b1043d1fae134836487530f6c1d447e983a61f9e1b8837c852b0b2414a47e580f60072146c28105191f8e08d81c28fc300b406647df83860714016812a87cb0b2c02d80ad01560194040802b004e086c15880ea875b0f941d647dd803e01f23e3c2ef06de1f1a3dac11f0f691f1e1a98365070a0f361f183c887970a0415d80bb06d60b9c147435b85061f1a193c283064d0a461e683ca83e707cc148429585060a520b1c76302c60d6a3edc131039903263ea837a81830324060801c8fb3088c16f47d780b61ea23eac3b707ad1b5e029804700390e6e36b839a8fa70f8c1ea43b984060f941dc829c87630f341d84295818e0a523e8c2c3065a0df23e7c2bd04d20bd23e6c06b00390e761ed839c87170f6c1c547cb804e032c00a808086d30a1c1b447c985060a523e3c1f105210f1e139822304750f161418290874f0f1c1e2439f874e0e7a3e2c3bf07c70f941f143e1840a087a1cac3c707290e361f0838c8f870f141e383dc864f07c41494325864e0c9415a47c1804e02023dfc027010701ac03e407f80fe001404147bd84660b7a27bc4f7095a042c29647bb8162009c06547b9841200723dbc2c7056903e607c80f700391b5e1f283d48d8f0c1c1ac46a98d9a046c36b818502ee1aa436380690f6b0d1c0b941ff83ce08e40ff47b384620b7a1efc1e703fd0e661ef83988f630d1416f47af83ce00c418d81fa8f5b046c018831b02550e4614e839107b60eea3d5c16f02d60c5419c407180e20b7a1a0c3410ac6169c19785a486830d042b6832d0ad50d0619883330b910cfe1a082f7067d1ea616580f08f4f0f041dbc3e1076d0ece114824c870f0e1c1d9435d85e60814111827104910d6e35e86c9029e1b3a079c35d06020d6a074c0f3054e03a2035c06700d60b7a3d2c0b10335) (ReplayFast.packedGroup 6 0x12c045414d81ae06520a5c2bb06f1052615d837a828f0d942ea815a828b007c4044141828205140b1815f02ba1b020a2c1410d7e1d7c0b08766828305040a2814902961b520a2c1410d9205443c04141828e053c0a686ce827f050409f82d1028e053c3a24141828205540a981590ec50506397872d02be1cca09fc13f028a0502211c09f01321c02206c507026214aa1f8c0d1003a03740dd42cd80160b321d7c3af07d20b4a17ec1bf052d0b361ff840d085610bc12d844d057e0b9417a83bf07c60eb41f8811107f610dc1698423059a0bf22b6c11107f51136219866b089911163bc876f03021cea212c00b08550fc61f8842b07ea044c1ff41a9831210940d481a2884b06240d781a285fb0c2417e834c881b10342228107084906460c8877e8a671ea416587ec893f1f8c3ef449784d2095c2f8432386461c9407286b08647038c07086d282e305ac191817086ff04ec3d5411984b60d4408c42d3840609641a882d306fd05060a0878088ff016c3eb804f01d2036c405446784b20e020aac76702aa1d7a1e9c7af01550f4616483c487330e641e842bd80621daa08cc11902b508f615e8357077e0eb41f187f904790ea601180e88723185c29985988477088c1ae82050476028c10d4243848603ca064c36b0191025602f87a88127025404986a483731aac04c86d8836f036c36e41338e2a04cc0db41a983721d1a0d3c1a70311068e0d481a303661d220d4c74d03521e4a1c1c57d020613520e7c1cf092d0e0610186e286fb1e9c18641fb88fe127c0838466823304641df404f81ba013c3d441cb83960a5c3e48239058e07ea199c00502550c9e16583a9003a013c10d416d82da15b20f8c3e3075a0d441c140bf80b60b2c0f8832704ee009410d80bf075201e43fa4207840e0872075c003001e034407542d5820e158211fc11b023a05aa0d2c2bf06f9022e13a808a82db145c08385e4807305c40b680390275068615d82bf0c0d067e1e985d1066617fa0c4c1890e961e5c0d58794831306243ac81a10f3906260cf81a50ea104661d683e3047d00d601a818902310b4639f874f02961cba14dc0af019509061b881d3092d08fe120823f05361fe2167c2cf07020fa41f6829d072a0b4408042cf85aa0b3c1c881008e2b1c9439381b90e291ede1a387d481d70b2c07547a38506205218ac3150f2300b40964383870a0a6c1c1440b84ea102a3c6c32d06bd0c1e0908306851f0a3c1bb836086f70dac1bd440984461024126478585e61f621b3c19306cd1c1e1118271100d1bc613988028587096416143f9865a0fe20f6c3b703d90de61bc828e8dbb0ab406e87cc8d670cbc3f4466f80d60202161c18d05850106020816e85670a941594625865a1faa05ac0bd0169009616580c5004914d62ea83648a07082c07c449781b21f6a161c203010e0d5416141d783a2075c2ec444b81b20402221c059015910f60c683f8882b00dc00e441380a603a205ac0f7016910463ff823a85270164078817102d6037419141f5818603a2019c2b101e100960fa80250e720a4c019440985520b7a1c3c06501590b0e1b283870481084e19682c30776084c14d87d08413037410441f783ee1e8a1d8c20504ea010a1d4c1e90f71084e1d483b104250ce61888338872709540438408867b0954043810107261022192c0ad0486029a0dbc79d036e1d42064c2bb01910c5e01887fa83ef0c5c0fb430b805a204217fc2ff06160d3201fc137027200fc192420984120cf21e9c32f0ba1085610a83d285430a8416f41cb862e0a5a045c08b015502260448800832b07541b8839d039606540e2440f822a11d2205c20504510dee1b8837a8497092c126820504fd0f663e482c707b10c1e08d81c084bb097424b42fb85f60c1a204c3550a690f7e16480bf0fe502d60cb80b486271c1c14586dc816b036c05a40458f0a1e3414587228087087c10d831307bd00060218001008903ae06e804f01d50f6e15f83da84a71874129440584b618920dac373045d06b60da81ac88070b143f3415b85c2056a1fec0690d6507ce16381f287070d44169838287f31f3c13483c305220d9a19ec2830f6d08f612b820304790b3613b866e811f0a441af400b860a0bf41fc83f10016016c02c833d0806103c047845108960c241828359087a063c1a98790811f0fc41fc800b00b6016420181070822104c2058415011e074c204408f86de09a415f87d107aa0f741f183a705ea0b341c04019855e0b7a005c3fd07f20fc400c830505fa004c19c866f04ea09dc005808f014d0ff61fc83fd081e0c241828359080a112c21e845106a606343c84405820e1014208841308161054134843b831a1f1a207c40f020e140c209440f8886112a201c43b020e100a1fec1e703d20b2c10e43f78de21ea21f8c3f1020e04141fb43f1881e04341f843f987fa042c08383f88cdf079c0f4805b0596086a335c10708250ff61fe8103081d08a604482290491056e15c82f48287056c0a146678cd619bc33d81810ccd19be0bb866e8cd71a24335817b0ce920a6006807c83ff00ac18b81fe904f000c002808e894f115408984a688a7041c0858452904b01a43da4823860205ca337c1750cdd20860048080903f00a43e1464f903e195c32d81810c9d207e40f866b030a19ba40fc183030e1a220b4c31502d2)) (q (ReplayFast.packedGroup 6 0xcac40281d6807f0b2401f8647034f18642e285f701a60a4c2f2403f807e0b2414981d70d36091c0d3403f85920a4c164828303ae0d6c01f41a786ca1c2203bc4ef09b20c841c3810100ee05261de830b052d01de26c832109de0e1c08081d10292139403b801b0e11052619084ef09b20e1c080828303a21d3434d8429089a060c38487bd03be054203ac1bb034e06ec0fc802500ea0414251848f06de095c0a4407580ea128c247836f04ae0744080837906c906ee2408589004a07e403a85c50b2e0dbc1c3814983a20404164869b0f461c22091c2730446140c3c240b181621372012c5c7004a13c206ec0790376036c06e8398804b1834325802502020f2c1db83d70292186a012c105094a0b2418982e30c6e0ba403b86490c6e192c3068123004a186c0e887090102102c31f8255044208b41d583ad072617e2091c2c90526048a171c2c906261144227860d017e0ebc03c82e302450ebe22780bf05920f1411a84430247192c324862d065a179c19f81230ead0e6e08284a284af0e1c0e7c105091d00fe34d803f067e1d943cd86b504ad034e1b981b501a6073a1cac28504350e1e0e880c886cb1dfc0c1874c86670dbc11787d30d650b8e02c83df098e1ff20a2c259065a0512169c203053a0eba064c2e7017603220a2c35106ca0f241d683e305a5028e0518144859f0bbc167428583ce11fa0dbc2af036d08ee13a823a84f70bcc2044209841203e212bc3910bea04c42f142418d0a00fc3af40f181ba011c07841fb866605ca0b0c25709c50406080854d0a9615440b084c904c60b8c2a782bf05ea0efc1f1852f036a1482080c10103f617040b085bd099216542df82bf0f8a0efc1f181b50af508ae165805b076107ee083810083670cac142410183f606cc2dd861501ea19040b084c90456181c32285bb01b203d42f9833d0c72190c1b985bb01b207440da83e907da0eec1ca87d10202189c042805b04ea02aa115c6450c82111c0d98053089202d42dd80d902c213242f9833d0c72022432181b507d20e7412085e100b202ac11582750c4e063426d41f5870e02aa029c05303e908ae0d981610992093c11582cb00b60814205847f043507ee0fd8113095d08ae131825f0c4d06ce1e6822b0365092e125827a84570e6c22c4161884e08ac0b0854b0c8216ec07a86450c860dbc2f9822f0c2a0fa41f680d9020a0e741ca81fb048204042f08085010e016431c82730155109e1158161084d06460e98190895f04142dd442789d211642a5436181120d720b0c161084e132427d84cf0a5e15442a7854d057e14841a981b507d20fac1dd82910d66144402c84af031a0d82257c32b065a14e413b8532884f13240b08427020e1702213c107084e1652214c1d103c61dfa213c5bd0b7e0b9408981fb0af60afc1b98429084e0d4c18f824f04d2096c2d085b1059608ec205847e873301e43f2416187320e6c0b04399873212ba267c10d03f513262a18633020e16aa142c05b050903160628412898f03141f844458416088c246424785061ce433741eb888a091c0bd81ea848f091c3aa44b78f5e1af405344b38206144a246c003001a0202244c7710e0605fc3c4446982f206143bd4247888a05dc3a141eb8ef205d43c341e983d207ac12382cc882b01a420a445d8222042c2794459820616ea226c44d0e9a1dd40ba877e889b11343b481810e6d11360bd81770e7d10ae395872d02ee1cc2183c3070eba05d43b04307830205ec3ad401b8f96072a004c009003603341834017802e2082211c77308461c3c0bc877c884706140bb86f6802b0054344865702fe19d200ac0150cf60614329401582f205dc32d4007802a001c0404415803e02021f2c1ad09ed0f8614182de879b12bc27d810b0a950e6e0888399820e131a1bdc4cf020e0dea1c1c3830a450346007800301a10dee08584b686f30b24189436d84ea0f9218ec31d01c2038c362431d8d5a039438e4313877a0f12187c005102d0c0e011812685b30c0c36342a185b211c4150856885b30b64082810709110b6622e810d0a250b56114850e85a30b5428442bb8abe041c28342a1821a044c279428585961fc2137c003024a05c2135c3cd06bd01ae03587c084cf0bdc25941b38366131a0fcc1f9099106be08881030b8506b60d781ac848b040c0fcc107020a11620d9c10709d106be081810709ad06b625e81110b11043e08784808357044c24241a9820e106a0d3c1050919065600287f682c70e6c1204161821613ea084c10908d103be08f8287050a0d1c18c830c806b065433281a70352197c0ca8665035619cc14182ad053e19dc34181ad02c619f4145830f103e00d407784eb031a134a01ac13d0356069c0ce8673032a199408d816102d2059432e86810ce20ddc01a839906d9058e0b181aa835b038c33b41ab8ce619e40c2865083530b6c31841a785120a1c16d819b03c1068e156829f01e100d618e8034832b19e40c0867283130b64141841103f1058e14181fe82c3007c142828900ca10520afc29f0541057617b82f906b1053e0a7824682b309ac137862082ab0b2c02f83e082a7054c13382630929054e249826f0c3d053e17982a9048a0b7a099c133029e06b438b81b30e5105460a881a3031105460d381a8829f04cc0d681ab035e1c62050c3130dfd022e05084228097) (ReplayFast.packedGroup 6 0x6241e3412f8c06097c006c60b065a183421d85e88007002c006800281cf05bc18a816a8017002c07381e707a21094083856d0849006e0f1801a81cf039c005c00b07fd039e0108424808305340e68403016e04bc195804101cd054e0bb86db05161bca0a5c18502fe1c6c145876c828f14341318514822b09a4285410f81ea112a064c115021e125406484a0826311bc01084a481a30414068412988d6041c250411582b2054c31482610c69044e38b875305161d62019c2a3006503f607e870482130b04162855480af015c05380ad04ea209a068c10d0aa5027e068809f03ed0346068855481b71794010851681a311b408685008197125c28e40258196009205dc0bb095213ca065c453048a042425840c3837206bc27640bb83621174259409b8226120a046c1630d65009608a802509f901560cf85d70c1e0cc4300404b84d2084a010c113001304040048021020e11d4242809b08ed0086083800902020b94010804b017601541b5809b07b60e442ce825b04d20dbc2c982510366052a02ac2e50b360ae42e485cd06e610c42c08353063e093c12d82690b6e169c205820500b60b2c1ca404b8202002401082b905ca107420d858d0b161d042c7804b0abe01643fe830f01a215c40b88353005a0c7c00e826901b61f5c128404b8b0a0ae435983d507c606d42b840218222094c0ab4009820e002424380090252002408081070041004e061801301d1008615c82e5090a0dbc1238477004211c41f983f508e60d4c18f824f04b6098c134847d08f611e4179870706ba0254027815505b20574046806d055a0cd41be40218d660f541f181b508e5002600481070b96133405a805302020ae4172802100b208fc2c185cd086e012c2d4804f003a063412a840b03ea0f0c2dc824f05220d541b1404b831a0fe2010c4cd016a014c08082b905ca17342ce8371086a10dc2b786b303a60cbc1ee81a503be0e9c12785a904aa0a141934009820e0022009c0230042071a004c10105720b940048053016a012c1b98055002610b4217857f019615ac02c87fd016e04c42d2804f003a102c0fa85b5049e0d5c18f4131885e10b41e0823d0b5a1bc42da40cb8afe0dcc0e98131027a15fc06582cb0fae0abc0c5824081970d0419f81a50ece093c35e83d280270ae4029805506e6032c00981ab082d004e02982b9028e01643fe80b70026063c1a9831f049e096c13480ab03ea022400e804f0b3d063e15c818f0aea013c00e840b03ea15e412781e986a20c7a0c7c2b904d20f0418f857706a21bc42bc401380260c1416681e904ea0dfa0a3c55d08320d4c18f825b04c609a42b3856506c2158a065c37305721acc0e9832f07aa077c0d283e3049e096c13181b5044a07a42bc857706c215d202ac3730b9210cc218858106a60c7c12d826304d216dc2d783610b4d012e02982b90722107c2cd84210ae60dbc1a9804b0ac2016418f824f04b602ac04485928097108420f832f031e051c06585930b2202241ae822a8013040415c8009022206e40ab8321022212fc1fd82e509760d4c199831f0972096c131826900aa08b426184c10816012c00e82578512048a12ac7cf05ea16a412d840b0b71094e25e809b097d09462c3809b0b21091e0888454845b044408384c483d30c14184835903d1089609087e281971f3c13483310a69003e2ea86248007000c00780ca82c3089412d8160844b139c13484de83bf09a419681a48173089c05c41cd83aa0732067c0cf03bd054e0488152832b11140ca4221852a0de2065c3f10195083e183842a83ef0e6c2e241cf8a62073c2cb405580aa09ba076c15f01d906e60dc848b09fd06e608384b48357016411f414784b60d540a34115894e0454088845a813f041c0d5409b86e20e1a04bc32d04be07da049c097012606e204bc09f012e026c35041f983f2026c04f86a683f31b2404c86fa839b0dc40e6409d81161b3404e86a4835f06bc2a941df84a618a431a82510c75075e3bb871f05161df2067c61d019d01d61a98074830719b434381830cb106ee36f870b05161c3a0cac003105104a60838482824f04a409382f9073d054e1368152827304e409b82f7000604aa0c8c137027200344114063801a0014031410f821e05661328158821f043c131825c821f126c134849281ff01d41a883530a3d033e202862304be18ba064c25f093100fe0648353007d032631f83550bf101f627f8501065a13e203ac55b0a520d542a4402580ea07e200dc02501be06b4012807d01be033c064801b004e08e4119829b01a7057c1e240c980fa009418580df032a1ed40be40b9844a05ca03ec025017201f439180b902021ca41b58647031a17da03ec723052e072c1de86df03061c5a030c01f00c201f203ac103021d00fe1a885ee804b00fc2fd8609004a174c0c8860a804b00fc03a84d70c12162401285fb06e603d421f84410ffa016405b85e9045e0d4c0c683e70f161a1c1c680f301fe0c943018027024501de1818127005a03a201fc075004a01dc01f8379020203242e286190bee191c06985e5034f0c2c3fe40c986de0f2c1c383b507220f8c11785ea807f00fc08082e70176032432385c50c3203641b9828105de069c2fb82b7059606340da80d30c560f9c1f485e5076e0a7402c828d041e1b2a064c0bb05ce0dbc1b5814b0192))) (q (q (ReplayFast.packedGroup 6 0x31e06380db0645031e063832281b70c740bb872101ca1aba063c31d01c2038c0bb86c8818b03143d8869102ee19fa062c03502ee1a3a041c08302de031c01381bf004a012408d8125011102d61c283eb05221e3427081030b4501861278061001608a403c80ce8107009c0df8125023604d40444027818a05f4013805b0cce02d404140c582fa009c02d86670f7e0312042c7b10f7a0d32013c085038e02140e1817d004e016c333866f03ba1ef2042c0db0109011602281d702ea044a06dc17d000203660ce81510f7604ca05dc81d038e04cc1f2405980b202ea062c1330189035e29d8495020a168a06ac49500421182068c1fd0a660332065c46308f6041c24c40c5838e03aa060c105021a14ea05fc09f05420cbc03440b782ee1c0a05ac01f004e03a2048c11d0121025e1068096816303fc03440a1861605f204dc1bf06150246032803d0011022600e81e0810f1a4c34a82de810b00041f2407180e2151412c853a80e309a412d853680d301a403884fe80d301c4042811100d2132a042c5c300e301c40614077837e0152020c04101d901d616d82d700ce1efc3ee80e880e30004068812880d3000404d405b806a016c0bb81750cd9016e343817b0cd101660ab832f0185015e02b818502ee1a8a02bc6a502fe1b0a02ac42300aa01140dd81790e3e0a2c3bb40558296054c050404b82720c6440f812b103200b402580e90176015c19f814080a70e0c01084f4809703a4012400b80161bf2023c00b0111010600581b6805f002c193401d801603e200dc00b066d003e00580c0801b002c186400980160072001c0010aa612c42aa8557021214c41b780d700060fa4117852280070e741c583bb03aa0102000c00b0036002402c81a30ffa02dc11f800d01be02440018053052a0404017804f01e20adc023848d0246012c00085270a4614a4292851f07720b8406581e8800303cc02a8075031a1e0c3c586d103ca0e8c1d283a107120e5c0ec8001022e0b8400787ce80ab14f42a985590ab6151c17083b90479012e07982810042012c02a83910c8e18a431d86490b860fbc101808701b20b3a02ac2e7007e06343c1878b01f6015430c86110c26051430d405580aa171431e862b01b2119a02ac18d00aa06d42e3862d0c7e0cb4161405587ce0fac1db8291051d012e2fb857d0bf217d42f585ed0bde0fbc17880d905a5011e005800901e20adc027801b00060a5408082810ffa02f402c823f00a602b4053824f010a090c044803d02de0cac023802100aa00fc025835f0afa17e42f585ed0bde0f2406c82ed06de17da02ac0550721012e0c6803f01fa1e2a023c0470772016c03482e102b6012c1df853d0a6e07c42a040698aa610ec2ab405b8a4614a429281190a3d012e02585530ab608f42a3404b831a0fe426d8556808f155429f85590a4e0b8421e402f801600243fe801b000602f40298059047e05c407c801d037e01a40f0401b833a049c004c00d0036002428981010b9e00bc02385db0bc6173c0c680db09b6179a023c00d0872178c165805b0fae03a401985d90ad202dc02385df081609d41ca404781ea0354173808706aa0cf4370810f0bba0a641c781ed01cd00be00680090872144c00d824f005e0b2c02d8033043607d4142402f849e00342f185db00ee09642ef82230416002c006843900e2000c02980b507321042004c01b0202003401082b905c2145428480db06e21464282835300120c7c16581148013006c010800d09e6142428c840101b60dc428a80d902020b8415c82eb050202440da835307d20c7c14e800904b609a4100850f0a1602c4142823a8037003414a80030096006c168800d052a000c023804b018a006c172812f02da15ac2b7836f03a2077c2b1805b017e07cc1ef802e8097011c00685130a12145414a80030592146428b82bf03a214140da83e907da012c1d3850b0f8a02fc28640478242046c02380c7038102c6127825b05a901de2ed85dd04be178a004c009028d003609e800d00ee014c3e140558bea154c2e186490c5218ec07a80d906ae0e02006c0550006014c0e1822503b6002c09e817d036e1f5c19f813f0d7a003202ac00b033a0544099805503b61e940be82fb01ba02c2097c10700e1039e15882a70fdd01c60ce801a80d301a4073403b80160abc156803b01f201c400e411f8d161a5c33040eb901e115c20784bc81cf0044053408d835a12b203dc11f023605f2023c04700ab046c0908150808f101c0d4843e8023002c08f880c801b04dc25b803d091a08dc0554003811a01540068003008e004202ac05b00b20c0c02a833f0e79011e08e807b026d004607480e700ee199c0be820f034601ac11c80eb07a20082001c011008e000c074412780b208fc03d40eb881a146a046c00d023e01ec04680eb0f6e029a075c191024e01a40b982f906020cec0a182ba811b047c03d812700b60cfc02a88250dcd01ee3fe80590006039c0b8813b05ee1e42006c6090b12182c00685fd087e01ec05f80eb034202340d38812811b17ec305805b02e2174c04685e880f714b4301800d0bfa17ec06c80f50bd20db419e8604805f002c13382fb069a0dd40cd834703c20b5c104400d801604bc106843f001a18141398223041600bc1cc807b04ad00be1e3814d005e104a006c25900190536005812304e6) (ReplayFast.packedGroup 5 0x10401e80070072026c0e58239046600a4377881f0632002c03280a309a205bc034834902be040409080530332065c01d818d001a047c02382b4801700e401e8007046e1bbc40f812100aa01e40558197001501560128041807200f40148007013608cc090804080a308c411a87b307c2004420840478cc61a64145868c808701a402180708073076c01c4005800a1ed40164039807a00b4408804705fa00e40804047800e011400a81dd0f65010e0888160807b076c0134035844e0f82018c26b0709007e00f8183030a061c33440118086011c154829f043e00f40188283062e0c6c08d828705120aac3d6805102ca00d4008834706ba01640064047807a0a0c11a8316808700f43d68035066a03ba01ac283006a07fc021403d800e00f413882a905560a7c023831900aa087440c804302ca00d4077805981e60ca202ac319008600d40778347066a07ea023c2370079011601a8043808619640bb8654808705fc0bc8686807b0aa414f821b02d2086200fc01f030500e603b817c805700ac37440338dea02dc386402b8dd605dc376401f8caa06043264007803e0d1c1a683110d72099c00386e70056016400080be80570c4401c401f84ce0bec17f800702fa0c64025800d06860d1400f8025006600b401e802a805b05f415e8031005a0154080403d804a05f4096803d008602cc05781c48087010c08080cd00a9010e02183c4807b085c10a80a702de00f400e404385460b1c13c8047049900ce003801505f60bfc133817d063200341a287b107c20a2408083170fc20152015c2fb05fe099c0be8319001a0d141a180a9015a00dc011805d003a00ac0a780ce803f0bfc003817d009601a41108101062e015401680a1017a06fc00f804d011100ae062869f0d3a1ec200fc001013e012c11082fb05fe099c18c800d068a0d0c00381a30066007c19c82cb012a013c02182af0012092c03687b0803f0c5c080800107ee032413f86a90116032c06a81ef012d005e0348355016208b401f400780fe00ac052826705f6007c0408067082a000400b8045000e017440f8026808b07ac18c8169001a031402240078056007c040807f0002018c00b8007019e018417982a90cdd01163d0879f0f320ddc0ab402b805600a404086d706320d0c022806705e60ecc02dc2a90109011601580290dae01fc40f80ab0dde099c00b83fd000212341278069027602240b781bf06560f64063804509e2135421d84ee808b0404034815b00420f0c058808e8057209403f80010cce016c337806b0396036401581c70202023402280db030205ec39a40db81b6038435d828b0d6d036e38981770e21)) (q (ReplayFast.packedGroup 4 0xdbc16e8007082200a4127803106a6117a004c00b004e01ec14a81c30026001c1a5849f038a02f40088015008a002416e810100d200040c98019082200a4127803306ce059c0b483cf03f200f41d3809902b61be401581c9039d0066009804f00390026000809f00d2001c02882df037a1e141138009005e013401480190326027200cc4910262035400c825906a200c200cc49d00421192008c00b000e0d2c24f801303860a540348027000202e43da806f00e6027c01f8131092201040088019012901062088029049e09f4018834f04f500fe0008093032605a402f8029010d00ce0198469091100f602b86ca807708d40684029813e0cb406b80d50182008403e4027904a009c005800100ea0782013c825004e002c37781c502ae207c014811b0186009400382370472078404480f70092065440d80ab06b602440b7832b0072000c1bd8043002f0dbc01880170dc9000e00183ef0b8e168c01f85b304b202d201cc0f302ae030c012803900060e0c01f8103031a1e3c27084f10f8e0844368403982ae030c1bd8043020e042c21d84aa800b002c00380b9007208d401d8005102100ee00081c50f6a207403980d280731edc054400b83ba002c0038039046e08cc01e86ef06320bcc01d805b049100ee0ca8029024201940cb80088017) (q (ReplayFast.packedGroup 3 0x1ec005802d1022071440d80888007009c004864f000e000c05c801307c100260018001004e00140124003804e05f40a48007004e05f400a800100f6002c0128003015a02a40118037038a007401a800e8007001c013817d00020094061831900f6002c127823504ee09cc1e282a502ae0d24025829706d20034041832b02d200e4001801706f500060138001002205f4004801380e61ed2004c00100120046408830b07510026013800702fa007c32780b905bd0006005801103c2001c005802700f60d2c1a48295038a004c24f80bd003601a400080090031006e02f82cb05660da4006801b0076081a00cc09f0262) (ReplayFast.packedGroup 0 0xe1ed40018001004e009400280ba800f009c001800102fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11684 : (runProg 6 (evenMask 217) (s11684,get4 s11684 0) p11684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h22 h78 h88 h92 h93 h96 h112 h118 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u126 (R u96 (R u93 Z1549 93) 96) 126)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u96 (R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94) 96)
  have u128 := (R u96 (R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u122 := (R u128 (R u126 (R u118 Z3195 118) 126) 128)
  have u110 := (R u128 (R u126 (R u118 Z3198 118) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u31 := (R u95 Z1572 95)
  have u91 := (R u96 (R u95 (R u93 Z1599 93) 95) 96)
  have u87 := (R u96 (R u95 (R u93 Z1600 93) 95) 96)
  have u79 := (R u96 (R u95 (R u93 Z1601 93) 95) 96)
  have good : Claims4 f s11684 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1784,(R Z4126 u78 78),(R Z5622 u124 124)⟩,⟨(R (R Z298 u78 78) u86 86),(R u45 (R u43 Z2103 43) 45),(R (R Z4779 u79 79) u112 112),Z6430⟩,⟨(R Z750 u31 31),(R u113 Z2511 113),(R (R (R Z5070 u78 78) u79 79) u124 124),(R Z6976 u88 88)⟩,⟨(R u22 Z1106 22),(R (R Z3234 u31 31) u64 64),(R (R (R Z5232 u79 79) u87 87) u124 124),(R (R Z7647 u88 88) u92 92)⟩⟩,⟨⟨(R u65 Z63 65),(R u45 Z1892 45),(R (R Z4208 u79 79) u91 91),(R Z5792 u120 120)⟩,⟨(R u16 Z371 16),(R u107 Z2227 107),(R (R Z4894 u112 112) u120 120),Z6713⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2604 113),(R (R Z5109 u78 78) u87 87),(R (R Z7228 u88 88) u92 92)⟩,⟨Z1309,Z3583,(R Z5279 u79 79),(R (R Z7785 u94 94) u122 122)⟩⟩,⟨⟨Z141,Z2021,(R Z4452 u112 112),(R (R Z5853 u112 112) u120 120)⟩,⟨Z495,(R u43 Z2249 43),(R Z4928 u79 79),Z6801⟩,⟨Z991,(R (R Z2680 u120 120) u124 124),(R (R Z5164 u78 78) u127 127),(R (R Z7425 u88 88) u94 94)⟩,⟨(R (R Z1354 u92 92) u94 94),Z3759,(R (R Z5302 u79 79) u127 127),(R (R Z1354 u92 92) u94 94)⟩⟩,⟨⟨Z189,Z2062,(R Z4759 u78 78),(R Z6186 u88 88)⟩,⟨(R u16 Z576 16),(R u45 Z2330 45),(R Z5024 u112 112),Z6933⟩,⟨Z1008,(R (R Z2862 u54 54) u64 64),(R (R Z5196 u79 79) u91 91),(R (R Z7503 u88 88) u94 94)⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),Z3875,(R Z5403 u112 112),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u107 Z1819 107),(R (R Z4144 u78 78) u91 91),(R (R Z5643 u112 112) u120 120)⟩,⟨Z330,(R u109 (R u107 Z2141 107) 109),(R Z4794 u112 112),(R (R Z6460 u88 88) u94 94)⟩,⟨(R u16 Z782 16),(R u113 Z2516 113),(R (R Z5076 u78 78) u91 91),(R (R Z6992 u92 92) u94 94)⟩,⟨Z1154,Z3353,(R (R Z5242 u79 79) u112 112),(R (R Z7655 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z67 65),(R u109 Z1931 109),(R Z4232 u79 79),(R (R Z5807 u112 112) u120 120)⟩,⟨(R (R Z403 u80 80) u88 88),(R u107 Z2232 107),(R Z4905 u78 78),Z6725⟩,⟨(R Z931 u86 86),Z2626,(R (R (R Z5114 u78 78) u87 87) u127 127),(R (R Z7263 u94 94) u122 122)⟩,⟨Z1316,Z3654,(R (R Z5284 u79 79) u127 127),Z1316⟩⟩,⟨⟨Z173,Z2044,(R Z4676 u112 112),(R (R (R Z5865 u112 112) u120 120) u127 127)⟩,⟨Z505,(R u107 Z2272 107),(R (R Z4932 u79 79) u112 112),(R (R Z6819 u88 88) u92 92)⟩,⟨Z995,(R u126 (R u118 Z2768 118) 126),(R (R Z5177 u78 78) u127 127),(R Z7435 u94 94)⟩,⟨Z1362,Z3826,(R (R (R Z5307 u79 79) u120 120) u124 124),Z1362⟩⟩,⟨⟨(R u65 Z226 65),Z2066,(R (R Z4763 u78 78) u112 112),(R Z6302 u88 88)⟩,⟨(R (R Z612 u80 80) u92 92),(R u45 Z2338 45),(R Z5042 u112 112),Z6946⟩,⟨Z1031,(R (R Z2942 u122 122) u125 125),(R (R Z5203 u79 79) u112 112),(R (R Z7568 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3883,(R (R Z5516 u87 87) u112 112),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1850,(R (R Z4176 u78 78) u120 120),(R (R Z5675 u91 91) u112 112)⟩,⟨Z353,(R (R Z2202 u110 110) u122 122),(R (R Z4848 u91 91) u127 127),(R Z6472 u88 88)⟩,⟨(R u16 Z790 16),(R u118 (R u113 Z2549 113) 118),(R Z5082 u78 78),Z7189⟩,⟨(R u22 Z1214 22),Z3463,(R (R Z5249 u79 79) u91 91),(R Z7679 u88 88)⟩⟩,⟨⟨(R u65 Z71 65),(R u118 Z1975 118),(R (R Z4242 u79 79) u124 124),(R Z5819 u120 120)⟩,⟨(R u65 Z440 65),(R u107 Z2239 107),(R (R Z4916 u78 78) u112 112),(R Z6755 u94 94)⟩,⟨Z941,Z2647,(R (R (R Z5133 u78 78) u91 91) u112 112),(R Z7402 u94 94)⟩,⟨Z1321,Z3684,(R Z5292 u79 79),Z1321⟩⟩,⟨⟨Z177,Z2050,(R (R Z4708 u112 112) u127 127),Z6050⟩,⟨(R Z510 u78 78),(R u45 Z2308 45),(R Z4947 u112 112),(R Z6826 u88 88)⟩,⟨Z999,Z2795,(R (R Z5182 u78 78) u127 127),(R (R Z7451 u92 92) u122 122)⟩,⟨Z1417,Z3842,Z5343,Z1417⟩⟩,⟨⟨(R u65 Z233 65),Z2076,(R Z4768 u79 79),Z6350⟩,⟨(R (R Z616 u80 80) u92 92),(R u45 (R u43 Z2395 43) 45),(R (R Z5050 u112 112) u127 127),(R Z6962 u94 94)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u43 Z3009 43),(R (R Z5222 u79 79) u87 87),(R Z7573 u88 88)⟩,⟨Z1768,(R Z3980 u78 78),(R (R Z5568 u87 87) u120 120),Z1768⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1884,(R Z4192 u79 79),(R (R (R Z5699 u91 91) u112 112) u124 124)⟩,⟨(R u16 Z364 16),(R u43 Z2212 43),(R Z4878 u112 112),(R (R Z6488 u88 88) u122 122)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u118 (R u113 Z2555 113) 118),(R (R Z5087 u78 78) u127 127),(R Z7200 u122 122)⟩,⟨(R u93 Z1287 93),Z3498,(R (R (R Z5254 u79 79) u91 91) u120 120),(R (R Z7735 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z117 65),(R u118 Z1988 118),(R Z4294 u112 112),(R Z5838 u112 112)⟩,⟨Z471,(R u43 Z2243 43),(R Z4921 u79 79),Z6788⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z2675 u120 120) u124 124),(R Z5159 u78 78),(R Z7414 u94 94)⟩,⟨Z1325,Z3716,(R (R Z5297 u79 79) u127 127),Z1325⟩⟩,⟨⟨Z184,Z2055,(R Z4746 u112 112),(R Z6066 u94 94)⟩,⟨(R u43 Z531 43),(R u109 Z2322 109),(R (R Z4997 u91 91) u112 112),(R Z6889 u88 88)⟩,⟨Z1004,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z5187 u78 78) u120 120) u124 124),(R (R Z7459 u94 94) u122 122)⟩,⟨(R Z1439 u32 32),Z3860,(R (R Z5358 u91 91) u112 112),(R Z1439 u32 32)⟩⟩,⟨⟨Z277,(R (R Z2096 u112 112) u120 120),(R Z4775 u79 79),(R Z6414 u94 94)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2507 113),(R (R Z5064 u78 78) u79 79),(R Z6971 u88 88)⟩,⟨(R u22 Z1098 22),(R Z3073 u64 64),(R (R Z5228 u79 79) u87 87),(R Z7599 u94 94)⟩,⟨Z1779,(R Z4052 u78 78),(R (R (R Z5580 u87 87) u112 112) u127 127),Z1779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z1789 43),(R Z4128 u78 78),(R Z5627 u112 112)⟩,⟨(R (R Z299 u78 78) u86 86),(R u109 (R u107 Z2129 107) 109),(R (R Z4780 u79 79) u120 120),(R Z6442 u122 122)⟩,⟨(R u16 Z778 16),(R u113 Z2512 113),(R (R (R Z5072 u78 78) u79 79) u127 127),(R Z6977 u88 88)⟩,⟨(R u22 Z1107 22),(R (R Z3235 u31 31) u64 64),(R (R (R Z5234 u79 79) u87 87) u127 127),(R (R Z7649 u88 88) u92 92)⟩⟩,⟨⟨(R u65 Z64 65),(R u109 Z1918 109),(R Z4220 u79 79),(R Z5797 u112 112)⟩,⟨Z380,(R u107 Z2228 107),(R (R Z4895 u112 112) u124 124),Z6718⟩,⟨(R u22 Z894 22),(R u113 Z2605 113),(R (R (R Z5110 u78 78) u87 87) u112 112),(R (R Z7229 u88 88) u94 94)⟩,⟨Z1311,Z3601,(R (R Z5280 u79 79) u112 112),Z7818⟩⟩,⟨⟨Z166,Z2032,(R Z4604 u112 112),(R (R Z5854 u112 112) u124 124)⟩,⟨Z499,(R u43 Z2250 43),(R Z4929 u79 79),(R Z6806 u88 88)⟩,⟨Z992,(R u118 (R u113 Z2708 113) 118),(R Z5166 u78 78),(R Z7428 u88 88)⟩,⟨(R (R (R Z1355 u92 92) u94 94) u122 122),Z3761,(R (R (R Z5303 u79 79) u112 112) u120 120),(R (R (R Z1355 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z191,Z2063,(R Z4760 u78 78),(R Z6188 u88 88)⟩,⟨(R u16 Z577 16),(R u45 Z2331 45),(R Z5025 u120 120),(R Z6934 u88 88)⟩,⟨Z1009,(R (R Z2864 u54 54) u64 64),(R Z5199 u79 79),(R Z7507 u88 88)⟩,⟨(R u22 Z1536 22),Z3880,(R (R Z5408 u112 112) u120 120),(R u22 Z1536 22)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u107 Z1828 107),(R Z4156 u78 78),(R (R Z5644 u112 112) u124 124)⟩,⟨Z333,Z2175,(R (R Z4821 u87 87) u112 112),(R Z6466 u88 88)⟩,⟨(R u16 Z784 16),(R u113 Z2517 113),(R Z5079 u78 78),(R Z7002 u94 94)⟩,⟨(R u22 Z1202 22),Z3434,(R (R Z5243 u79 79) u120 120),(R (R Z7657 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z68 65),Z1943,(R (R Z4236 u79 79) u112 112),(R (R Z5808 u112 112) u124 124)⟩,⟨(R (R Z404 u80 80) u88 88),(R u107 Z2233 107),(R (R Z4907 u78 78) u87 87),(R Z6736 u88 88)⟩,⟨(R Z932 u86 86),Z2628,(R (R Z5115 u78 78) u91 91),Z7398⟩,⟨Z1318,Z3671,(R Z5286 u79 79),Z1318⟩⟩,⟨⟨Z174,Z2046,(R (R Z4696 u112 112) u120 120),(R (R (R Z5867 u112 112) u124 124) u127 127)⟩,⟨(R Z506 u78 78),(R u107 Z2277 107),(R (R Z4933 u79 79) u120 120),(R (R Z6820 u88 88) u94 94)⟩,⟨Z996,(R u126 (R u118 Z2777 118) 126),(R (R Z5178 u78 78) u112 112),(R Z7442 u122 122)⟩,⟨(R Z1383 u31 31),Z3829,(R (R (R Z5309 u79 79) u120 120) u127 127),(R Z1383 u31 31)⟩⟩,⟨⟨(R u65 Z227 65),Z2067,(R (R Z4764 u78 78) u120 120),(R Z6304 u88 88)⟩,⟨(R Z613 u80 80),(R u45 (R u43 Z2383 43) 45),(R Z5043 u120 120),(R Z6947 u88 88)⟩,⟨(R (R Z1036 u88 88) u92 92),Z2962,(R (R Z5204 u79 79) u120 120),(R (R Z7569 u88 88) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3884,(R (R (R Z5527 u87 87) u91 91) u112 112),(R u113 (R u65 Z1723 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1858,(R (R Z4180 u78 78) u124 124),(R (R Z5688 u91 91) u112 112)⟩,⟨(R u16 Z355 16),(R Z2203 u110 110),Z4868,(R Z6474 u88 88)⟩,⟨(R u16 Z792 16),(R u113 Z2551 113),(R (R Z5083 u78 78) u112 112),(R Z7190 u88 88)⟩,⟨(R u22 Z1217 22),Z3464,(R (R Z5251 u79 79) u91 91),(R (R Z7688 u92 92) u94 94)⟩⟩,⟨⟨Z87,(R u118 Z1979 118),(R (R Z4244 u79 79) u124 124),(R Z5823 u112 112)⟩,⟨(R u65 Z449 65),(R u107 Z2240 107),(R (R Z4917 u78 78) u120 120),Z6779⟩,⟨Z959,Z2648,(R (R (R Z5134 u78 78) u91 91) u120 120),Z7406⟩,⟨Z1322,Z3686,(R (R Z5293 u79 79) u112 112),Z1322⟩⟩,⟨⟨Z178,Z2051,(R Z4733 u78 78),Z6052⟩,⟨(R Z511 u78 78),(R u45 Z2309 45),(R Z4973 u87 87),(R (R Z6839 u92 92) u94 94)⟩,⟨Z1000,Z2796,(R (R (R Z5183 u78 78) u112 112) u120 120),(R Z7454 u94 94)⟩,⟨Z1422,Z3854,(R Z5347 u112 112),Z1422⟩⟩,⟨⟨(R u65 Z237 65),Z2079,(R (R Z4770 u79 79) u87 87),(R Z6402 u88 88)⟩,⟨(R (R Z617 u80 80) u92 92),(R u109 (R u107 Z2419 107) 109),(R (R Z5057 u78 78) u79 79),Z6964⟩,⟨(R (R Z1091 u86 86) u87 87),(R u43 Z3018 43),(R (R (R Z5223 u79 79) u87 87) u91 91),(R (R Z7576 u88 88) u122 122)⟩,⟨Z1771,(R Z3982 u79 79),(R (R Z5572 u87 87) u112 112),Z1771⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1885,(R Z4202 u79 79),(R (R (R Z5701 u91 91) u112 112) u127 127)⟩,⟨(R u16 Z367 16),(R u43 Z2222 43),(R Z4879 u120 120),(R (R Z6536 u92 92) u94 94)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2558 113),(R (R Z5102 u78 78) u87 87),(R Z7215 u88 88)⟩,⟨(R Z1304 u91 91),Z3572,(R (R (R Z5255 u79 79) u91 91) u124 124),(R (R Z7736 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1991 u110 110),(R Z4296 u112 112),(R (R Z5843 u112 112) u120 120)⟩,⟨Z478,(R u43 Z2245 43),(R (R Z4923 u79 79) u87 87),(R Z6791 u122 122)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z2676 u120 120) u124 124),(R (R Z5160 u78 78) u112 112),Z7417⟩,⟨Z1326,Z3719,(R (R Z5298 u79 79) u112 112),Z1326⟩⟩,⟨⟨Z185,Z2057,(R (R Z4751 u78 78) u79 79),(R Z6068 u94 94)⟩,⟨(R u107 Z542 107),(R u109 Z2324 109),(R (R Z4999 u91 91) u124 124),Z6904⟩,⟨Z1005,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z5189 u78 78) u120 120) u127 127),(R Z7489 u88 88)⟩,⟨(R u95 (R u93 Z1503 93) 95),Z3861,(R Z5385 u112 112),(R u95 (R u93 Z1503 93) 95)⟩⟩,⟨⟨Z286,(R (R Z2099 u112 112) u120 120),(R Z4776 u79 79),(R Z6416 u94 94)⟩,⟨(R u16 Z674 16),(R u113 Z2508 113),(R (R Z5067 u78 78) u79 79),(R (R Z6972 u88 88) u92 92)⟩,⟨(R u22 Z1100 22),(R Z3075 u64 64),(R (R Z5229 u79 79) u87 87),(R Z7600 u94 94)⟩,⟨Z1780,(R Z4056 u79 79),(R (R Z5593 u91 91) u112 112),Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z1815 107),(R (R Z4136 u78 78) u87 87),(R Z5633 u112 112)⟩,⟨Z300,(R u109 (R u107 Z2139 107) 109),(R (R Z4781 u79 79) u124 124),(R (R Z6454 u88 88) u92 92)⟩,⟨(R u16 Z779 16),(R u113 Z2513 113),(R (R Z5074 u78 78) u87 87),(R Z6979 u88 88)⟩,⟨(R u22 Z1109 22),(R (R Z3236 u31 31) u64 64),(R (R Z5235 u79 79) u91 91),(R (R Z7653 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z65 65),(R u109 Z1924 109),(R Z4228 u79 79),(R Z5798 u120 120)⟩,⟨Z392,(R u107 Z2229 107),(R (R Z4897 u112 112) u127 127),(R Z6719 u88 88)⟩,⟨Z923,(R u113 Z2616 113),(R (R (R Z5111 u78 78) u87 87) u120 120),(R (R Z7248 u92 92) u94 94)⟩,⟨Z1312,Z3603,(R (R Z5281 u79 79) u120 120),Z1312⟩⟩,⟨⟨Z167,Z2035,(R Z4656 u112 112),(R (R Z5856 u112 112) u127 127)⟩,⟨Z500,(R u43 Z2252 43),(R Z4930 u79 79),(R Z6808 u92 92)⟩,⟨Z993,(R u118 (R u113 Z2713 113) 118),(R (R Z5173 u78 78) u112 112),(R Z7429 u88 88)⟩,⟨(R (R (R Z1356 u92 92) u94 94) u122 122),Z3762,(R (R (R Z5304 u79 79) u112 112) u124 124),(R (R (R Z1356 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z221 65),Z2064,(R Z4761 u78 78),Z6298⟩,⟨(R u16 Z582 16),(R u45 Z2333 45),(R Z5031 u112 112),(R Z6937 u94 94)⟩,⟨Z1018,(R Z2865 u64 64),(R Z5200 u79 79),(R (R Z7522 u92 92) u94 94)⟩,⟨(R (R (R Z1542 u29 29) u32 32) u62 62),Z3881,(R (R Z5409 u112 112) u124 124),(R (R (R Z1542 u29 29) u32 32) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1837,(R Z4164 u78 78),(R (R Z5646 u112 112) u127 127)⟩,⟨(R (R Z347 u79 79) u87 87),Z2177,(R Z4833 u112 112),(R Z6468 u88 88)⟩,⟨(R u16 Z786 16),(R u113 Z2521 113),(R Z5080 u78 78),(R Z7004 u94 94)⟩,⟨(R u22 Z1205 22),Z3452,(R (R Z5244 u79 79) u124 124),(R (R (R Z7658 u88 88) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1967 u54 54),(R (R Z4238 u79 79) u120 120),(R (R Z5810 u112 112) u127 127)⟩,⟨(R (R Z405 u80 80) u88 88),(R u107 Z2234 107),(R Z4908 u78 78),Z6751⟩,⟨(R Z934 u86 86),Z2645,(R (R Z5122 u78 78) u112 112),(R Z7399 u88 88)⟩,⟨Z1319,Z3680,(R (R Z5288 u79 79) u120 120),Z1319⟩⟩,⟨⟨Z175,Z2048,(R (R Z4700 u112 112) u124 124),Z6042⟩,⟨(R Z507 u78 78),(R u45 Z2300 45),(R (R Z4934 u79 79) u124 124),(R Z6823 u88 88)⟩,⟨Z997,(R (R u118 (R Z2783 u86 86) 118) u120 120),(R (R Z5179 u78 78) u120 120),(R (R Z7444 u92 92) u94 94)⟩,⟨(R Z1385 u31 31),Z3830,(R (R (R Z5311 u79 79) u124 124) u127 127),(R Z1385 u31 31)⟩⟩,⟨⟨(R u65 Z231 65),Z2068,(R (R Z4765 u78 78) u124 124),(R Z6314 u94 94)⟩,⟨(R (R Z614 u80 80) u92 92),(R u45 (R u43 Z2393 43) 45),(R (R Z5047 u112 112) u120 120),(R Z6950 u94 94)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z2972 u62 62),(R (R Z5205 u79 79) u124 124),(R Z7571 u88 88)⟩,⟨Z1731,Z3885,(R (R Z5554 u87 87) u112 112),Z1731⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1875,(R (R Z4188 u78 78) u127 127),(R (R Z5693 u91 91) u112 112)⟩,⟨(R u16 Z358 16),(R (R Z2204 u110 110) u122 122),(R Z4871 u112 112),(R Z6476 u88 88)⟩,⟨(R u16 Z795 16),(R u113 Z2552 113),(R (R Z5084 u78 78) u120 120),(R Z7192 u92 92)⟩,⟨Z1254,Z3465,(R (R Z5252 u79 79) u91 91),(R (R Z7695 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z100 1),(R u118 Z1981 118),(R (R Z4250 u79 79) u127 127),(R (R Z5828 u112 112) u120 120)⟩,⟨Z455,(R u107 Z2241 107),(R (R Z4918 u78 78) u124 124),(R Z6781 u88 88)⟩,⟨Z972,Z2664,(R (R (R Z5137 u78 78) u91 91) u127 127),(R Z7411 u88 88)⟩,⟨Z1323,Z3707,(R (R Z5294 u79 79) u120 120),Z1323⟩⟩,⟨⟨Z179,Z2052,(R Z4734 u79 79),(R Z6054 u88 88)⟩,⟨Z512,(R u45 Z2311 45),(R (R Z4974 u87 87) u112 112),(R Z6843 u92 92)⟩,⟨Z1002,Z2797,(R (R (R Z5184 u78 78) u112 112) u124 124),(R Z7455 u94 94)⟩,⟨Z1423,Z3858,(R Z5348 u120 120),Z1423⟩⟩,⟨⟨(R u22 Z261 22),Z2082,(R Z4771 u79 79),(R Z6404 u88 88)⟩,⟨(R u45 Z622 45),(R Z2456 u64 64),(R (R (R Z5059 u78 78) u79 79) u87 87),Z6966⟩,⟨(R u22 Z1096 22),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z5226 u79 79) u87 87),(R (R Z7588 u92 92) u94 94)⟩,⟨Z1772,(R Z3984 u79 79),(R (R (R Z5577 u87 87) u112 112) u120 120),Z1772⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1887,(R Z4204 u79 79),Z5789⟩,⟨(R u16 Z368 16),(R u43 Z2225 43),(R Z4884 u112 112),(R Z6578 u94 94)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 Z2579 49),(R (R Z5106 u78 78) u87 87),(R Z7217 u92 92)⟩,⟨Z1307,Z3575,(R (R (R Z5257 u79 79) u91 91) u127 127),(R (R (R Z7739 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z126 65),Z2017,(R (R Z4404 u87 87) u112 112),(R (R Z5844 u112 112) u124 124)⟩,⟨Z488,(R u43 Z2247 43),(R Z4924 u79 79),(R Z6794 u88 88)⟩,⟨Z989,(R Z2678 u124 124),(R (R Z5161 u78 78) u120 120),Z7418⟩,⟨Z1327,Z3756,(R (R Z5299 u79 79) u120 120),Z1327⟩⟩,⟨⟨Z186,Z2060,(R Z4752 u78 78),Z6118⟩,⟨(R u107 Z547 107),(R u109 Z2326 109),(R (R Z5001 u91 91) u127 127),(R Z6905 u88 88)⟩,⟨Z1006,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z5194 u79 79) u87 87),(R Z7492 u94 94)⟩,⟨(R u95 (R u93 Z1504 93) 95),Z3863,(R Z5392 u112 112),(R u95 (R u93 Z1504 93) 95)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z2100 u112 112) u120 120),(R Z4777 u79 79),Z6422⟩,⟨(R u16 Z685 16),(R u113 Z2509 113),(R (R (R Z5068 u78 78) u79 79) u112 112),(R (R Z6973 u88 88) u94 94)⟩,⟨(R u22 Z1101 22),(R Z3077 u64 64),(R (R (R Z5230 u79 79) u87 87) u112 112),(R (R Z7603 u94 94) u122 122)⟩,⟨Z1781,(R Z4104 u112 112),(R Z5620 u112 112),Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z1818 107),(R Z4138 u78 78),(R Z5638 u112 112)⟩,⟨Z320,(R u109 (R u107 Z2140 107) 109),(R (R Z4783 u79 79) u127 127),(R (R Z6458 u88 88) u94 94)⟩,⟨(R u16 Z781 16),(R u113 Z2515 113),(R Z5075 u78 78),(R (R Z6980 u88 88) u122 122)⟩,⟨(R u22 Z1112 22),Z3337,(R Z5238 u79 79),(R (R Z7654 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z66 65),(R u109 Z1925 109),(R Z4230 u79 79),(R Z5802 u112 112)⟩,⟨(R (R Z400 u80 80) u88 88),(R u107 Z2230 107),(R (R Z4904 u78 78) u79 79),(R Z6721 u92 92)⟩,⟨(R Z930 u86 86),(R u113 Z2617 113),(R (R (R Z5112 u78 78) u87 87) u124 124),(R (R Z7255 u92 92) u122 122)⟩,⟨Z1314,Z3620,(R (R Z5282 u79 79) u124 124),Z1314⟩⟩,⟨⟨Z172,Z2043,(R Z4674 u112 112),(R (R (R Z5863 u112 112) u120 120) u124 124)⟩,⟨Z501,(R u107 Z2270 107),(R Z4931 u79 79),Z6812⟩,⟨Z994,(R u118 (R u113 Z2714 113) 118),(R (R Z5174 u78 78) u120 120),(R Z7434 u92 92)⟩,⟨(R (R (R Z1359 u92 92) u94 94) u122 122),Z3763,(R (R (R Z5306 u79 79) u112 112) u127 127),(R (R (R Z1359 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z225 65),Z2065,(R Z4762 u78 78),Z6300⟩,⟨Z589,(R u45 Z2336 45),(R Z5038 u120 120),Z6941⟩,⟨Z1019,(R (R Z2866 u54 54) u64 64),(R Z5201 u79 79),(R Z7526 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3882,(R (R Z5411 u112 112) u127 127),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1841,(R (R Z4172 u78 78) u112 112),(R (R Z5647 u120 120) u124 124)⟩,⟨(R (R Z352 u79 79) u87 87),Z2178,(R (R Z4844 u91 91) u112 112),(R Z6470 u88 88)⟩,⟨(R u16 Z788 16),(R u49 Z2530 49),(R Z5081 u78 78),(R (R Z7007 u94 94) u122 122)⟩,⟨Z1208,Z3462,(R (R Z5246 u79 79) u127 127),(R Z7670 u88 88)⟩⟩,⟨⟨(R u65 Z70 65),(R u118 Z1972 118),(R (R Z4240 u79 79) u120 120),(R Z5818 u112 112)⟩,⟨(R u65 Z437 65),(R u107 Z2237 107),(R Z4915 u78 78),(R Z6752 u88 88)⟩,⟨Z936,Z2646,(R (R Z5132 u78 78) u91 91),(R Z7401 u92 92)⟩,⟨Z1320,Z3683,(R (R Z5289 u79 79) u124 124),Z1320⟩⟩,⟨⟨Z176,Z2049,(R (R Z4706 u112 112) u127 127),Z6044⟩,⟨(R Z508 u78 78),(R u45 Z2307 45),(R (R Z4936 u79 79) u127 127),(R Z6824 u88 88)⟩,⟨Z998,Z2787,(R (R Z5180 u78 78) u124 124),(R Z7448 u92 92)⟩,⟨Z1415,Z3831,(R (R Z5335 u87 87) u112 112),Z1415⟩⟩,⟨⟨(R u65 Z232 65),Z2069,(R (R Z4767 u78 78) u127 127),(R Z6316 u94 94)⟩,⟨(R Z615 u92 92),(R u45 (R u43 Z2394 43) 45),(R (R Z5048 u112 112) u124 124),(R Z6959 u88 88)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u43 Z3005 43),(R (R Z5207 u79 79) u127 127),(R Z7572 u88 88)⟩,⟨Z1742,Z3886,(R (R Z5567 u87 87) u112 112),Z1742⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1876,(R Z4190 u79 79),(R (R (R Z5698 u91 91) u112 112) u120 120)⟩,⟨(R u16 Z361 16),(R (R Z2206 u110 110) u122 122),(R Z4872 u120 120),(R (R Z6486 u88 88) u122 122)⟩,⟨(R (R u16 Z803 16) u32 32),(R u118 (R u113 Z2554 113) 118),(R (R Z5085 u78 78) u124 124),(R Z7193 u94 94)⟩,⟨(R u93 Z1286 93),Z3473,(R (R (R Z5253 u79 79) u91 91) u112 112),(R (R Z7703 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z115 65),(R u118 Z1985 118),(R (R Z4252 u79 79) u127 127),(R (R Z5831 u112 112) u127 127)⟩,⟨Z459,Z2242,(R (R Z4920 u78 78) u127 127),Z6786⟩,⟨(R (R Z983 u87 87) u91 91),Z2670,(R Z5158 u78 78),(R Z7413 u92 92)⟩,⟨Z1324,Z3708,(R (R Z5295 u79 79) u124 124),Z1324⟩⟩,⟨⟨Z180,Z2054,Z4738,(R Z6056 u88 88)⟩,⟨(R u43 Z522 43),(R u109 Z2321 109),(R Z4986 u112 112),(R Z6850 u94 94)⟩,⟨Z1003,Z2807,(R (R (R Z5186 u78 78) u112 112) u127 127),(R Z7456 u94 94)⟩,⟨Z1428,Z3859,(R Z5349 u124 124),Z1428⟩⟩,⟨⟨(R u22 Z267 22),Z2088,(R (R Z4772 u79 79) u91 91),(R Z6410 u92 92)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u113 Z2506 113),(R (R Z5060 u78 78) u79 79),(R Z6969 u122 122)⟩,⟨(R u22 Z1097 22),Z3067,(R (R Z5227 u79 79) u87 87),(R Z7598 u94 94)⟩,⟨Z1778,(R Z4032 u112 112),(R (R (R Z5578 u87 87) u112 112) u124 124),Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1888,(R (R Z4206 u79 79) u91 91),(R Z5791 u112 112)⟩,⟨(R u16 Z370 16),(R u107 Z2226 107),(R Z4889 u112 112),(R Z6580 u94 94)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2603 113),(R (R Z5108 u78 78) u87 87),(R Z7218 u94 94)⟩,⟨Z1308,Z3579,(R Z5278 u79 79),(R Z7782 u94 94)⟩⟩,⟨⟨(R u65 Z128 65),Z2020,(R Z4450 u112 112),(R (R Z5846 u112 112) u127 127)⟩,⟨Z489,(R u43 Z2248 43),(R (R Z4925 u79 79) u91 91),(R Z6796 u92 92)⟩,⟨Z990,(R (R Z2679 u120 120) u124 124),(R (R Z5162 u78 78) u124 124),(R (R Z7424 u88 88) u92 92)⟩,⟨Z1341,Z3758,(R (R Z5300 u79 79) u124 124),Z1341⟩⟩,⟨⟨Z187,Z2061,(R (R Z4754 u78 78) u87 87),Z6182⟩,⟨Z565,(R (R (R u109 Z2328 109) u110 110) u125 125),Z5022,(R Z6908 u94 94)⟩,⟨Z1007,(R (R Z2861 u54 54) u64 64),(R Z5195 u79 79),(R (R Z7502 u88 88) u92 92)⟩,⟨(R u93 Z1509 93),Z3866,(R Z5398 u112 112),(R u93 Z1509 93)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z2101 u112 112) u120 120),(R Z4778 u79 79),Z6428⟩,⟨Z696,(R u113 Z2510 113),(R (R (R Z5069 u78 78) u79 79) u120 120),(R Z6975 u88 88)⟩,⟨(R u22 Z1103 22),(R Z3232 u64 64),(R (R (R Z5231 u79 79) u87 87) u120 120),(R (R (R Z7643 u88 88) u92 92) u94 94)⟩,⟨Z1782,(R (R Z4124 u78 78) u79 79),(R Z5621 u120 120),Z1782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11684 ok11684)
