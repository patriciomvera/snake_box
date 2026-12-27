import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s25929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 138548129792016) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 7674611221371986198536) (lf 114912455614601) (lf 114912455614601)) (lf 16577847527)) (node (node (lf 110512261111943) (lf 3285391) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417385) (lf 7084306415907579953182) (lf 1417385) (lf 1417385)) (node (lf 53331750412365) (lf 936856480001851404) (lf 53331750412365) (lf 53331750412365)) (lf 7852679219)) (node (node (lf 44531361882121) (lf 1008913529518686238) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 105564659515436) (lf 12416639145) (lf 12416639145)) (node (lf 2023575) (lf 8560226089090658467876) (lf 2023575) (lf 2023575)) (lf 8523849851)) (node (node (lf 1532059) (lf 16644595832) (lf 1532059) (lf 1532059)) (node (lf 17114325179) (lf 138552156323916) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 9445615772429915291704) (lf 1843423) (lf 1843423)) (lf 1157564759124410560))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 7822176175558769311768) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 8560172030501967134728) (lf 1663051) (lf 1663051)) (lf 128108608430249)) (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (node (lf 12550856883) (lf 7527109338470707314718) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1062927584633257998) (lf 123709085556937) (lf 123709085556937)) (lf 16712114405)) (node (node (lf 10182981044251920580612) (lf 13087637548) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136901614182553) (lf 9372080991117006307372) (lf 136901614182553) (lf 136901614182553)) (node (lf 14564368537) (lf 882796790993616934) (lf 14564368537) (lf 14564368537)) (lf 114852675792889672658419804)) (node (node (lf 86441664369572064459407374) (lf 83572547584016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 139654889193596) (lf 141300197744825) (lf 141300197744825)) (node (lf 876645) (lf 1044949469739221052) (lf 876645) (lf 876645)) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 7527109335172172431384) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 882795691481792524) (lf 44535388872717) (lf 44535388872717)) (lf 16846266603)) (node (node (lf 43432789811215) (lf 878307490117713936) (lf 43432789811215) (lf 43432789811215)) (node (lf 101167016476820) (lf 9150503881753393463326) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327672045637) (lf 1153002877057728532) (lf 64327672045637) (lf 64327672045637)) (lf 17114783975)) (node (node (lf 3691241495) (lf 12483584058) (lf 3691241495) (lf 3691241495)) (node (lf 35738222026797) (lf 9371810782835944980538) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810643) (lf 882798990016872490) (lf 1810643) (lf 1810643)) (lf 70927023726655)) (node (node (lf 6510092305) (lf 6715389541134645952528) (lf 6510092305) (lf 6510092305)) (node (lf 125907840344261) (lf 122609505796156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 8560226103384309628990) (lf 1925283) (lf 1925283)) (lf 3227925))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 8265060162915189489688) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815684) (lf 1062942977795899404) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 139104127590573)) (node (node (lf 10671480971) (lf 954870333587488792) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925142) (lf 7822284270745919422504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974931) (lf 828752495416639524) (lf 974931) (lf 974931)) (lf 141303956300009)) (node (node (lf 84628054252196339615170568) (lf 13691805772) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216705591) (lf 123158187999296) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 1044932977064640562) (lf 8389369941) (lf 8389369941)) (lf 70927023611969)) (node (node (lf 11342749829) (lf 7600923328666862616592) (lf 11342749829) (lf 11342749829)) (node (lf 8486430125394151096454) (lf 639585917903945736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241445) (lf 3326245)))) (node (node (node (node (lf 155659) (lf 3244349) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 828737102253850632) (lf 128107668906181) (lf 128107668906181)) (lf 15503777959)) (node (node (lf 110512261111941) (lf 3309941) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384593) (lf 6715389548831227346974) (lf 1384593) (lf 1384593)) (node (lf 53331750412305) (lf 1153035862406725644) (lf 53331750412305) (lf 53331750412305)) (lf 68727597867123)) (node (node (lf 114908697059465) (lf 1134996726899245086) (lf 114908697059465) (lf 114908697059465)) (node (lf 136902151184567) (lf 113261241024556) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 9445831934216913190948) (lf 5973385289) (lf 5973385289)) (lf 17114833147)) (node (node (lf 12550627467) (lf 17047249022) (lf 12550627467) (lf 12550627467)) (node (lf 140200551833759) (lf 136353267253326) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 882809985133166652) (lf 1843297) (lf 1843297)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 6862963498122637312024) (lf 12416524425) (lf 12416524425)) (node (lf 13893214411) (lf 738668406630367244) (lf 13893214411) (lf 13893214411)) (lf 136904835670185)) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 16308986035) (lf 9371783745845017919518) (lf 16308986035) (lf 16308986035)) (node (lf 1008921229322191048) (lf 9003056021156922195982) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16443547861)) (node (node (lf 1220755) (lf 878304194132918326) (lf 1220755) (lf 1220755)) (node (lf 34638710399019) (lf 8265006136212335362102) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 1071947978161750054) (lf 16711885001) (lf 16711885001)) (lf 114852675792886373586534460)) (node (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 129757338238988) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1153035862406725692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 7379562404179991855128) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 1071946878649925644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846250155)) (node (node (lf 9961593097067841052682) (lf 10939924496) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 34638441930803) (lf 116558836432926) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 6567806592340562624548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929)) (node (node (lf 10671546515) (lf 918841539252813888) (lf 10671546515) (lf 10671546515)) (node (lf 1423172670715281452) (lf 138550948364346) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056415) (lf 1071950177185005610) (lf 2056415) (lf 2056415)) (lf 141304358887615)) (node (node (lf 417827) (lf 94567664025616) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 130856044576828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9445831951809099235396) (lf 1876069) (lf 1876069)) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564843) (lf 8265069170114444247064) (lf 1564843) (lf 1564843)) (node (lf 61028197523471) (lf 101159096745996) (lf 61028197523471) (lf 61028197523471)) (lf 1135037413930598572)) (node (node (lf 113810124955783) (lf 10939990040) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558553) (lf 112161460944936) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 855774093315112996) (lf 1827033) (lf 1827033)) (lf 136905641238745)) (node (node (lf 119309428007061) (lf 1008922877850550356) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575611) (lf 139650862661696) (lf 12953575611) (lf 12953575611)) (node (lf 16980386013) (lf 8560145031993947045938) (lf 16980386013) (lf 16980386013)) (lf 70926620958785)) (node (node (lf 10847144912192706764834) (lf 9150449830861283524624) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874311) (lf 8707529810309797806088) (lf 57729796874311) (lf 57729796874311)) (lf 16443547845) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 7526983234382605828120) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 855758700152324104) (lf 128107132035209) (lf 128107132035209)) (lf 66527500509225)) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953428113) (lf 9371720695450234617886) (lf 12953428113) (lf 12953428113)) (node (lf 53331750363153) (lf 8707601871202370748430) (lf 53331750363153) (lf 53331750363153)) (lf 13724936101522781798484)) (node (node (lf 3422724115) (lf 878301994170105896) (lf 3422724115) (lf 3422724115)) (node (lf 12953526425) (lf 9150593961442522431532) (lf 12953526425) (lf 12953526425)) (node (lf 8120967257) (lf 8560054953404329705510) (lf 8120967257) (lf 8120967257)) (lf 17114816755)) (node (node (lf 1802394) (lf 5829855753602429288464) (lf 1802394) (lf 1802394)) (node (lf 4362592317) (lf 136353669906516) (lf 4362592317) (lf 4362592317)) (node (lf 106390194929471084095537232) (lf 1098982770468175932) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 8264916047727113371672) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893197963) (lf 1062927584632881164) (lf 13893197963) (lf 13893197963)) (lf 9150634525732254580904)) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443187379) (lf 7822284265248361283614) (lf 16443187379) (lf 16443187379)) (node (lf 1008921229187940496) (lf 6789167512429386874900) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986896951)) (node (node (lf 10268876933) (lf 12215148598) (lf 10268876933) (lf 10268876933)) (node (lf 138001528610995) (lf 112162400469046) (lf 138001528610995) (lf 138001528610995)) (node (lf 778333) (lf 8560226090190170095654) (lf 778333) (lf 778333)) (lf 139104664527069)) (node (node (lf 4362330137) (lf 86871082516496) (lf 4362330137) (lf 4362330137)) (node (lf 1613893) (lf 122606552842276) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1153049056546455612) (lf 1876163) (lf 1876163)) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 105563317338136) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 1062940778772611084) (lf 130306155323589) (lf 130306155323589)) (lf 68726792429645)) (node (node (lf 9731956875) (lf 878288798956634136) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 9298167906335885885470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 7674611236765148987428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306077753)) (node (node (lf 12282159239) (lf 12885450816) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 8560145027595900534826) (lf 2056395) (lf 2056395)) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 100065222246416) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 140752454680636) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 9445831973799331790956) (lf 7315693637) (lf 7315693637)) (lf 3359007))) (node (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368207) (lf 9150539907251877609496) (lf 1368207) (lf 1368207)) (node (lf 131405666967695) (lf 104457765879820) (lf 131405666967695) (lf 131405666967695)) (lf 1957999)) (node (node (lf 1187857) (lf 1135014318682636312) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 136350717116456) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 1062939679261163556) (lf 1728711) (lf 1728711)) (lf 141303956185273)) (node (node (lf 972878684850667668) (lf 15033172003) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115691372703) (lf 116561655005256) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 882806686598266936) (lf 1810645) (lf 1810645)) (lf 141304358969569)) (node (node (lf 12282306727) (lf 112159850332176) (lf 12282306727) (lf 12282306727)) (node (lf 57729259970569) (lf 7231862342004387381256) (lf 57729259970569) (lf 57729259970569)) (lf 7449944167) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 9297870665461944008728) (lf 11342766217) (lf 11342766217)) (node (lf 8560226109437932765320) (lf 1062924286098374664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13282196222757367775272)) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 63225878470707) (lf 9150404802561591132190) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858316945) (lf 855761998687207438) (lf 114912858316945) (lf 114912858316945)) (lf 16980549875)) (node (node (lf 1220629) (lf 837764099630121004) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 138550008840236) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 8560090982201348735014) (lf 8120901657) (lf 8120901657)) (lf 16846250171)) (node (node (lf 2080595983) (lf 6862873421732043227152) (lf 2080595983) (lf 2080595983)) (node (lf 4362575929) (lf 138553498501216) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564942040) (lf 1062957271447273532) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 8264961083723387158552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162635) (lf 801730896981164044) (lf 59928820162635) (lf 59928820162635)) (lf 7449976939)) (node (node (lf 9887797121270329483274) (lf 878294295977984016) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416491669) (lf 109961766567966) (lf 12416491669) (lf 12416491669)) (node (lf 1728707) (lf 882786895388966932) (lf 1728707) (lf 1728707)) (lf 16712130791)) (node (node (lf 1745045) (lf 878307492936286266) (lf 1745045) (lf 1745045)) (node (lf 1126004372998078634) (lf 136351656640566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007699) (lf 8707664936990316838954) (lf 1007699) (lf 1007699)) (lf 1153060609606910172)) (node (node (lf 6510092319) (lf 7600815242275805528080) (lf 6510092319) (lf 6510092319)) (node (lf 97926090784102505085681668) (lf 101160640282680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 1153052355081388092) (lf 1892547) (lf 1892547)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 7822320290746845429784) (lf 59927477723149) (lf 59927477723149)) (node (lf 990906280989769924) (lf 855777391849848844) (lf 990906280989769924) (lf 990906280989769924)) (lf 139104127639757)) (node (node (lf 113809185431687) (lf 878304192119652376) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015642841239) (lf 94569274638376) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 9445498667844487168036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 113643749955258445950812216)) (node (node (lf 1677893641) (lf 1144021520621748288) (lf 1677893641) (lf 1677893641)) (node (lf 35738356211743) (lf 113262583201856) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 8707908131370195288106) (lf 6510321749) (lf 6510321749)) (lf 70927023841377)) (node (node (lf 88255274378863047984037892) (lf 102264245534736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 855758700151930888) (lf 13490512007) (lf 13490512007)) (lf 6778560549) (lf 3178789))) (node (node (node (lf 84122371432583) (lf 3309933) (lf 84122371432583) (lf 84122371432583)) (node (lf 1958031) (lf 136349643374616) (lf 1958031) (lf 1958031)) (node (lf 8781650092566125265038) (lf 129749620326412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439)) (node (node (lf 1140973577) (lf 878307491057238046) (lf 1140973577) (lf 1140973577)) (node (lf 66524279021593) (lf 100067101294636) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 7674701308757696561188) (lf 2023647) (lf 2023647)) (lf 9445854497302812229816)) (node (node (lf 3959676955) (lf 1117015865977405536) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117023) (lf 113263388508236) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 1071957873766400056) (lf 794719) (lf 794719)) (lf 141304224751809)) (node (node (lf 12282290311) (lf 123154966773776) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877768) (lf 8707610875103090622472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040927463) (lf 3506477))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 139647641436176) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 801715504489578504) (lf 128106595147913) (lf 128106595147913)) (lf 16040911047)) (node (node (lf 84122371432581) (lf 3342703) (lf 84122371432581) (lf 84122371432581)) (node (lf 1581229) (lf 8264898036627138740254) (lf 1581229) (lf 1581229)) (node (lf 44535523155985) (lf 1153029265336860684) (lf 44535523155985) (lf 44535523155985)) (lf 16443662515)) (node (node (lf 5435957261) (lf 10940039198) (lf 5435957261) (lf 5435957261)) (node (lf 12416639129) (lf 109962706092076) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002143725928598) (lf 8707800041680603316260) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8389615675)) (node (node (lf 10671579283) (lf 16912769148) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 139651667968076) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 8707800052675719594040) (lf 1827023) (lf 1827023)) (lf 1157564759124213952))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 8264898033328603856920) (lf 11342749833) (lf 11342749833)) (node (lf 5302231115) (lf 9445615746041636225032) (lf 5302231115) (lf 5302231115)) (lf 136904835899593)) (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 7822257243650597011486) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 1071934784022216718) (lf 114912724066449) (lf 114912724066449)) (lf 16712114389)) (node (node (lf 1243039678052057092) (lf 1116987276527599660) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9150449853405433495704) (lf 7084387493895012302902) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101272265) (lf 936839987327369254) (lf 15101272265) (lf 15101272265)) (lf 114852675792889672658419772)) (node (node (lf 105014032031895) (lf 9150269686876188377104) (lf 105014032031895) (lf 105014032031895)) (node (lf 17248559295) (lf 122604673794056) (lf 17248559295) (lf 17248559295)) (node (lf 876647) (lf 1062963868517138492) (lf 876647) (lf 876647)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 7822257240352062128152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 936838887815544844) (lf 59928820162573) (lf 59928820162573)) (lf 15906726091)) (node (node (lf 9961376916589078724614) (lf 900827137522073616) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134152768077988) (lf 9371864810638310735902) (lf 134152768077988) (lf 134152768077988)) (node (lf 51132995510293) (lf 6272640672762163413028) (lf 51132995510293) (lf 51132995510293)) (lf 17114783927)) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 116560715481146) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810635) (lf 936842186350624810) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747998)) (node (node (lf 303139) (lf 6862963493724590800912) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 129749620514876) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 9003056050843736145988) (lf 1990851) (lf 1990851)) (lf 3293461))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 112160387203096) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 1071950177184858124) (lf 1695823) (lf 1695823)) (lf 130307497500845)) (node (node (lf 113810124955787) (lf 1008895936929988632) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076626847213796245654) (lf 105564391079976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 7010591500505180471332) (lf 581655) (lf 581655)) (lf 136905775456441)) (node (node (lf 84122774184073) (lf 1135019269370642508) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705567) (lf 9298167925027583557696) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 1062947375842558002) (lf 8389369933) (lf 8389369933)) (lf 70926889590881)) (node (node (lf 15369314469) (lf 7822284257551779889168) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 7010402333927667777544) (lf 1646665) (lf 1646665)) (lf 16443613413) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 6862900447727854010392) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 7231952413996934955016) (lf 128106595131529) (lf 128106595131529)) (lf 9076870068535266164902)) (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 1581201) (lf 6862963501421172195358) (lf 1581201) (lf 1581201)) (node (lf 53331750395977) (lf 1062977062656868364) (lf 53331750395977) (lf 53331750395977)) (lf 66528306159701)) (node (node (lf 14026940559) (lf 1135014319085289502) (lf 14026940559) (lf 14026940559)) (node (lf 101717107875993) (lf 9150512896649229615148) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901717) (lf 765703200144965670) (lf 8120901717) (lf 8120901717)) (lf 16980599027)) (node (node (lf 1261716) (lf 1135043458626453624) (lf 1261716) (lf 1261716)) (node (lf 17114325151) (lf 138552290541646) (lf 17114325151) (lf 17114325151)) (node (lf 8657838173) (lf 936853181466918972) (lf 8657838173) (lf 8657838173)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 15637881001) (lf 7379472332187444281368) (lf 15637881001) (lf 15637881001)) (node (lf 15772262603) (lf 765690004797243404) (lf 15772262603) (lf 15772262603)) (lf 1117020816129425608)) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 7379562407478526738462) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 941365585509941392) (lf 9003074035555431710734) (lf 941365585509941392) (lf 941365585509941392)) (lf 9298276040563618513108)) (node (node (lf 10268876933) (lf 918841538581725238) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 105565330604086) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 1098969576328626214) (lf 14564270233) (lf 14564270233)) (lf 141304224768237)) (node (node (lf 999903581552427150) (lf 6862900443329807499280) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 116008006680590) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1062977062656868412) (lf 1892581) (lf 1892581)) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 7527136356769936703512) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 1153011673150554124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15772246187)) (node (node (lf 9961593097067841052678) (lf 13087408144) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 31339772796967) (lf 9150539910550412492830) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 6789167521225479897124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926621139061)) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 11658900736126696767532) (lf 139650460008506) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1826971) (lf 1098971775351881770) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334)) (node (node (lf 1351843) (lf 9150359758868735950864) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 130856849883196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 8707908152260916215888) (lf 7315726437) (lf 7315726437)) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400975) (lf 113259898847256) (lf 1400975) (lf 1400975)) (node (lf 100949364644900102929465414) (lf 855785088431357964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1067481769849749676)) (node (node (lf 13892706439) (lf 10201096216) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 9150503887250951602216) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 882795691481989156) (lf 1777863) (lf 1777863)) (lf 136905641238713)) (node (node (lf 119309428007049) (lf 14228414548) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405471) (lf 112163608428616) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843421) (lf 8707718984583891894322) (lf 1843421) (lf 1843421)) (lf 141304359002361)) (node (node (lf 10847144904496058220550) (lf 9298023783451228373008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 6272631650169745866760) (lf 57729259986953) (lf 57729259986953)) (lf 16443547813) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 7822131139562495524888) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906121) (lf 882780298319200264) (lf 128107668906121) (lf 128107668906121)) (lf 13282196222757368004648)) (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953395345) (lf 6863008537417445982238) (lf 12953395345) (lf 12953395345)) (node (lf 12396576851988690042896) (lf 747675607495917582) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13724936103172250566740)) (node (node (lf 10403094675) (lf 1008913530189774888) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 9298167914032467279916) (lf 16711688377) (lf 16711688377)) (node (lf 6510288921) (lf 8707628905994274553894) (lf 6510288921) (lf 6510288921)) (lf 17114816747)) (node (node (lf 14765211796) (lf 6198790635077291409424) (lf 14765211796) (lf 14765211796)) (node (lf 4362592313) (lf 138552693194836) (lf 4362592313) (lf 4362592313)) (node (lf 141302345441489) (lf 1153025966801928252) (lf 141302345441489) (lf 141302345441489)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 94568200896536) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8634004080183119200394) (lf 81367887151116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1117020816129196200)) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12013838485) (lf 8265006123018195828766) (lf 12013838485) (lf 12013838485)) (node (lf 696403) (lf 765693304540315668) (lf 696403) (lf 696403)) (lf 8523800631)) (node (node (lf 14295441557) (lf 13087719478) (lf 14295441557) (lf 14295441557)) (node (lf 138001528610987) (lf 113261912113206) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 8707800042780114944038) (lf 761931) (lf 761931)) (lf 9445872513900345131228)) (node (node (lf 6509813785) (lf 9150296708473952649232) (lf 6509813785) (lf 6509813785)) (node (lf 46734412161093) (lf 1062972118612672548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1071986461069115452) (lf 1876131) (lf 1876131)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 9150449835259330035736) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960662733) (lf 801734195516096524) (lf 130306960662733) (lf 130306960662733)) (lf 68726792233005)) (node (node (lf 113809185431691) (lf 878294296514854936) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407757334) (lf 136350046027806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 8560054952304818077732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 70926621024313)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 9150503900445091135552) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 8707718980185845383210) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 9150404794865009737744) (lf 1351717) (lf 1351717)) (node (lf 4899528711) (lf 738665108095467528) (lf 4899528711) (lf 4899528711)) (lf 7315693605) (lf 3440927))) (node (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1958055) (lf 9371900836136794882072) (lf 1958055) (lf 1958055)) (node (lf 8781650092566125297862) (lf 107756703416332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1648386740300103782)) (node (node (lf 9346855575561) (lf 1144021517937393688) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953443865) (lf 138549740404776) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 1071946878650122276) (lf 2023635) (lf 2023635)) (lf 136904835801273)) (node (node (lf 972878684850667656) (lf 15033720928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200686117047) (lf 123158724870216) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353229) (lf 936849882932019256) (lf 16980353229) (lf 16980353229)) (lf 141304358969537)) (node (node (lf 11342766215) (lf 9371864802941729341456) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874249) (lf 8707601867903835865096) (lf 57729796874249) (lf 57729796874249)) (lf 7047274535) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 7084306412609045069848) (lf 15637749927) (lf 15637749927)) (node (lf 8560262138234951729288) (lf 1071931485487333384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13282196222757233557544)) (node (node (lf 7379454317793767399558) (lf 3187075) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289920815357227327522) (lf 9371765731446508404766) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573321) (lf 882783596854083598) (lf 123709085573321) (lf 123709085573321)) (lf 139104933028069)) (node (node (lf 46730922074131) (lf 878304193461829676) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288604825) (lf 139649520484396) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272277) (lf 828753594928267302) (lf 15101272277) (lf 15101272277)) (lf 9372081034555501134010)) (node (node (lf 2080563215) (lf 7084234350616960499728) (lf 2080563215) (lf 2080563215)) (node (lf 70922862567481) (lf 139653010145376) (lf 70922862567481) (lf 70922862567481)) (node (lf 1153045214564942032) (lf 1071964470836232252) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 100065759117336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 828752495148040204) (lf 59928551710789) (lf 59928551710789)) (lf 7315742763)) (node (node (lf 9887797121270128132100) (lf 878304191582781456) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16443187365) (lf 9150485867354883948574) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 936830091722719252) (lf 1990867) (lf 1990867)) (lf 16712130743)) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 138550679928886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 828755793951522858) (lf 1007691) (lf 1007691)) (lf 1139548161054703836)) (node (node (lf 4362280977) (lf 8264898028930557345808) (lf 4362280977) (lf 4362280977)) (node (lf 97926681079912863791333380) (lf 1062950674377629752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1153055653616320572) (lf 1892515) (lf 1892515)) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 109961363914776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062963875027697860) (lf 882798990016725004) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 139104127639725)) (node (node (lf 10671497359) (lf 878307490654584856) (lf 10671497359) (lf 10671497359)) (node (lf 135802505322675) (lf 100066832859176) (lf 135802505322675) (lf 135802505322675)) (node (lf 778329) (lf 801730897652367396) (lf 778329) (lf 778329)) (lf 113643491687329514818043960)) (node (node (lf 3825410069) (lf 13423370312) (lf 3825410069) (lf 3825410069)) (node (lf 69823350956087) (lf 116561118134336) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 9445795908718429044778) (lf 6510321741) (lf 6510321741)) (lf 70927023841345)) (node (node (lf 10773348921001831055364) (lf 9371783738148436525072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 882780298318807048) (lf 15503843527) (lf 15503843527)) (lf 15906709733) (lf 3227941))) (node (node (node (lf 110510650499207) (lf 3162479) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040419471) (lf 138548666662936) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 130849266171916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055)) (node (node (lf 44531361898505) (lf 900827138461597726) (lf 44531361898505) (lf 44531361898505)) (node (lf 11511056563710617518104) (lf 9150404810258172526636) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1826967) (lf 8560145024297365651492) (lf 1826967) (lf 1826967)) (lf 9187586568371679461560)) (node (node (lf 1302683) (lf 1135030264486920288) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 116561923440716) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 1153022668267028536) (lf 778319) (lf 778319)) (lf 141304224555201)) (node (node (lf 8486322021408760414342) (lf 9150593946049359642640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485861384) (lf 6789167505832317108232) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16577798375) (lf 3162419))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 9372062961325334003728) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 7010564463514253410312) (lf 128107132035269) (lf 128107132035269)) (lf 16040911015)) (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417361) (lf 92369580261406) (lf 1417361) (lf 1417361)) (node (lf 53331750412361) (lf 1044949469739221004) (lf 53331750412361) (lf 53331750412361)) (lf 9224480056519836713138)) (node (node (lf 5435957257) (lf 13087522846) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 112161729380396) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 8707908128071660404772) (lf 1777753) (lf 1777753)) (lf 8523833403)) (node (node (lf 10671579275) (lf 16913031292) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 116562057658446) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 9445795916415010439224) (lf 2089183) (lf 2089183)) (lf 1157564758855778496))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 92369177608216) (lf 15637749925) (lf 15637749925)) (node (lf 7181279307) (lf 8560226073697495678984) (lf 7181279307) (lf 7181279307)) (lf 136904835899561)) (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 16308953267) (lf 8264979101420431556638) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 1098956382189092878) (lf 123709085556881) (lf 123709085556881)) (lf 16980549861)) (node (node (lf 1243039678253408260) (lf 1116999921515298860) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1044926379994873894) (lf 16711950553) (lf 16711950553)) (lf 114852675792889672658288700)) (node (node (lf 999886538786652302) (lf 9297843639466133225488) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17248559289) (lf 122606552645644) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 1071971067906097212) (lf 942183) (lf 942183)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8264979098121896673304) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1044925280483049484) (lf 59928551661581) (lf 59928551661581)) (lf 15906726059)) (node (node (lf 81605370651179753903570950) (lf 918841536031588368) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134152768077972) (lf 8265069173412979130398) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327135043605) (lf 747687702123823140) (lf 64327135043605) (lf 64327135043605)) (lf 16577781943)) (node (node (lf 10268893319) (lf 1135014320964337722) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056413) (lf 1044928579018129450) (lf 2056413) (lf 2056413)) (lf 115457138711704186634616894)) (node (node (lf 319523) (lf 7379472327789397770256) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 129756532932668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 9445777908613570691140) (lf 1597603) (lf 1597603)) (lf 3326229))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 22541666230281) (lf 22541666230281)) (node (lf 129753983303844) (lf 9150503878454858579992) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 1153014971685486604) (lf 61028331806735) (lf 61028331806735)) (lf 139104127393965)) (node (node (lf 13892706443) (lf 1008913529116033048) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 9371810772940340330536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 8707691955289546227748) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956283625)) (node (node (lf 101715094462601) (lf 1008919577168183374) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672799) (lf 136352327729216) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 1153019369732145202) (lf 15101305045) (lf 15101305045)) (lf 70926889590849)) (node (node (lf 8412490009117514285188) (lf 8265006115321614434320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 6272559592575707807752) (lf 57729259987013) (lf 57729259987013)) (lf 15906676933) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 7084261376612771282968) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 8560117987306438590472) (lf 128107668971721) (lf 128107668971721)) (lf 1908841)) (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953428137) (lf 94568603549726) (lf 12953428137) (lf 12953428137)) (node (lf 44535388905489) (lf 1153051255569743884) (lf 44535388905489) (lf 44535388905489)) (lf 68727597867093)) (node (node (lf 14026940553) (lf 1144021518340046878) (lf 14026940553) (lf 14026940553)) (node (lf 136901614297241) (lf 116559775957036) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385241) (lf 7010528451209908797478) (lf 5973385241) (lf 5973385241)) (lf 16980599019)) (node (node (lf 14765211796) (lf 1144050657881211000) (lf 14765211796) (lf 14765211796)) (node (lf 9371810785588751548574) (lf 139651802185806) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8657838169) (lf 1044939574134423612) (lf 8657838169) (lf 8657838169)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 15637749897) (lf 7527046284777389129752) (lf 15637749897) (lf 15637749897)) (node (lf 13758980235) (lf 78069352218636) (lf 13758980235) (lf 13758980235)) (lf 1117020816129425576)) (node (node (lf 909820593553129611) (lf 3408255) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12416606373) (lf 7527136360068471586846) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322190992) (lf 6272631656766815633428) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523817079)) (node (node (lf 1253525) (lf 954870335600754742) (lf 1253525) (lf 1253525)) (node (lf 34638576115755) (lf 9371810780636921724982) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711884953) (lf 1153012772662378534) (lf 16711884953) (lf 16711884953)) (lf 141304224719085)) (node (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 122605076447246) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1071984262045827132) (lf 1925349) (lf 1925349)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898317) (lf 7600923333064909127704) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323595) (lf 765703198936973324) (lf 130306155323595) (lf 130306155323595)) (lf 1941613)) (node (node (lf 9961593097067773902854) (lf 1116999919636250640) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34638441930791) (lf 9371900839435329765406) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974708232082422267924) (lf 765702100633337892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 70926621122665)) (node (node (lf 10671546503) (lf 12885426211) (lf 10671546503) (lf 10671546503)) (node (lf 1423205656265465914) (lf 109964048269376) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056403) (lf 1153014971685634090) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 7084369458605781860368) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 140746078969916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9445795929609149972560) (lf 7047258181) (lf 7047258181)) (lf 3490073))) (node (node (node (lf 79790579942186610048679940) (lf 3228009) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1958059) (lf 8265096191712208519192) (lf 1958059) (lf 1958059)) (node (lf 100948774286038799349235726) (lf 1062950674377408524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135037413930401964)) (node (node (lf 13892837519) (lf 13087473688) (lf 13892837519) (lf 13892837519)) (node (lf 31339772715033) (lf 116559507521576) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 936838887815741476) (lf 2023641) (lf 2023641)) (lf 136905641107641)) (node (node (lf 828746454143238280) (lf 14228676692) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200686117051) (lf 113263120072776) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 8560226096787239862322) (lf 14832804045) (lf 14832804045)) (lf 141304359002337)) (node (node (lf 88859811120682653817520134) (lf 9371810759746200797200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 738665109706276872) (lf 57729796874309) (lf 57729796874309)) (lf 15369543845) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 8264852997332330070040) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 936823494652952584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13282128667113555558440)) (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105564660367504) (lf 7084369466302363254814) (lf 105564660367504) (lf 105564660367504)) (node (lf 114912858317001) (lf 765690006005432334) (lf 114912858317001) (lf 114912858317001)) (lf 139104933028083)) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 12416524441) (lf 9371954890327439704108) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 6789203551122010554406) (lf 8120901705) (lf 8120901705)) (lf 17114816699)) (node (node (lf 1802388) (lf 6346364587667236257808) (lf 1802388) (lf 1802388)) (node (lf 70922862583865) (lf 139652204838996) (lf 70922862583865) (lf 70922862583865)) (node (lf 9445746397716005191888) (lf 936856480001851452) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380184383522) (lf 9150359763266782461976) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1679437) (lf 747687700647411724) (lf 1679437) (lf 1679437)) (lf 1117020815994978472)) (node (node (lf 9887797105876965343236) (lf 878285499884830736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443138213) (lf 105563719991326) (lf 16443138213) (lf 16443138213)) (node (lf 942163) (lf 828743699323617300) (lf 942163) (lf 942163)) (lf 16712130803)) (node (node (lf 1220741) (lf 1116992774085738550) (lf 1220741) (lf 1220741)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 801734196187250730) (lf 1007709) (lf 1007709)) (lf 1153060609606975724)) (node (node (lf 4362330129) (lf 9297870661063897497616) (lf 4362330129) (lf 4362330129)) (node (lf 55530505183301) (lf 122606687060006) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 1099008059235991612) (lf 1925351) (lf 1925351)) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 9298023787849274884120) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629957) (lf 828755793682972684) (lf 130306960629957) (lf 130306960629957)) (lf 13429788191944845590604)) (node (node (lf 87420906365063) (lf 774708756306296856) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957927) (lf 138549069316126) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 8707628904894762926116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 113643749955258445950943320)) (node (node (lf 1253401) (lf 1116999922857476160) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 9371864829330008408128) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 7674728333653995716650) (lf 2056347) (lf 2056347)) (lf 2105473)) (node (node (lf 55528357437477) (lf 7084387473004291375120) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893181639) (lf 765686706262343688) (lf 13893181639) (lf 13893181639)) (lf 7852564549) (lf 3473695))) (node (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1564815) (lf 123155503644696) (lf 1564815) (lf 1564815)) (node (lf 8191291231262545068174) (lf 114354578489356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1648378493627318350)) (node (node (lf 1140973581) (lf 878304192522305566) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023593) (lf 139649252048936) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 1098968476816998436) (lf 1728663) (lf 1728663)) (lf 9445854497302812360920)) (node (node (lf 972878684850651272) (lf 15033172035) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575583) (lf 136352864600136) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 1044936275599523896) (lf 1810637) (lf 1810637)) (lf 141304358772929)) (node (node (lf 100616656707719) (lf 113259361976336) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877828) (lf 6567788562548890320904) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449927751) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 7379454317788934766616) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 1098953083654209544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136904835915977)) (node (node (lf 7379454317793767399556) (lf 3219847) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11289920813158002606098) (lf 7084387480700872769566) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858284177) (lf 936826793187835918) (lf 114912858284177) (lf 114912858284177)) (lf 139104933028053)) (node (node (lf 46730922074117) (lf 1008913530458210348) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184553) (lf 9298276000423524368428) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564368585) (lf 8707691956389057855526) (lf 14564368585) (lf 14564368585)) (lf 2072701)) (node (node (lf 4228112407) (lf 7526956208386795044880) (lf 4228112407) (lf 4228112407)) (node (lf 8657575997) (lf 138555109113976) (lf 8657575997) (lf 8657575997)) (node (lf 1153045214564909264) (lf 1098986069003108412) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 12550774955) (lf 7084387477402337886232) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710733) (lf 90163980304396) (lf 59928551710733) (lf 59928551710733)) (lf 7449960491)) (node (node (lf 9887797121270329483268) (lf 864770297587589136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16443187349) (lf 9371846796239801221150) (lf 16443187349) (lf 16443187349)) (node (lf 1728659) (lf 1044916484390223892) (lf 1728659) (lf 1728659)) (lf 17114783987)) (node (node (lf 2080579607) (lf 954870335869190202) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998013082) (lf 139650191573046) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 8707691958588081111082) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153060609204256988)) (node (node (lf 6509764625) (lf 92368640737296) (lf 6509764625) (lf 6509764625)) (node (lf 97926681115941660810297348) (lf 104459175182396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8560172060188781084734) (lf 1990891) (lf 1990891)) (lf 3178773))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 11611234469) (lf 9150485864056349065240) (lf 11611234469) (lf 11611234469)) (node (lf 1062970472298815690) (lf 936842186350477324) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 130307900154029)) (node (node (lf 113810124972175) (lf 900827138058944536) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010591510958326464662) (lf 7084387486198430908456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 7010564478907416199204) (lf 974937) (lf 974937)) (lf 113643749955258445145505848)) (node (node (lf 31337759285257) (lf 954875284275494988) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 9150539929242110165056) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 882803388063383602) (lf 8389402717) (lf 8389402717)) (lf 70927023808609)) (node (node (lf 10773348923200854310916) (lf 7379562399781945344016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893165191) (lf 936823494652559368) (lf 13893165191) (lf 13893165191)) (lf 16443580645) (lf 3260709))) (node (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040386703) (lf 139648178307096) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 140746078781452) (lf 1712209) (lf 1712209)) (lf 17114718415)) (node (node (lf 5435957263) (lf 918841536971112478) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289750265880) (lf 8264979109117012951084) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023623) (lf 8707718976887310499876) (lf 2023623) (lf 2023623)) (lf 9445854497302006923448)) (node (node (lf 1269907) (lf 1144037463741677664) (lf 1269907) (lf 1269907)) (node (lf 140200551866551) (lf 123158993305676) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 8560172056890246201400) (lf 1040479) (lf 1040479)) (lf 141303956119745)) (node (node (lf 1384489) (lf 9298167898639304491024) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 765686707470549000) (lf 128106595147973) (lf 128106595147973)) (lf 15638257863) (lf 3195187))))) (node (node (node (node (node (lf 90119) (lf 3178813) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 6198817661073102192664) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 8560090965708674318344) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927)) (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 1581225) (lf 9371702681051725103134) (lf 1581225) (lf 1581225)) (node (lf 44535523123217) (lf 1062963868517138444) (lf 44535523123217) (lf 44535523123217)) (lf 2007157)) (node (node (lf 9731956873) (lf 1116999920575774750) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719513) (lf 9150503889449974857772) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 9445795905419894161444) (lf 6510288981) (lf 6510288981)) (lf 8255332411)) (node (node (lf 12550660251) (lf 17046986878) (lf 12550660251) (lf 12550660251)) (node (lf 17114325175) (lf 123159127523406) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 9445831945212029468728) (lf 1826975) (lf 1826975)) (lf 1157563659344150720))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996939) (lf 9445831918823750402056) (lf 5167996939) (lf 5167996939)) (lf 128108474212521)) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 102265185058846) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 1152999578522845198) (lf 123709085524113) (lf 123709085524113)) (lf 16980549845)) (node (node (lf 10268876947) (lf 837769597188259894) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399027) (lf 9371783759039157452854) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272217) (lf 1062940778772791334) (lf 15101272217) (lf 15101272217)) (lf 114852675792889672121417788)) (node (node (lf 999903581552459926) (lf 6198817656675055681552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 14965768204) (lf 140750441922744) (lf 140750441922744)) (node (lf 942187) (lf 1098992666072973372) (lf 942187) (lf 942187)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 102264782405656) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 1062939679260966924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943787)) (node (node (lf 9961593089371192508422) (lf 1008913528579162128) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134152767963284) (lf 113260301500446) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762974726248130400632900) (lf 8707610890496253411364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372063017957968363702)) (node (node (lf 12282175639) (lf 1144021520219095098) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311917) (lf 136351925076026) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810587) (lf 1062942977796046890) (lf 1810587) (lf 1810587)) (lf 115457101795695841518534718)) (node (node (lf 352291) (lf 7527046280379342618640) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 129757338239036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 9003074065242245660740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400999) (lf 9371864807339775852568) (lf 1400999) (lf 1400999)) (node (lf 61028197556239) (lf 97860561813516) (lf 61028197556239) (lf 61028197556239)) (lf 1135037413930598604)) (node (node (lf 10671480967) (lf 10200834072) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 9445561718239270469668) (lf 1777875) (lf 1777875)) (lf 141303956283577)) (node (node (lf 101715094446217) (lf 13826023502) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691405495) (lf 138551351017536) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 7231979458684443410482) (lf 15101305037) (lf 15101305037)) (lf 70926889394241)) (node (node (lf 10846928731713944436742) (lf 105562780467216) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 40136939708425) (lf 666607515668217864) (lf 40136939708425) (lf 40136939708425)) (lf 15906676901) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 7379409281792660979736) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 8707691939896383438856) (lf 119311039013001) (lf 119311039013001)) (lf 66527500755017)) (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611218065) (lf 9150359766565317345310) (lf 11611218065) (lf 11611218065)) (node (lf 53331750395921) (lf 738668408241160206) (lf 53331750395921) (lf 53331750395921)) (lf 66528306045013)) (node (node (lf 114358941237384) (lf 819747502097350696) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953526441) (lf 123156845821996) (lf 12953526441) (lf 12953526441)) (node (lf 6510288969) (lf 7231889380094826070054) (lf 6510288969) (lf 6510288969)) (lf 16980598971)) (node (node (lf 14765211796) (lf 1144052856904466556) (lf 14765211796) (lf 14765211796)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 8657838161) (lf 1062953972912341052) (lf 8657838161) (lf 8657838161)) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 7600833261072361553944) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772278987) (lf 855761998686830604) (lf 15772278987) (lf 15772278987)) (lf 1049465172316979368)) (node (node (lf 24740152582155) (lf 3441023) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416606357) (lf 7600923336363444011038) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322158224) (lf 738671706776043540) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8121147447)) (node (node (lf 14295441557) (lf 1008913531129298998) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550600218) (lf 109963377180726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187708924056) (lf 8560172046994641551398) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 141304224653533)) (node (node (lf 2080579601) (lf 8264852992934283558928) (lf 2080579601) (lf 2080579601)) (node (lf 1663171) (lf 90165524004900) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1099005860212703292) (lf 1990885) (lf 1990885)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 8265006119719660945432) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871749) (lf 91263491948556) (lf 130305886871749) (lf 130305886871749)) (lf 68726792478797)) (node (node (lf 87420906365067) (lf 1135014318145765392) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307680295) (lf 123155906297886) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 7010528450110397169700) (lf 134704470204565) (lf 134704470204565)) (lf 70926621122617)) (node (node (lf 12282224791) (lf 12886237248) (lf 12282224791) (lf 12282224791)) (node (lf 1423205656265465900) (lf 9150485886046581620800) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1728667) (lf 7231979454286396899370) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 8264961079325340647440) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 140751649374268) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 9445831971600308535400) (lf 7047258149) (lf 7047258149)) (lf 3522841))) (node (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1564839) (lf 116558433779736) (lf 1564839) (lf 1564839)) (node (lf 100949364644900102929432590) (lf 1153022668266995724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135037413527748780)) (node (node (lf 7600770206283894702214) (lf 1116999920173121560) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524279136297) (lf 123156577386536) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 1044925280483246116) (lf 1777815) (lf 1777815)) (lf 141303956185305)) (node (node (lf 972861642219094152) (lf 1135023667417153620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 8265096218100487585864) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 855785088431390776) (lf 16980353237) (lf 16980353237)) (lf 141304359002305)) (node (node (lf 10847144912192639614982) (lf 109960827043856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 7010501413119470108680) (lf 44535120437257) (lf 44535120437257)) (lf 1892455) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 86871619387416) (lf 12416524455) (lf 12416524455)) (node (lf 7969930299079227113608) (lf 1044909887320457224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 108807751456828358694338600)) (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 828740400788733966) (lf 123709085573325) (lf 123709085573325)) (lf 16712114419)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 136350985551916) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 801731997163995174) (lf 5973286937) (lf 5973286937)) (lf 16846315707)) (node (node (lf 1302559) (lf 6715299469142098378768) (lf 1302559) (lf 1302559)) (node (lf 8657575999) (lf 136354475212896) (lf 8657575999) (lf 8657575999)) (node (lf 1013431976714764496) (lf 1044942872669356092) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 9371720692151699734552) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388921925) (lf 765702099425329164) (lf 44535388921925) (lf 44535388921925)) (lf 1925227)) (node (node (lf 81000834017446539126980612) (lf 878288798419763216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443138197) (lf 9371810767442782191646) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 8707691946493453205524) (lf 1745107) (lf 1745107)) (lf 17114800375)) (node (node (lf 14295408773) (lf 1116999922186387510) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 123157516910646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 8560090984400371990570) (lf 680011) (lf 680011)) (lf 1153060609606975708)) (node (node (lf 6509813777) (lf 9371657637358869921808) (lf 6509813777) (lf 6509813777)) (node (lf 55531042054213) (lf 122606955495466) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 1153051255569743932) (lf 1990887) (lf 1990887)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 9371810764144247308312) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 93462515236876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13429720636300764741676)) (node (node (lf 9731956871) (lf 878296495538143256) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 139648580960286) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 8781415881189735350308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 113643749955258445950943288)) (node (node (lf 31337759301653) (lf 1135014321366990912) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823350956091) (lf 8265069192104676802624) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 8560226092389193351210) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023841401)) (node (node (lf 10773348923201055662114) (lf 8264979093723850162192) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503794375) (lf 74770817318920) (lf 15503794375) (lf 15503794375)) (lf 7852564517) (lf 3490079))) (node (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1958079) (lf 9298167903037351002136) (lf 1958079) (lf 1958079)) (node (lf 8781650092566125297806) (lf 127550328635404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718443)) (node (node (lf 44531361898509) (lf 864780749256523806) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023577) (lf 7527091331768779194412) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 1153011673150750756) (lf 1827015) (lf 1827015)) (lf 9445854497302812360888)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 138551887888456) (lf 17114341567) (lf 17114341567)) (node (lf 2072797) (lf 1062950674377441336) (lf 2072797) (lf 2072797)) (lf 141304224751841)) (node (node (lf 127005875314855) (lf 116557896908816) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 747672308961034248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449927719) (lf 3326251)))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 7527028270378879615000) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 1152996279987961864) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136904835915945)) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357025861650) (lf 7379535385880762466334) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573265) (lf 1044913185855340558) (lf 123709085573265) (lf 123709085573265)) (lf 16980582645)) (node (node (lf 1243006692703223812) (lf 11544059948) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136902151184537) (lf 9372062976718496792620) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711885013) (lf 855775192826740774) (lf 16711885013) (lf 16711885013)) (lf 70926889558125)) (node (node (lf 4228112399) (lf 8264825971336519286800) (lf 4228112399) (lf 4228112399)) (node (lf 12953575609) (lf 139654620758136) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1153029265336860732) (lf 843877) (lf 843877)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 7379535382582227583000) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 855774093314916364) (lf 59928820162629) (lf 59928820162629)) (lf 16040960235)) (node (node (lf 1171471) (lf 864770297789153296) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 112160789856286) (lf 16443023509) (lf 16443023509)) (node (lf 1744981) (lf 1062930883168141332) (lf 1744981) (lf 1744981)) (lf 16577880247)) (node (node (lf 3691192343) (lf 1008913531397734458) (lf 3691192343) (lf 3691192343)) (node (lf 1126002723126591642) (lf 105565599039546) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827037) (lf 855777391849996330) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 6510092313) (lf 9371702673355143708688) (lf 6510092313) (lf 6510092313)) (node (lf 97926681115943859833552900) (lf 116012436029500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9002893917958615629886) (lf 1925315) (lf 1925315)) (lf 3195157))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 15906218155) (lf 9371846792941266337816) (lf 15906218155) (lf 15906218155)) (node (lf 1062970472097464516) (lf 1044928579017981964) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104127590605)) (node (node (lf 13892722831) (lf 918841536568459288) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 9371783751342576058408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680007) (lf 8560090981101837107236) (lf 680007) (lf 680007)) (lf 113643749955257345633878072)) (node (node (lf 3825410057) (lf 1008918479804039244) (lf 3825410057) (lf 3825410057)) (node (lf 34638576148511) (lf 9371900858127027437632) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 936846584397135922) (lf 6241820749) (lf 6241820749)) (lf 70927023808577)) (node (node (lf 11611218085) (lf 7527136352371890192400) (lf 11611218085) (lf 11611218085)) (node (lf 15503777927) (lf 1062924286097981448) (lf 15503777927) (lf 15503777927)) (lf 15638241477) (lf 3309861))) (node (node (node (lf 110511187370119) (lf 3244399) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176328683662) (lf 6862945487022662680606) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523156041) (lf 1062953972912341004) (lf 44535523156041) (lf 44535523156041)) (lf 1144045712696983758)) (node (node (lf 1140957193) (lf 954870333990141982) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 102266124582956) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 9445588739837034741796) (lf 1630359) (lf 1630359)) (lf 9445854496202495295672)) (node (node (lf 1269899) (lf 16644333688) (lf 1269899) (lf 1269899)) (node (lf 12819325087) (lf 136353133035596) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 9002893914660080746552) (lf 778271) (lf 778271)) (lf 1157564759124410592)) (node (node (lf 31338833174565) (lf 136349106503696) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 7010528434717234380808) (lf 128107132035271) (lf 128107132035271)) (lf 15638257831) (lf 3227955))))))
set_option maxRecDepth 524288 in
private def p25929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dac35b874c9ca30e0c2c28e509d6b1a7475a4dd38b0e374a782c69f0de9228636c82df85be2282781cef30db13c06094813500493b6625b857102723b6216fc8a3111d0b7616e850105bd3bfe3618ed18b0a1dbc7684efd8a8a151c19d4efb89661a342654ef98d4e13521bdc58706f5393e1be8e4e9def149c75dc14706063aea77ac08d1bd93bce30d888e9c0712dc7014ef189660ecc2634eef8ad60642776c7011ce939de2b88e768cef19dc76f4eaf8aee06047578eeb857a063a774c577025a0652773c1811da53b962bb8e809dc739fc4464ee1879e2106455884109c93b7e35e86c10b8d3b7639b87390c7e178c3354edb8ad63a02700c4b71c013b6629084d49daf04640c74ed5825a3b4e2bb818e905f22144174ed18e121d32767c6a70ade1cda766c31102d93b2e3bd8ec49d93161c1c18dd29d8f1db4762c5690b313a160bd8e849d8704b40b64ec18bfe18ba74cc4b71d313afe6f781909d7b03840124ebb825a05c2739c5810a4a39ca75bc5871d6d3ae627c85011d6f0dac6e94eb58ade135271dc4b71c753ace2b384a50b2d200644988009d631ae435a85c69d5f1c3c39b4ead8b0a0de43a68555034d3aae2c2837918813aa638987110b8d3a9e25d87110d093a962c2871507061d4a751c0dd08e93a8625b84d49d3f15d424c842908b13a762ed866889a312dc268485d90be217274dc5770e653a6609784d49d2f18fc724409d87b2140a04dc09b001a027274ac5690e6d3a4e2fc8e918bb618ba747c6770cf2171a746c70306861c92745c5770e713a26150833a9d0f14b40b84e858b0e0dc40a781a69d0714b472e4e8182f606426fac14d1be906160c280cf0349398e2b5818e906f398c41b4e6d8b0214947364e7f915622a273ec2a105c139ee2be86b306b61d1273cc12d031d39de097818e9ceb15f435983650e89049e09581270049396e2c08e5a9ce715ac2cc4e7187aa1072737c8a3114120e641c872511262292736c56b0efa1662735c3fb1cd320dc40ec8a310393986296831f1cc1399e449883886f70dec0a78dd29cab15f4380875b1caa1d14732c8a11cc7228c4564e5b8a4a396a730c14302e1397e2fc874a9cbb051c0b8469b8d2a1a6c2e347d790be1f5a72dc5690eee166272cc85d10be225a72bc1470d860b8272ac75b1ca71c043924e518286374a337c5810cdd076601d81d88fc701c43f1889b0f3d181e30486070a05393e38a8e4d8d861d3237fc1cd0c121bfa725c5db0c5939262ed866a9c8f03d405a41db8386076a0f4c2cd0bee07a2722c0a90aad386e2f187368fb7386c3ed4e438bb617fc10d862c9c831adc37d47f18c7a38f22cfc04d03861fc40f5859f0b46075c71b8e3c8fe3070c3f187e5113622743ec87f103ae168471e4e3f80ae140a405c881101538f605182369c77159426a41e9838607fc0f44e398aee1cda71bc7ef0fb1205e42988169c6b1f9c3ec41dd83860772719c3d7083938c610b81fa9c5f0f640124e2d814202ea715c3a9098a0ef2714c51d0a05389e0198e258386173c0ee46ff80be07ea267c045099d1bde37b84ed0dfd21b6445886c9c4718fc33447ab913a1eaa710c5730e6d387e3f9879111291e263c4800a85370714165829a8f1b1e340054e1d8bce19a270dc88b101122262bb873a8ff70ea42ea84c5077d1f3e22a844f0aad1e7644d87fa8f2b1e743e7473d8f2a222239ac7350a8a1cf270cc05b0a050f361d583cc9c2f017c2814aed8bf218ba443c5f90c59205640a8881110d21a631d81c70142111457682368fcf226c3f147918f221f9a3cbc5a90f2e21a270ac6410c86155a709c15105c938463f28e0f913a1fc2706c0a1049a0d2411987ef100d382e3f787a890d70eac02385ed07911e2e1d580470bda0f2a309c7e30f1621ac30947c3838a07a23cac7950f851fbe44d87ee8ffb22743fe446189de0b9222dc4610a86116a704cdef0325381e05d8e0590f21ebe42987ae9c071474700c57109a937fe3d688139116204a6fec0a104a202ea6fdc1cb008e17b40f2464b91161f6a01bc5d3006e0772055c64b0156090a432c79110ca16a2576c6570fde226c439466f8aca146c2cb466d8cda16b43374895838e01340f547d191561f42410cad313fe03045c447cd90421f344f8847f13e920864f78b6b09062db23e6c48d090e2de23cdc04b0be607aa3cccaf315e21a3457644e989d2139c0bf80ab0aad18d631a8ab889c7225444b87990f3620843e683f909c605826fcc885104137de2c08523094e165a6fac0d51be118d6542861115a518ce31a85ab0c6537ce2c08497085211d26f8c17b034937962c18de4881307140e181c719850ff620483fd0a051c5e38c87170b8d107e0c280248833107c2758418899f0eac26785e9079937be0be817f004937b629581729bd7215c30dc8a3106d186630d859f0c3137a6218847a9bcf160c1ea8429092a11d26f2c3d508f1378e1ea8581093611d26f0c7150e9d377e2c084a10ace1652418c70f0e7505d62bb819482db05d4277816c8673204444e8830866f0ce42aa83369bbb17c431e86749bb717743154dd98cb2375e32f85c69bab196c33085c69ba7061c0d345318a320bc436c44db8966136c29884ca988305ec0d345138ab615e424785130b212fc60e181d897b72fc4019802d17b52fc6620802917e1) (q (ReplayFast.packedGroup 6 0x21227edc843112d3f660a08eed0d6621144574fd7862a05b27eac7150ea53f4e27e841c9fa30f542394fcf828e05ca7e6c42310913f2e2a9845c9f930f3c44e4f778ab2141c24583b31eed3f1e2ba8e9f08523f161e585e508b9038607080e700493cae2bb8f2b1da53f0e045816c9f83050c0c28df5024d3efe35b874a9f7b15d47a54fbb8c4a171a7dcc5ed07993ede0a18df09f6b14040b94fb389fa11ea7d8c389034d3ebe28d8ef89cd70ecc2af8e6b09913eb678184ca9f5715dc0c84fa9827206327d3c13909a53e9641287209f4714040d34fa18a46165a7cfc6b70f053e7634384c69f37154422f41f783ee1b143054f998d860e243a946bf83021c3c35f4f9787063e5638a874c9f2720bc3ea409d80ae02727c8cf2f0aad1afe39c87370aae178c321866a89cb10ac2e342a58d7e0a9434243f989ca37e41fc48838a36220a7c7ce751dc614c2734c18703590fee01e809482970fec73484c6822f052c08b4f1f85e23c7a7c6c3d508e93e2e79787369f1310b422c4f87879e11b27c2c041078d3e0e2f186689f0310ac2ab4f7f8ad637da440c15111011dde29287770b2937ae6f584c69efb15d47044f7b876613242238f79904e20ea7bbc4c90c36215c2c84f398abe0ecc79c84c89eeb212c459481d87ea20742234f738ad638227b8c14900493dbe35687010e89226e44d841a854721144578746822f0a8c08b4f6d8bd20f227b5c0bf021d138e27186dc9ed33bcc2634f67885211ca7b2c56b0b2d3d8e09c8f5e9ec315643b1868d0b2237ac2654f5f82f63d762b8818c9eb7136443582c6909f1c243a747938f26213a7acc7050e8938363b68e0c9eaf177c1e44e3d83e20b92709c1f51c2538c63b1868d0a61383636188ab8e121d32451c7090e952276211846a913713f437d489383e20b72448c44d0aad222e02a8502910b178c2f286f509fa1052441c5650b2922060a5802490f7111c235882b104521d631f866a89c7145c2714871838e3832434c25110d107662ec81d890cf071471e485f839a38c23cdc2090f3500de0e1803683cf07140f3429d83920a7214fc1c9053d07ae0e281ea83df07140f74237838e08da119c1c7046508e60e38238846b071c11a423b838e08ea1ddc3a907750ef61d483bc87730ea41dc43bf87520efa266c4b30999075e0e181d688db15ec23644cb8966132a263c4b3098d16462bc85908e8b15f43a241a18afe06823a1c57d0e851d1e2be874688df15ec237446b8af611aa425c85f1095210e42f88428017222c00547c191161f023d1c88b0f45213644e884c8f1b22743c64811913a20423dfc89d0f7d218e44e8874904f2214413484591262112430c8931121211e4518846909322ac424480591562012406c80d1105214e40688709033203440c47b990a61ee23d2c8530f49200e44088028b53226c2d4478991361e22428c89b10f51ece44d87b28b5321842d4484f90ce16a2426c8630b5114f6427853c9097214429e4849909614f2423c84d0a79139642384e4908b21142724843909213923c7c84309c9002e3c7800a83db07140f64f5582f6050c0d345318d5e14c272fc5851cbd3ace2c08eb29e4314b47904e83861a3a0a763c5851d8d3b2e2c08eca8ff700e43fd47f1838e1fc26fac5871be937c62c38df09bc316146f04de98b0637a21e2c3ab07890f2e1d583ca8d0b12ec3424117897a045a0f2c1cb03c907ee0e681fa8b3716042cd45978b02165a2cac5810b29136625b84d889a712dc26944d7896e135a219c3af08650f1e1d583c687930eac1e444758b0611d22cec5810b390f861d683e08487073c12144778b0611da239c58308e511e62c1847888f7160c23d47538b0a1d4a3a5c5850e951d3e2c2874e8557074415541ab8b0e06aa0d2c5870349069e2c381a68e9b16143a647518b0a1d4279bc5231e6d3c1e3848f069dff0dcc77f4ea78d7a3a9a055c1cf0155377e2918dde9ea715ac2ccc5810a4616627a8c7551ce53d3e2c085250b3106b62c381ac9883161c62044d58a3e1352311c5770a521a7c37c86f70e6e1ae43118f2e89ab15c425b813909a93d362a2818e8d4715d40c644d58d4613527a5c17b03193d260c280249e8f036c0c3837f0353161c0d44f458b0a053c1c48c409cbf1b0472f4f438ae2064277cc571096e04e477c4f4197ae313c1048c769e7f05c40b6850100c61bec30683fa9e7b082466241858b0e061279bc5811e6d20a642f8828904b20f4453481d903a209279dc5e10c5d3ce673483f481ab033c06a80249e6f159c25085969e6b13fc20e4f3385be1c92798c567092e115a797c70d0e16171a796c5471e57155439d481f9126207a794c5c70d361ad437a49c580d62712793c6dd111a22a6455857d11521d12762c5811d891ffe44587fe9e4b1aec34f83050df13c8e382857d06c21acc3a24f218d760c3437e4ea38b0e0f5424e8ea29e3f1abc36e4e4d8b0e0e2472644c98966132278ec5810b313c6e31f8ede9e3318445814f178766371278ac3cf07f13ad628f8eb49e27072c1614f118d6e1be2787c2c31e1e0b123c9c00b10a61e4a0c4c189085a155a727c5851c9d3c3e02181e48f9737e43e5483d90be20f2786c5810a4e1662415c8ab10553c2e387869f0e6d3ad625b8eb480d3184428a8069079e121c1fc4f0989de140437c4f078b0a) (ReplayFast.packedGroup 6 0x24d449b8dd69237249c4948dd6846b3b44002876f0e121d3c31f823303ae0b3c14b8eff04da0cdc11a9071164908d61678b25065a0c9c666820315b5075e11a891103ae1dbc384874f0c7e001476886c11e0e09b448d906906962fba48dd0090bce2bf20ebc76f0e121d3c38e838f04da246c80485e70bca075c6a8491b9da21dbc384874f0c7e0a5c19b80050d821af4783866b123641c4671c34b1c95246e48c891b1bad2fbe83781e515fb354467d82471b19191e0e7864720ea090a488c76f121f1c2474542358ede1c2411a8e8a8fff1ffc4878d53049a31fa487c24f04b231623ffcd8f1a7e09446384235800a0a5c76884ed0ede1c243a7863f04da0cdc11a87ff052608cc56c820904062fbc6748cff199e04341958ecb19f2163c57e47ff846a0a5c384876f0e9e001431f826d066e3b4428084ed04f20a1c1198ad9040e080c6718ce9199e0c441958ecb0356069a11ac7090ede1d3c002863f04da3b4411a8287046633a4667824d187d1f6e0f186a50585169e4bb89050b4306cc476459f944a06cc542434b861e0e9a11ac235053f34fc1248c70846b094c1238c588467179c83481e4800b1dbc38485770e72097c77f8ed10d7a1b043b787090aee1ce4146829f1e0e392c39b82630cc21994353874f0c7e41a41e682450e3a0e3c00282331a2234346858cc320fa343a119c297066e1ce4122871d046608d466787db1a7d08d616785a1064e3334101890f12223752119c297066e354483887fe800b3bfc76886bd0d821dbc38485770e720a347838e4b0e6e098c33086650d4e1d3c31f9069079a0e3c00241d783ae33ea004c32b065a347a002c297066e0a7c122871d0466002483885a103ae0b3c69780051a49075e6c68dbd000b176400240098b9e00140eb87d90fde1e74004832d1a3e080c2cf82791931002611a85a70011075e2e781dd03ae00ec1018d20800b0cac1a580051012201c32587ef03ba000c11c4233853e091438e907f06560d2c1199078a0ff33a4662832d0fff0b3c2d0c9271252375214fc1cd03f600746ea42338b4e0cac1a58809100e1ffc3f78009853e002411940058b4e1684195834b1012192c3ff81dd000a0a7a83ec3270696173c01d907b9012192c0ee47db8b9e080c3ed5079900e1fbc11a507785760e9a83ac0211dbd41ce63486d318f941c6838832d064e3512838cd8d065635424ebcc7d049235320d3c9d7034e06f40d989aaa0df4024316506d84ae3332835c76f0e121d3c1368336a0d3004c00a8edea0cf159428d8f1ca0cb26842478a62a0c71d3c3a886c11d513d663568f589ebf156c2c847d58ae2134229bc7d5105e1f4c2bf80c1079e211429b846c9d7b06040c8413783063d7c620817b035204dc0a68ebca0c315142a3833ca0bf13fc0a6847520bb10c401243e987d2210282dc5b50c5506562b88137032903560c180d4a0b337bc7a140d581aa107e0c181ab0352053420f40d79dbe1d42068c0d101ae00920c5c18b0a8e065282bc7030e4941560bd818aa0a73aa433bc74d0cee1d3a828c6150fc3214c3f0504f8e0a22a2808c57720221cda826c1870351412e27784ff0835282e1dd88110f6903661ee80d908e9069e50581b71331060e0c18149034d3f9e7f383baa0931b6416f8728a08f15dc7a54dd78c7e375a822c61500e2410e3d2886e9d731c5475c874ca08311c4256503f8aa21d3a1f2c3e5098d3dc60a68f70a07b036c0d450338ace40ca81dc49f0b352966285851514b140e63ba8fa31e3a3ab627684ef1d593f6e7ed86dca06f40dc5014fa38a8e15141bc8fa3206940de3ab8a00a06b0de43a64ee18af63b822cec523094e16721fcc57b079e0fe2819c4a50b3540c607681a8a05f1c047c7502d8b7a19aa219c17d0866155a237c46f034140ae0c0818e8897157c1d9844aa05306f44da484b9096229a800c6af2025226632587ac89b7194c39343e789660f9c41a883f0c3621043ca888f02c20fac36d44cd808a0f32151c3cf05450f9e25984db099a0f9c0b087c70f2a210444c900087cf0f9c1f88841111a1b6a813c40d07fe140a812c5fd0bf6140a811c5590995407e53a901f159d408653e81b315ad40262ee9008954b125422c47db83ae1f6c1a74a4594fa06f450148a9915216424ebcaa5148a06bc4eb501f835e27e280ec3b30991406e4128e529cb31b6472c8590a033028c1195017847a0cf280ac5750321404e285868d0ac23eb2808c555031d3d362aa8f4ca01f14c47718f22a00f401c20a48a9915221524e2c0651389403634686d89ef714247bd500b8d3e1bda804c5db0e693e4e2d4880e9c3b191470e446f9f2611ba803c041079940167fc85770ede1c2439c85e30b0a06041b68de1067a3b4431f81cf09e63b7c801c3af0aad40061f286da9fff131c1d884589ffb187c7974ffb8bf23aa2744cea90e9539f627784ed06ce39f2313c3670c4d022604080890049189e0c0870f1d11188631086270b8d3c6e7fc87090ede15dc39c85e31da23c6c3a74ff98ede1c2471c4ff786ee1d327fac7731e213fce16e8267066d3fc60c082a11fdf1c5419d4fed8aea155a7f5c81307753fa600681fa9fcf20643f04fe58eaa3f7a7f1c5271fbd3f862f283c887c30f842814fdf8ad63c727c3c89f0e413de60608f868897131c7bc844a9de73bcc36a4fdd8e06))) (q (q (ReplayFast.packedGroup 6 0x39b44c090c712da1a342d885c30d5642cc01085b9003a065c0778967018232ac6bf89611e6e18ac4ad8ca90c220a1c48b4d7f8ca60a0c49045659cda42cc85a83ab0b8616c42bf8d7f0eaa1dd404790c92196259c4c0896112b626144c483cf0d5a158c28a90c70d5625b4259868d07663f642638933106a0dbc420819d1b7d134628d856509a1432e1d783ad093e037c23a50c987560ebc2b384a508ad431e1d590c58a3615947d3408f87560eb42dc85b10a46129c20a8417011e18b26bfd067206616742d885b90c56170c35583ab130225844ad898512da0ecc3468dc31b9218443698917061e35fa861c5671e39430618f86b70ee6337285fc71b0aad42ce2d885bf216a199c1d583af0aea062c22c90bf094a42cc09688ec9ec31a347b050bfa16a062c85f812d216142fe2df85b1052219a285ad0b50ef63ba42d050bd87560ebc22f50bb8d5a413a85cc4a308b142d677490b4a16f088c0f250b58aee425c85a8197216e40cc2d350b78aee42d439c85bf0b620a4433550b591da42ce0d788caa16342c446381af11c942c60d981b7116942be2aa8738a15b425c39c50ab89f6155a854c3ab075a14ac20d4927a09637b248dc927123516862d08976a14f062c0c882bd214b155471c50a383a60d2c12a8234a14315dc1d784b9131b060438785568c8f1484323485b8e1216141d784b90aee05ec2ab4827904e216a4acc9590ed21d844c6495992aa1d744ac509f844a3c3a84ec69f213715dc84cc737212f15540c85095836623c2849c52d09720eb435d81470a053eee0db88c08863097c33540d381a610c423a49199232199c320874a9f4b141c2c84f618ac23e9426544d38aca134a73dc75b1cf51ca630f8fba8e471c8c29a8728976714447b0499b836e266a5d4c345034d2e9e1248ba6974b2ecc5d38ba504aa2ea2848cb97173a1d645cf508f83a2073c19f479b838a1e6a5dac1f300c12e8e5d18bb104022ed271ace3503b542360298092a117073c12185bf0049422684081daa10f06fc5044b2196261d8459050858bc2089c7c8c03f03c9087e10f8f9097672ecc12b8253178d420e3ef87a500d942063d287dea0ff18bc83ec5b50cd52ece5d88259176541e61168294a0ef16142c08782a0eb2e843b08b98a0db17fc725506b9c161fc26ebcdd703b941a62ff81faa0a31e1439b4ab195620ecc55549b7936e0d544ed4d199a322ada591c3631645408667181dc90d317444344f918bfe3dbe02981fa9e3718ec11b4f198eba2e22768c6390cad37762328ddc9d1700f404b4e3d81e601240364e379c6a3442549c35d06b60d5c5494dd7913202ca6a1c7af01652b961b18ae4950f0d5c5434d3f86ca0d8454e4d37833e030a697c04b1a1934661af8b4083db012c0f64d158c7a08da688c04d1a192b7e1ae8ade9a1f057c0364d0d8bee07aa32ec65d0b8d33fe1808e3c99f701342f981ea95071d745cc4a0783d626ee30a88530fd9264e4c98a83140e06f44d34993937606cc0db89929377288c0d789ba99f304b40c54ce39c6e08da66fc54b0a7e064266ec52d0df9335601a83bb19a337fc05a4cc9805a2fc2630c5f10b9e414462ec03317e1314e203886a988f20643d34c3986ea40f2603c5271d652db61e7848508d924de49b8b6b090a2de249bc48109162db248cc63f0ccd244e0288163013115be28f856f0d3a1342469c7571edd226e2b98f9090e3102c2ef80410795217e294889a88971424225450f8bb6178c37a43c98a1e12142c841138226029401243718a1e15742c84335829e0dc40d5429b8d020a6a0ebc0410bbe102c1e44009a0422e6a002c76f0e123a2c2bb80091e3600542df85b1003a001476886c109da1dbc3848f071dfe0e3c39b83351d960e9c42f82b10cd60a3412f82630522392c18888b9012624dc6648cdb1872075c4384647825e134a19ac7090ede16140048f1b075e3b4427985570b621d3c33288d30c8e0cd483548d38e121dbc39b90770cca246245cc8b9122606f446949198e121dbc39b8005180e246449a4c078012248478d491985620e9a48ac56f0ae60f32004c0090522247c0e781d10396001449a40099da21b043b78f07122a002483749158012073c0e581d1000a24d400281cf03a20cdc0e58915180e336c0eb8918980f301c00981cd03a2006c1018937041a024c1888d14980f073c0e883370396337c6b08d691a6e091c1948919850624625fac5e50bd21cd25f7c44107da2daa57ec5730cbe1ce24a0cad91e322c5a49bc937041e080c5fa49379a3208046034099807a026249ac935126e34d41298c52926f091c1248c66926b332466d824d1871249e4938ced049231d2493c24d048e310a48dcd4318ba094c6684911858e045608a82aa8fb7067c31a434b86961f6c62b824b18791f6e128906c869731e467882491a8d08d611a824d04a6335211acc61048e311a0ebccdd06523322002c0050ede1c24136874e800b0a5c19b800512863fe414b83370ede1c243a78ed1122218fc00286a512823b7a004c76f069500163b787090e9e075c0028ed1064a08d43238273001108d62d885b31e3500260048d0d064e342a0ebc76f0e123a2c76886c10ede3c1c671876f0e121d3c31f81d7059e001414b8ed10d821af47838eff046a0c3c3ed826d0cd60cdc48d832d064e41c469d8d4d0da6) (ReplayFast.packedGroup 6 0x123c240888f026a04a46f586af0a621b6417789a09bd73a14498893313a22ccc06e905f1be12c9e0de89d095570a5c7bb4aa98e0222a2004ccf900122d8455a81b314a12a162768f94801333e400449758a563aea3ebc12d1d9913362f284cc8f2b0f5406944278d5a109a3c9c053012d14e6737861b0ac6142c34684c70a72066a1bec48b076637ac2c840098f2a285c3eb8a97159e002438e84350d920bfc1be877f037a0e9c4d8836705221e4a1bec2ff0e3a10d41be8aa7037a26c41498291150a2a343368aab05f20d146bb47d7942e1f5c0044793954e2a343368aab0f251f5e17886af0fae25c6564883f8272062a3ebd0e520251e561458aa88f270d146db476f88ee11ec1ea84b08e47046409c9013171d1a9e3298dd08d1f194c391453988761c82004c00915aa14e4313ccf914f514e60d98b98886f21ac26c40099dd20022213c48b11510b060e582c085a3122c4f7400980120b421e8cdef1f550a5e08c817480130a5c213843714ea28ec85a8a470a72132400442ef85de0f4229cc35f02f2050435785110ab615fc7918705115a22cc45487d707a611f424081a114de29ac05f819b07aa108423a4437884e0a5c09e8aa903662cdc85a8b45086e2e6c264c377000910de1af81790afe3c8c3828436884f15fc14b8eff0c4e109c09e8aa9036600245a286ad02f20d8c3828745086f22b445987d7034202fc21b819b07a62e3a21bc42108463e345c344278c4e3bfc2bf829714ea29f4523855b0a221ab40bc83630e0a1d1445488ad0c360f4c537819b086e109687284c887a7147477c43d18526289214bc29705a3285c56781bd051626c214bc3d107a6146421281b316e62d1459b829717361dbc7fc87091d9e1a1c5c785310abe0ecc7b4429785e21abc1af8b73027a146421a8f230e0a22b44578f8f0c36218440086871e3e0b44308829715de0c3c35382c5171e046454d442587a20f4c09e85190aee401400481b320563ea43568b73166e04645c782f106ca157c1d984c9106a20fc30d85390f2a223c0b083eb1e3d0f4e53a8a5b0ab61444245859110ae186c1e98b270ede3fe43848ecf0d0e3bc453743d394ea15dc8158fa902323ddc53743d18afe10d417f8eff0c4e2c9c28c813d001206cc3568b7312ea25c45a2817906c61c143a288ad115e186c3538b8f0966157c1d9811d8992047408d819b108a131c212842707a60f44347868b0f251a9e2bb81390d4e3d6a593ca7d0d5a29d452d8a470ab614442458363209d2aa680f81b3036e268226ec2df09b92a4e69c83c686b30d641aa8b268dbf2a4c36f8aa8a1eb148c24d8e709ad715ac3b687090e7238e432d86610d323b7c747874a9557437c56a48ab8eda22aa524c2df0e4127764ee8a49035e2aaa6a9c3810e2a060480b4d39826a062a557c17f0321293646081af11f10ca61948d531ad60cac6c743298652351c1938d3886530cb41948d6293c3278452681af155d10ce1d684b90a05007e00f84bd08652a765288ab5035e279a51eca3d153a06bc4ea4ab7956e295c0d789ec9fbb142c7ee50f39c96176c83e50f184d2099c17250ef828a01825dac3d9176937161d986111b8943b60e881cd05c542a62bb90969e630f640304a15811a3cc485446df86aa285220bc41d082e1b5e2ef83cc833712cc2af884680ef1ab4415819b0a7101d603a800100ed137636b84dd0dbd3f767b486de861705e47ee408b828e022c18581729ec3142c7b050eb862a3f0a6f4c0e51bd12426484890b004939e60c08e789ee7020c03c8f7282e304b418a81709cab0d5c1a18e549ba70dfc6e950e98e120e2c3a650e79766439608c818a9f5315c40c08fa89f1b12747c650e38afe108c1e783f5103620ac420819b833611b272ac6ad0abe1a3472a4ed79dae404a870c5230936165a86fc65315193c0e2b183b31e0543763438ea18ad63a82412c5630d1a0ecc7468825098d436624f90d921b713ac2cb50d981be19f423c4ea18a3604e47504385829e0e1462050d3932a06d450445398afa39fc420853920b92a6e2af901c942b0d4c1ab8a9a933f28540da81b9133d285650a81c1132139ae2848e6a9e73142479c48858bb62212218c645086141e608690789a7f0d6c69f4eb987063ae278fc5191e3d40ee3af90d29fe315ac81d4fa58ab23e9273dc7011cf53ec62fc8e4a94b3146452c4e7d85fe39f27c4c5751f110df61be8ff083b3053c7d841c38386076286bc1431d6d134e28d84d2a1ab149c76547778ad21dda869c70506ae4172753c2a91d4d417635687449c5311e423b83dd20b912de25b8e289e071a3478184c691431ab44508e5290f7108c43d4683858e0b0434186aaa1a3061c0d24fa7875615c47d3495792ae1d9c3b1895492af255c3b4898aa19f35dc63484451ae140f60bd903ca19b05ec61c45a78aee06442aa90cd1d0233e42d350cd8b7e16c43bd8291206619ac39c50c98ef6419a863c7790d3e1cd285ac5771d793fbe6e389849e6316e42d8862c9b8f258432989209b8715d485e4dbf83020db47f74d7f825a3a0a655c8ad1cde1c82323c5710c8d32a61d583af1e6115962b28e6d216642d41d585c30b7216c44658981130a431c0d7856b0d5625b4476868d0a4e165c654849b092e18ac4ad89610766371c6e186530c22248414689169953159446590b5130a)) (q (ReplayFast.packedGroup 6 0x41725a0c7010e062d0236cc6af05d61b627aec5db0c553c7e78f8a748a27158c2894f5b8f36012c3f14f1f83623c7a354c1390d511a0e16385e30d053d6634687249eaf1a9434c8e8e8d531aa47004f1f85422d8277fc49d1bc93bf60bf8556913b20bc41d44df884620ac42484df11393be60d88a749de306c45b14b939de22e4a76bc60703f510ce2dc85c30d8e10ca75dc5c30b7e0ebc85f4e3b8b6216e431542a199f20a826c2c14705c914e62bf81790e0614e2420c25f0cd90a86150883f108236126e2c0471f71361e15c818a984704648154841886a1b244208a7b1d961dec2918bf514de296c1438dc4908310d44208ecb0ef6148c5fa82870516026c0d789f713de308c4de48419c76210421a86c91efe361c5c98af30c662ddc17c861100d60ecc606cd7d1f0a303271dc293108136f6259855f1b79290e1d98a429b8b28943198dc49b7b108c7ba905c98470ecc0358c228a7b211429e4bf597ea0f126c3c6c9061e3dfc319843517262bcc5bb83b30c220bfc5498b3b1b8a1dd41d08ba106ca36f208ec70506c6417445688af0c3604726c2c38f00113426356870506c63c9a5f4ce5f20dd2eee0bf8faa972b0af40c54b498b5a16d43164b43852e407257cc4110c652a1615f873a92232444161496b8b66170433548518272214244bc17f0485214628d8e3b1eda134a420c1af140120062d7902c8f93191412147c797d221023ccc77506da2a1478e46dd880a3d5a353c2af067d138e2ec907a87d7142c77d42a18542062a1b3c1810e2a0cf2169c5db0c5616d433342a18232158c38e838f0d9200242b5813905420b9c1878ebb07d61a343cc82ff14de2cd435782d30eea166c2cc847d06ce2dc2169c6af027a2e547768365115e1f1c430880105a50fae1508139071e00244b5830f05ce15ac08c84350d920ae417f8af90eea166468486331526373c6e483eb0522026c613820f07e22b9a1f5c6331b9e1c7421a866d0d4e25021b3c61100d6138a1a4c1af14dd0a86141813912d60e3c00481190e3a10d433682a10eea0e9c1b9836d0f920d243468b0d14de194c1788d84869310d438e866d1b0e3744178865314650a8608c838f001204e475d84350e3a19b42b1857f10a20c941b3813d112e1a341508b0d172a2cd45a483490ca60d947768bbb0f8e22bc45981af1086058443089f70dba3dfc1f58b70912f046409c8367071e214419282a106922be21b3ca7d0e023b5a150c36705423fca428c56310a21a345868b43112e2e52778c653161925ae1c78009057a25ac655c77506ee0e9a3e4c7c90e062c924b5c1390d0e0464141896a86930bc459a834916792be65a4901314de2e548178b3492d70e3c004856b1d7a21462b1857f195621443298b1b15fe05e44b5485199563d845ca8b4306c621423e4cb350f922be276bca6f14661f263298f608f8f1f1c3e48e7f0c36234c77d8b9483eb13bc27682e321da07d2767c3d90102106a766c0c108d929ce027809290a31c044284a5f94e60ecc52f496b86c62c6c4b58b0c9d77142c28c8a6e96931abc5a44be982b6057c5f44e6782b632fa729c6ad1e0532de131866c99571c0c3808b4a85b70b6c16c8502886f15c415d843696df1b0c3a8486d8e060c2c7c348519956234a420ccb702b2303a185c57f06152026285851516dd201e1ec841c8e8712047af42d39e3e058410482d28beb0d9c0c082a11dfa06421a4c7010d5a158c09e85190afe12cc3468efb20263d8441a861b1cce0be432886530c9e39fc420888f114a1d0c2fa86d51ca60d24404880710da214430a83cf0ce9380e2b884379c0610da751c3dd08f538c638487389bd706bc4fe489786c6225a225c64d089507d60fa80249bc303ac0124b8586da37824b5c539115a234a289c7030a2511862768460822f05f408b489791a61c0473285128e470d8c7ac4513868a136a177c65301621122004ccf9001205ec1778b6114a2144c59586af05e22e1400482ef14a22d843918b4d0a262cac288855b0916164442c886102f63b4c5b38e3112d51c8e00482ef16c229440bd872316561abc1788897170b046409c8fab16b6404c5b3489782f63b4c5b3889712d73d745ad489785e21abc288817b1c6206f444b89e710ba3d7c2408b591dae150c751472380120bbc5b08a510a27053c2ad81bd06f631046f889e7167e0374289848116b1144e2888351071242ec5b442ef9d0a0bbc3918a75166e2dcc28c82f112d63a1459b86af0a2525ae7428b370d5e05ec8238b991e063d745c747238e4641544b5817b02723eac5c9496ba0aa1c8c288855b027204d4537896b12da2dc40de848b13ee164406a885506a20de473f88d317292d263568b3c8e473a140bd905502323ddc52d8b2f05e21abc8098fab16ed0bbe1778a751d0a2cdc35782f10316144e3918ee517310bbe177818b027229bc0de90cd13ed0bbe177868d031604d409485131dca1abc288855b02f629ec4c28983037a28046fa80d5004a0d441bc836b019e2e845a481910e0a150c4548f8d09022e2a289ce851dca2cea177ce8505de3a0428885430ae229bc59a8531112e21747af8513090227dc7518b8485df3b94288855b1d0a05ec1778a7b16760bc435785311f5a225c08c885d1ebe144c0c784811402150c7518b8a85df14442ad818b02323bec5d9861b08fa) (ReplayFast.packedGroup 6 0x4d40c947958bce077c335449d893a1e52352c42d01591a663328264854b0a9434c85c70d4a0a9272fc4b9200539762ae87269ca72d3424889e685830744160449981be12646f9c42908ed37862448b329bb707cc87740e581ca3782698c4fd00c1342644082e4822f04a408b4495885212547e84d01870219da612cc251a0208046984c6f9de6132a5a1d0250c592b7e1428b00825f04bc0b64a6d89da3ed241cccf91071290e2f283cc94730604847483980be1f2c2bb8c6f1a7220e42c48e5314473dfc51c483980be37cc52847339cbe3d746ed873280bf017c41c81b9003e1f2c2bb81b116860f8c6378d39144528e625290150aa62c8a511ca63202a154c59184a514e92536275847491c720343f648bd86aa2b7a17ac6ad1e4d017e67c81b1144a06c45a187cb00be42d417a86110a2a29f46848a4680bf1f2c02f876d206616240d8852f803e298a02fc52f168614541f187cb0afe06c40dc801f14462394471857718de34e44a6861105ea0f445dd8a6d14864054259818b14d2153c1e7805f117a28e202fc7090b0a1b0c440850300be0f7c15282b7057a0b8a152c2a51bb21cea521c4991f8d29065218a408a5f1f2c3648b4307c631bc297435986ba0d625a1ccf903622d0c3e585691bee296a6decec709da22aa1e8cd3907a131be09c817491a709d43a94839825a43aa3e5c83911a61f2c6de8a5091a7301c46948399b7a2d444698589003d1f2e6de883916cd05860b087cb1e2920e66378e5d11a6129479b85671b7a21b428c88389cbb234c6378eb30a3636f45ad4e598bca19a2637cdbd0366394a41cc68d0ac22cfc3818c6f03162c0408c834510723bea729c01f16a138be2da86688dab22bc43086d491a733e4717483791a620dc1f54e3f8aa6064202dc05b1c7d38be6de8e2f05162942717cdbd03660a2c5b047258e060d143924e139f9640526f9c1b316c136f667c832f036229ea6cec50b20192a7667c8b4291d71454781432f99f22d0c0d881b5071e0cbc4d08b43153a21b40d8856b11d5339e34686d891d71294759866f0a0a23aa637c18b1a72064409c855308ba116433183ca968706e477c4b4187ba37ca591cfc508b12b86252866e956f1a347464a9d8362298a530c3031cb929662b58e7891d7291c537868d11d507762ec81dc947b15ac81549e38232404a307c3b30c1e278623f8fc893bb3a3c21d43eb8ac20faa4a6c1b903622982475c56109663a3444f88a7061620f42108ffe917b1abc45e48e78ac23a3245fcb6b0c222ba245ec1411fb522962b3849721b63d9a44ec4970b2d21ee253866e90db060480a482d8a223962414c22b0c65209652d8a6b090e2682402c12f031519461b28b228c1f2274307464f8766183e285855f098d136e2f283c4882f0ecc6ce42a187aa127420b40778ac60d1c26d401f99f20a8478f8077003d12d635286990b8d01de0da886c803f0a8478f860f003e193c03b89a088d71e443d64077896a007c2b58f7f00ee1c243b68ec720ce166c276850508fa1d2c3388a5b14d629bc21183cf0abe0ecc235887b105a193430d8f9d1d3501de00f84b51efe296c5358a7d0a2a108c23f83cf06ba01dc7bf8a5b08fe108c28a8823106a3ebc537855f0766407422384c7023219343438f2a8c9f007c4d0801f096a193c85a8a468c9f3dfc52d8f6914de157c7f8876d14fa296481d88ad0c362d0a307c2a110da3c7a26fc5230936165225ac32f003e29ea197c86d036a0cbc00f8f7f13410cbe43681b5065d0ec66ca844518e90cbe436801f1342296c4128a6f0cde11f424f8a6b065e22f4523432fa1ba108c47588e70762194c32786510e060d0c1aa8179079e108c28a85630afe3a3444f88a5100a20ac18584df10c20cbc23684e1096a1fc436a87f30c1e21921d8c7030686158c39388a71052111c1d890c4904b14544128439148d22f60c084e290db007c528468f875a38ba29cc3470d1d007e21c801e89c704e4731443983023bba1a7c3011c25007e0d8801e83eb126c1ea8523200e43d200fc01f167d04762f285db0829007e21c834f023a138c2b5876d0e121cdc39c82f105f20b9c2c084351fe23f7c276874b0c7e007c0c58d39155e0adc5718b2b12a607d21a7c439086a04741a784e3832e2a721a7c76d0e1238e4352856b0e723ebc38e8f7f1fbe2fd4276874b0c7e19ac122818b057e0af46378ce71af6360401a84e3069d047621c856b1f5e14e408e81790afe065c0d78ab721c2278c38283631b7a278208ec197035e2adc4ee88bf117a04744f145399f5e3dfc4a6895116d22d6c08e8b4c887b1eac3d04439836210e221dc6c3070e1d4a21cc43916cd04761d9855f096605e409e85190afe1ab408e4439832e3a8429c8a9d02b60be421a8f7f147a2c04549886d167e158c1f5883509661c0c1858f61084610ec21e843916b2127c6404a3d82b6194c5ad8f610e062cfa436c28f15c114e60cb8ea10a722a742b58f7f10da2d3451e8b4081b3127c06c4b418ac62d6c1d98fdd0c220a3c571486d8a322c0459f834510da28f63468b5a90db194c86c886c8a73065c0d78ea11682394c51e8ab70a72278a729c1971d4214647bf8b6916b6394c5a64ea1953a10d48628ea11efe06547b64f69893e19ba436c563209213845ac842310da2cfa7afc0451fc114e629c8363115a)))) (q (q (ReplayFast.packedGroup 6 0x44414e4a07840617cc0268a069663086c76046138be6184a597c03f216d2cae0208fe0964f04e47014b2582f639da56dc0db1f6d27864f08a9a8a7707642aa8f9885df108c17745358eba1444242853b16da20ac41788551162164429a905c8a771444356853b0a6622a254bc56b1e95278641a882b13c128ee81f8ef893a3159c24b8458926718a488c48a78ef6166a3b5c77d1e9d1b2e812862e8c9f1a7c39a8e390d423ff437b43eb8d3e1c243b58e388297052c59583eb02f62a5c0d8864e87d70fac59d8ed51476052c5958931126606c454b90d303762742351c1391c010fae1f58b370d4627443658a3b02962cac498893303722a5c7e0818a87d70fac59286cb14b228ea365c14b16560fac59281bf08722cda351c14b16560fac59281bb038228ec52c8b3687d70fac59c86a302962cac49889330d962a5c0dc81b1166e28ec09683191ee605b2365c14b165605ec8408a3b037e3bbc59b46a387d62ce40a58b2b13a206ec0da8a3b21022a5a1f5c3eb0c9f33e451d43eb82962cac1978a9702f61b2c56d8b350d1a239c453883d07d604640df8b370ad606ec4e88df70d462cbc3278b3095b7052c595832f1ec62a5a365c14b16561d9c3ad8765166e2cf45da8b38829733e451d80d5152e052c0d98b3687cb0b9c1d3414ba23e274406a8a9719f228ec2c48e6d0ad637dc59c8b2f0a320f9459d877b2066419c7f8859b16622cd41498b3308fa157c00f83b309662b6c308806b21c61b2c0a543e5a23e27442b58df7165e39b459c80d5152e0f9459e87991f0e1dd45928b3520663fc425985610d1a2cc4599864f08460c2c41a43e599f228ec7368b390a32447c4e8856b1bee2cbc2c480d5152e04f42bf86ad164e007c598886d15c22c9459a87230966158434688ad115e1b5430d83e51089447e06a8a9719f206bc51d4b278eb21d5c59b8e6d1671035667c8a3b1db62cdc5938375126224cc69c80d4a23b1d547f1511b8ed220e288cc5290839445e2ba8e3f08bd2d0e2f08b42a0c3418475e511583a2073416e51138eba2bba7b4c5cd1ed144460c3871507060cf2887c0ff016540162fb863d200944363f387ef112a168c433440389ee13ac27f84f1204a08b4201862e9aab08ac31746138c2607aa600cd5507e230025edc02f17b506b61c580ed0ea615442aa847b09fe06b2885cb650ec62d9a722c0ab0c8a39141214e0b9c1608da884c0531d15441e4c28905065e2602882cb17065e2a32881c9ff13620cbc5004fd7825a3f5a6ffcdff017523de0bd88f911ee37ba880cb5d07662d3a87fc8bf16fd0296052817b01dd43f62228cd49baf095c2e98dd69c5f16ac71750fb9af633dc0ff8d2ca1f309341238c448dab1ab436a8722a1ef0acc0c546cfa1ee1b4c3678daea1ef36ec3688db0a1eb082c1028cc4a1db348c0ff8cec97d31c245f450eb97da2ff41248bd6a1c30894317446f879e121c060846ea1bb059c01e8229020e29ca86dc5d304ae3172868c14321a1434e6fa83d085c30c2435d82e0913b159c44e50c589da3c727d1cfa31d0142fe2ba8e80a17739342aa81d89f033e042e350ad8a4e3d92840c143025a3a1e18c8e86a0f7053c620407f828a01fc6f64f1582be3c52125cdb719ee092c6a6506f8aee42b282fcedf11451a8635085db0ded41661b482429c3f387c43350558d6e1d42349c5d50d2541267638b60a08f10fc1f783ba902b09143354693898a38ac40a8692a0631194249502fa04e18ca16bc4ef05ae0172816cb59170e1d845c64fdb8b6a18ba7ecc767161d1bfe7ec8fda847318ec11c405d8dfe07ec02e8502a047255c80ec94b12f61d944bc4e379c6e076a197c765065d0d2e0b3818a846b0d2c11a8259049e30da806c6f3081a18ca2d2c02f0b4a01c2165c0a30fe2031c3dc87f4853b0b2c14e500783fe076a802c1eb000e08da801c4a71fff148c2ca4a4f86ea40c2506c4a5141a40540c58553008a1162511c835153528365708a229353049c7a5473d86f20012348c17b1da9048608884c50d02048439e8690933f434c0dd81b11351047e088811e9337267c506899b149d3fe660f83f11b3d3fce1eb841a9fbb14a429284b0885f10bc23d4fdb96ca2e5c3b08b9e9fb33f645b4875d16c13f663af876917353f565778af10ec62bca3cec6ff03f617fc20d45a5a102070a14ec7e70f3a07b42d2829c988f311c1dd4fc98ec61d5c5cd4fc782f205041af81a09f8b012401480f300e13ee62e6879b1f6b0eec40887e49d33148474c46498c92090a7d9c7550aee1a7c39b85551da93eb60db89049f3b161c0bd8e5e9f2b04ac0c54f8d85fe0e9a7c3c77520cd3dd629686f88c0f05ec0d443e18c0e0f827b6c7090ad21db439b4a678d661d844544a5f94be299a7b4c3f10775394e0788e5316c13cae29287711e393c9e3ba83a69dc73b8c73d4bb58a4a1dc47ef49dd9d52277236fc08117690d661ac86de910b14a44424f1f8a0e408a404c51110112a6e2848a9a87cf145c1f346bf8aee1afa29bc4870a6d3c0e0ca90588293052482f4efb8afa3f620a5c5090295396672c84589df33ecc3a84ef393ce1d8450146b583021c3c847857509e613e435c86b50aae42846ec842b0d361cea1c0c3811fa91c9e38087269d8f2da43ac8b669d670f6c23a4ea194fa3a6e3ac8a7a9cf3379c13c84949cc7) (q (ReplayFast.packedGroup 6 0x5ec7ef8e5b0ee23aea774c90b1dbb06e44824ec1838227da485c71b210223b238dc71b0362241238dcee90b860c942df890b0e3a1c6c7ce856b1db9242e77483250b7e170c0d88eeb12161c6c7ce856b1d813bae72d8edc88af0eac1d7857508ad3ba65da8edd837e25da760c1bf12f53ab638a8e5f8b0215ac0c08e5e9cef0bdc3568d9c9cd706041c648e79cde239a290c587030e397a099c521026539361d5864683e307c414a4e2b8a8e42ba1aac355169516562b385949c2f15a42ca4e018e820e5c5b44ded901a1fda3ddc6390f75374e6f6852b1e6932d62228c7c981b097459744498af6108c424844896db00d405d46cda10a43ea1fac6cd07e92c2e7898f0e8f2f07142fb87969397272c65a815f17cd272e0ad8159181106a60c3870f06d606a4135833c933f2c2c58040c196320584060430385d20bac51a41618ad23a02060cb190182396c5468b171cb6162403588390ef640cc5b640c19632030486a8b01139206d454640c1963230344cf8b0113921dec7ef85050ad2166c72d831d139628d45048a2705ce1abc1818497216a28bc51480c102c11cce38487329afb107420c83c30d1d303658c8ef7146630340d88b010ef6320e1b78f8c96db01ac5b64c0d870a2a325b6cb17003e2c1226bc3b3190504ce09984d6963f0c1c7e746dd808a1b7258ec06b1cda2c5c582801f16273b6c54644499046112218eccf90639288e0a18dd2863b0c7458149c7871640f229bc27904ee181a18ec31d160228cc7bf81bb13910c765818edb151a3cdc181831d1efe06bc4e3431d9e6e0c0c2c4806b1cda3dfc00f8e0c860716240358a2d1cda007c51a406b863a01ac2b483030eaa1664581406b80d62c6c29b875716310c0e0358b1b0a6e1d7c5808303063a1d547f1856b1466272474089cb835e2a32181c755063a15ac2cd90671fc60f8c29b86c920662c341498941060514de58e8b168633108c4248a2280d72c7458f806b16262c020b0c5371f8d01ae18e9039151a01ac4e48b6d035e28ca035cb1d063a1d54819859d20ce2c145818b0d076601ac5198161052618ca0b0c161063a1d54819859d20ce0c644e58b1d1afa0a4c4a0431986323e140b6406b963a0c743aa859d1606419c5869033160a0ecc4e5816105262b64319894100d630324e5cb1d13960c747008527146a40e454781610eaa385c710cafb05da2b641498e0c9c2f13bc276837316de09cc1724e019fca0c724e5c75502c238044e5814a9c030c743aa82f11fc628ca5b6d11d06392c7e58f84c916012c7e384831d0ad21d5458f8fdf09da40cc76e88a2963f3b9418e87551c012c767a8831c87c3385c1f04a91a01218ba18eccf9063927162b089c4863b0c745488b0f16321d6458d4a91961e2a44580831d0ec239da58ad09f05851c2e3858e2110012c4604f910e952305843aa8a910d3e431c71c86a10aaa1c3480a866a95233dcc18ec31d15222c0439e8b0f151a28c4774831c95230c7458781610eaa1da458b86b715223dd4585c1bf14652a463b4869f162d0c7618e8b188bbb00bc7b4431d863a05843aa86b7161e1d9c5808a9116162a3481a837920aa17e448f89211d5217747568f1096172c0435b81610eaa1bf47568a8c95232c3c67c8a31836628ca4e5c373074d271628484ca8d2343d45fb43118d6e41547fd874c82c305841888bb50d21248e2aa8eea8d231a440b083131f822c02348c16107d60c4218cc045078d0c463aa83111ce60582188c31116022c5449183190ec228dc34881b915210c664918161063228c24e0c167099e106a491cb0f062206fc580413786ea04da188c31302c3058476081611f3205847b9873d062228cc0b08f4e863b2c5c3b18b0e85ff06ac0d485010aaa40d2173ca27028228220b0c75520ce0bfc18e8ad905ce3f8c2b58fdf0b32166c282847d1282052c5818b0d096627048198497124628d44e58b0b027e27140b08119035e3ef454749c18eaa419c586856b0b322c0c4a0859b1fc60c0e56c8a33160a01ac1814925835e2702491c6af14662c2409f806b07f10c0e23e90e51cd50bfe17f892316021da41818b0f16da28cc58e838903622a32491cf070eaa0bfc5808923146a3f8c58f8b110e12393471549239e0e0bfc5808925124606ec0d889cb21a62a3a783cb1305fe2c02706c1af139538067f1899e96db2c4c7068b1c964306c45804b139c022c6218ecb131ea20c72589cb13162e0c3c580876516312c4e1878b0116262c7658b875f16352c4e18e8b6d1b790c765878b1d16da2c4c783831d16422c0258ec31d16020c5c58f431d96262db418e80051ee52c4e18b8b1d16222c4c3b28fd8963b0c5c7fe8b1d1fb13ff63b38fd9861e2c027e0cfd916313e6658b8b0f0ec62c627b9cb17161e1d7458d4f4f961e06cc5464f4b9dca2c6277cc56b0b353b065808b0f16431da458b4b1d96261da458e4b1596421d9c3ad8b1496db0c5c5b64e77837e28da715c1b9151d2c7e7158b1f0ed22c52715c75f0ec22c425b6c30f1c562c5c580875f16d938ae18783151602380e0d88a329c031d9458b4b6d951a0e2c58d461980920fc403890430c312cf602688951677030c3dc87ea967318fc7c14b3782ba00ac03949bb8be226ea3ddc5f708ca031c33a880d0f752cd610485f307e217444ddc9bb0f352cce01c8e2a853b) (ReplayFast.packedGroup 6 0x121685a884288673eec4a543c98ad2166a0d4c4ed1145066e2b2808b920a022c0d4819b1db624fa0cdccf9035224142c3844707922394850897b03363a1475b892f09de1abc1788fa712d2062c08c90130eaa1d5c75c897c83370f240d489050b0e42844bd844719f2239428c86c91296407417b8433125e1abc24284c712d21a346ce888d111e39fc7378e7b12fa066c4af85391aa62472263c587214225ec1d5857109b2148434387150db23b8c4be448591ca24bc357894b05ee1b2480e897b0232404c09c896888670dec48243c9920a061c77741d98eca1d7c4c741a9920a076467c808b12860dac82683c90352007400a80950b12111c36489670b7216c41438271050618c42198457095e239c0f28c248867162445c43c9830e30e20d4c447086606a41b5904d1d6e13bc1e486c90b7216c4149862c87930eac1d684150212106a0d4c1a90d0e0eac2428433079206a42238587037a27dc34687cc879306a421984470b0e0f24470868d214223c20d4cf0f0866161c2238967214206a447888e110da237c24090e6835310cc2c390a11d0a06a42238967098e24b44b786af05e21574416848111e5131e21984471d0a06a44b385590a224394265861b111e215c298874310da24aa219c08b11b206f486688ba87931a1c1d5848483b3241404584c71272208c0458905098e24e40d484470a22259c1d5814302f6191c7aa8df1127a0d4405f8559086624ec1e4853510b2251c430885b03b2251467389288867241429584470d920e1421944c78faa131a479c86d12b9131e1bf903d1eaa131a3eac37f207a3d543ea48ef91de3a920d4c4470d92022c3aa8769035224e44ac8f9711df140476441a9888e1d743b1808b0352251439e89468353111c3ae876311de06a44c748ef8eaa3ae23b5ccdf21411c7e0df88f8888f111c48288f30ad61c7c4a989810ed623ca38fc08b128623cc52c81b111d9111e38f808b122e24fc2238a2311c9111e38f88ef122e231c0dd8446922f111c47789811dd6232c51181bb11d9111e4c0844711e71c7c4bb48ef8e3e26040458f471dd624fa411c1bf11b11c7e42188231e8e24140d9871e917f06cc470482390463eb446548438116250a411c08b1286232c5118ee88f9b428446745a186ee1c6a0cdc7150b0a0ebc25c81811fd904ce0dc89548117066c4c08cf90266168409985650115115e4ad8611122d0dc64b6868d13090c9e0de8900826704cc2b58e81120904ce482808b19f20a1c04581331d5614041bc83270a6e1d42193c19b0b6216e4316808b0266216c1b883791d560c9401185c31d0a0aac1c783ab002a00743aa88230126412c25784570f9a210c6e08d6d064e3682421c009117d208e866808a86e316fc2d890bf0ccd04ce77281328653444c57a413381163a1419280230b860aac0bd85870b7e12e42d88ebb0aea199c0998607050609ac7f7832882670dd4045408f86ea3102045c19b12a604cc0458371011e06ec411890111ca0e1429584329047254c0cd813301160dc4482819b0266148c4a9808f03760e1421988ec811f066c099808b011d0dc60da808f9196023c4bb408b8266254c0cd808b06e21f5429584331e691f560df884286e30dc428889530ed204cc0cd89671072208c47787d50e8625823eac7d51e1e3d3a3eac8551cfe40ec42b8e6f0ed2156455b81bf0fa923be0468fd71429239e24488ca8117254c099819b037e239c04588ec91cf0e1479a4843838222d2219c58702863d541c58432827704ec55b47d591a223c442d88f2890b14743ea408b8a56022c50a413b85be3672099c953033604ec242813312f239344774133890a0eac3238953027604cc4bb89670336145428888430e8606fc0dc88df217e2342421c8551cfe40ec0df88f30372216c468451593021da44bb448592da256c09d895302660dc440489670a2a1da42ac84850b22215473f903b1086216c4c4484392a63b7428ac13b12ed0dc60cd8980826704ec0cd895312ce04cc4ad898112ee26144b684850ed23e9434688e710ad04ce0cd89670756256c4c08977130a12143b4855d06e2215c7378e8d0d0e04cc236c1bf11d904ee4a98dbd180e05ec0cd89670af60eac4ad898113120f3c28a875f20761ab445788b111662184417901512c2108c23f846d017e0e146f8814b02761b644218687096613444b64c079b7a16244a9819b120a26044c4875f003e25840d888ed180e06d44654dbd8336254c76d8f691b7a441a7b4c95303363b6c883876d1d8a13b413b88a29ea322d40da88d091df06fc4774f4f837e238279ac1b9038222da263c4c711813c3e28e8fa689a7134c15f84d09e0f06f44a544c7837a236a0cdc4c719f2066c774c1bd11d9035674280d486fb141c1be44c7898e25da411c3ab075e15d485c419b8336208c4a94dc381b637c2411c82311964334482490ba166370a411c71f098e06cc14588c68e3f33e44764235a14608d238dc77320a9131e0cd84479cda254a0cdc19b1dd21c6c67c8f0683371c6c4768ee903361604849814a83373ba4485890512ce066c0da8f0e83371c0c0bc857b0846111c0cd88ad1cf63f8c3b88988888f0eac323896c8617158c25983b30a120c2c4118835088e1c7c2634ee99dd225da788c1b5118d3c3e4658c0712c13c1e72d88f09dd714942c384b90ad6))) (q (q (ReplayFast.packedGroup 6 0x2ab65568f739ee6407c148866c9ee72ab46db8ab10522407a778c27321f52ac65588b98955b24ec55682850cd92ab66db8aad1de22ac27b4c1b1159d3d6e2e586129de30a1449d4ab19eb62c3a556ca771de22b42215cab115590cee21580ab20b20cea7b3cc6919c2092469d4f5b8ca62df27a7ca7b0ca6298a79ec6431fa13ce65b3865316a13cce5a683b316a13c3e6798c7b0492352277bc63d0096238e2fb81eb11c619ca775c765173139de1e789f488971a1c225413b8d5e0482044c621094202246be41218ac204ea01cc039024138a62398e28861b1aec18643898b963b4213ec38904f90ef62e683bc89b3027c26c4e1d8216410255bc561156d0b5e27a82d68cc7198c8244ce786e638720d4c76d035130e60168c38938311146734823805e208a09dc765027526ee10489ba82d305a44e0464f862e193a090c5d502412ade3b28ab6967b1d5c73b429d840a0a72503c0a316791d162e78a068e171c2c39a405f871e017a2bdc9a5065e2642270c4e10af51c4e1d683af15c119de389867689c313843a24ee9871a0d646c94ea79d4e0e0672f83809dc7026c60f4edd8e8231c2764c76714011c5e38b8f809d770abc6804eb9846a01aa75bc47501152a8670a866881a3022c068457b8af63f320a2cda119da080c6914079828a01e40b94a9f953e0ecc55044e588b611741e084e49d57125c7b34b4181d62d020c3c18706fe405a754c0ed21a13a9680d84ca9d1f176c5984663a0ea1d9c3ad8b9a8cbb198c32e4abb87662aea57ec5730e122bf439c87370cb23d5c82f4e8d879e11fc79c419b8716066c0c1808b083d066e1c5819b01da14040d54e3d8ea238f43a94e879146196c76f48c7918e06fc45a43e1a04e0f8272fc67d01163a3a72ccea91f7d395e29486f48b2b12942ca4e4d8a8a431271ec7090f0d0236295808d054138761838e568a1f143c48c4e118ede12b219dc5510aa60cea6edc543188b154439b42e186de0b82570c47b0115287e35b8752861b051c18690f0914f15a44534a1d943e287243dc87b15c233bc12c8c4495c3095412b8c7690f7322c68282531b55214669c887b15c221422e0c013003614b429480948b6717042d986689baf3cf45f64dc1986632fc1288cb29b7b307c67b820f1b6135b663e8db704a235326b0c547067d0c6e18d8fc29aa7012c2f990449a8713ac276860a9a031c3c19f4619805e1862056c5430a8e02b2658cd3903c92fee2bb90a688e70eb41d7847301152f963248738948324ac20a4a3f8626402a37cca41147d107e070841e8acb3ac437c453b8a7605640ad8bfa8a772f940af8cb085cb108c2b241a983523b1213ec6c3029e0b9429d827d03552bee00f8af0956726f42478ae894431adc3a6432995e20ca40028fd481af16ac2da80d6943f287c1d98a208107020c0b64a678b2e166c292878093cb0d6c53349af892e159c2cd499b8ac21c043ad82f70d5a1a347998d9c9277266c4d7893b037a06bc559493b933606ec4d744d984ae1362181c93b06062bea418c577106112d625a8f2f1c71050e0a18e86935f266c4f281bf036226ba4f2c9e5036626b2673c5d1006a0eea637c5e704c62cbc2288c6e9953242c3d04c6f84c61e2c6fd8225083930e62e7820f17e13096025820100e1301e2d5907c97b7082456f4b3381420804124823695bf00a47ad4a158a3e0f2a4c7c2bf031525f62f090e092f71784112862c92d315cc22c49678116414c33f495f98222ff41968c028e271c443898e8f01ad25164a28bf692bb092456f49598022025a4abc0f317ed25164a28d24929741c46b049479cb219b24a2c20f198924fe77b814a8d070b1c3968682927b2da45b3875716c9233e3af88ce92770bdc1818a2692731ebc887492f9a861fd2496c4f509ce05ca495c041148524a62e782030c2b17cc30a491d840238da421c3f1108515062a785410321245e02681e689270804016815d2106401a19cc3bb0672124a485c7ab01691eee07b87ba91e717dc68888f191c619d2473c46511c334443f587b9018d237e2488b6a91b32e7c467c75b1739024629580911ce108de31e8d2f1c2208da45fc029020201c23ddc04d013e1eea45dcc7b19e6095c6d943bd87e20ef2349c0390d250b5e28082d691731c54680488f8066375a421c02f1f71148601d8520905b00a471e42ef8ac60bba17fc37905fd01f603e8dda90471744823437d8ab60df23eac2611c391f3631f8e9c8f97018c5ed46d98baa2cca328d0cb0115191e654808a854b15cc15246318a1631ba2c3c4b91d7515962af8f7a8a730d743284437827210da29ac36f043d14c62ba8571079914862ec8fe70385136626c889921b51366019844301ee02da073c4ab218612ba053c1cf0306029c845801d01ce107a242c48113e9029e0e7800f0042029c20f42ef89060bba223c32915e105be295808702dd076622e84af0786117a0d6c0c30f661ea206ec36b01ba41320cdc67d0359022e0ec808b1216210c7d484470116066c67c8843090a259c26c90950d1a22fa26cd0950a221d8c26c895d11c21d0c42c88610a6217d449644d9a1ca2ecc24081b311bd066e0cd8976898f007c4af41d992a6131c242808b088e0764197897a83b31214421808b088e397c38a81d90f9606d419788ce898f111c364848512ae022c41c81b91f75) (ReplayFast.packedGroup 6 0x329c04f822d03ae367c01a85d1122637c405a87ad10262ba455f83bf0372067c7998d9305220e7c29a86cc823711042e68cd4818b307c63e80930b12031408d8db1032a36a4258810b01e2062c6538049051e3d7c6cf428f864a307c1f8828e864b062c65b82bf21350a3e60f8c7d179e2f4467b857b0b4a0914124866d1a9a1afc2bb8fab0aaa39120cacc7d018a046c6d88c1f064a110450881951b3d08e6050809f141e353208dcc1f0052024c2c485db08622cc46a68d2d0142012c08d8da9096212a408580f108c6329c06387b50f562c441228249180e25f467b411b8bb610c46a68c1f0126040408d848b088227bc6cf886b19ee15ec1248ae7051e2c0a08dcc1f0202176c5988d2d009610c46a680a1038e00a405a87ad0f52204c3d1811b1b3e136c0cac1951fc1046e60f83a907de0ee43c483bb00e201bc08d85d50af6330415f8dba818b307c63e80930b1236dc52580f1047236a4254810b08c6062c653842b018a11146cf8139152503166d8809f183e01240148093016a1eb43d488130f461ecc2ee80c51b3e06cc4358dbd105910ae0498c1f1496042c65385890952118c21584450dba367a215c09f183e01240788029016a1ea43d980c6847336dc22182391b620c961f98b6a8473024c49b847d1b6e08e4192824504ae094467b8d4d12fa09ac0558eb2864b110c0498a4b01e200a405e87ad0c96204c4118d9f10d6177c67b8b310ba610ac62e42399b6e110c192823916d60fbc5828d9f04ae21ac67b42399b6e110c0498a4b01e200a41228239017a09743d68cf70c96204c2e98c5d104608046cf8d2d0bbe2cc2525c589096236a4080844313e1287622184411b6e2cac6cf4a1381ea329a4efc443088a36a448bc4071b3d21466dc8b331a5915ee60f8cf71b7a08042ed8b311a5910e6371805c847335346db82450142099411c886b0fea367c3d7844516d908fe13d8ca683bf05740924187859a245a066cd4d04a231f2049c23f0872277c11f837b047e277c7a388510af6118c122819703020c940c3837f1d5203b411e85451cd2329c6a6814d2032028c73187f30fea192c3dc80cd000201240268c1f1a5a087c0498db103be389467b4a11888611045ae4a0f84d6329a4efc9df047e0a1442849df847e21441418cf9127521465e78bd10d7e21424d1c2af03151be665380f518f90b4e1228294847f0b4c0bd8eef047d146e08b8024847f0b4c0bd851b0af637d40458973031606447d588511a7204a401280cf015b08fc056451b85a605ec28d82851f56214228dc51b13f22d840768fb7037629d228dc51b02f63eac14888508a37146c2bdc4ad1b522df44fc8483170d146e0bd8a4e8857080469642f58a8a425a169c2d319f2146c2bd8e5b05a633e428d857b08560bd437c81b113451be650981af0df22d3c4f446f9803e20e44ef42f594223ba42b48ec520ce1664507850517ea367c37c8a1d14960bdc17a8d7a94972b0455d8aca943b2a7c55142f586ae1c1417a83010c6928462b490670b322fd47c0442b85a633e428d857b085628440d882d319f2146c2bd842b14e2299441c8b52942315ec508842a9427292c00f8a52942328444d1c1b5134620e452e49a39346007c4ce4a1194e2292a215ca0f0ad21c2439c8f6d0bc606a4833859910ea2fd43998d9f1b6210ac31a81bb051e26c2507c56920ce16645fa8a0e8af72b3c53a81b116c1146e1698a111cb60b4c508857b19f2146a502c9d719ed27ce1248c7c8df32b0c56683b31579146e7a98fdf0a362a4c6cf88a714260a2c4f986f9035e2814187900d013636c47fc89ee940b3d4c6bd815f050e3b8a37ccf531fbe146c5498d9f114e13bc2768bcf17a21be41b18d93073e35ec1378287205e34b450e82071b6127ce52f81af140a007c4f94a13914e3f7c27784ed1ea62f3c5e88287205e3e5a508ccf90516407a184c36f06120e9a4cdc2731a5915ee26482d399f215ec4cd82d31ee521463368ab11b6d0b4e7a98fdf1cda13b44288b931b6e19b4169891914220a342f38afa942319b4169828d1ef5143e35b8fdd0a1d15ee4cd857b155a32d45674a0f9b3e284450983b3141d32d62ce90671526367c55f8e55196a36da72ac56b1e5616741698db1051218d226ec68d09b92ab6556857b107206c452e8a74955b15ec7c68b608af7266c49d8a650af615ac79591030376285a2bdc1b1036a15ec5da89a294cb24ec8338a651ea62a4c7c04a6594ca29c6833856b1ea62a4c7958d9f003e4402532ca4b035e277a4cdcaad1eea39548338f8d14ca3f7c2928ad715922b4c56a899b142d299641c81b114bb16748338fdf152614946cf8a5d14ca0ecc5384f8d8b3a419c5498b4f1b3e20e42154b5d9b6e136c6cf4b4f8b3a419c7ef8a930a4a367c5a78b5307662d724d5c35713553e062158d9e86ab3e347c0835516d13e5e31a8db09f1b2ad456b8357154d3e061ae8363167d39567ba8aad20ce15ac78e85251f1a3e0455a8ad715aa2b4c5538e5515913e0600f8b65036229e257dcdb1013618d46de8afa9ef743fc6d84f75955a3dec428c59d10a20a44149866d1eea36da7bdcaad172636dc141866c9727419c7a98a931b3e3dec7c68b9307663e045bb4f8d94c62afc0d789f09f03194c5c983b306393dee833828d1ea63dd67368a930c66367c6d88cb521fd)) (q (ReplayFast.packedGroup 6 0x31f4014826b194e03cc04f84368017099c696804b038a016421a85e1044a31f40f28dfb0052010c6cf8cc1075209ac65380f3013e02d43d687911026002c68887fb022208146dd8d65056235ea290c03708e336dc67b838984ae31f201bcdb91b6e016421a80371b620e2443988770fde204c2388521183e14c4696856d1a9a34540508c7c8adb088c606825d0bd617b456c8dbb1b3e081c3fd8d7b05723302298c2671a9a1fc421545219b72016421a838910f21ebc43987e70a421e6c696452180b210d41338d4d18fa028401480ba88e311c46dc451d98fa136e0198e2c88e3016421a838910ee192c67b8e2718f900de6db8db900b210d401b85e1044a31f42388c1f181a35340508d150fea1ebc05d80b9006200d40788cc11b3e0afc438840b0ada3a6404d447198fa36e402c8435005211c411285e10c72099c12e8d2d03ca2b646fd81c50bee010c1028d9f198235ec1d485d105760ab46dd84d99aca12163fd86811f2500de6db8059086a33dc63e8033006e11c66a680a108d702ec0b3c7a90fde3c6a01bccf700b236e46db846b183e31f4019822d086a099c696826b194e027c3dd80bb1b521eb408684110c96026c86d90fb02ce00dc660446b99ee174c63e847108d634b2238c02d00b210d41008cc90fbe1ebc290446b99ee09c4653809f01e6223a21bcd1108d602d2084c04f0211089e20882268133059c04c44318052027c6548fc4881f0ad46b244058e3a08944be897b03ca37ec1f186c90d3e010c6cf8dbb0d263302192c097009e284a168c5d121f90a3e8448070847f1e8c03741df88220a3a0cac2d1018b123c46f4093890a27c202cc23f1b3e01642f28195081e08fc6cf819503ae36c406283e318fa33dc04982491a9a09ac65382670e8a34b2049c23f1b3e06540eb8db1018a101c6d48059125615c402083ab0126173c63e80330472077c3d6864b17e2080c69681cd00a63afa0efc0b3091e02ea0cac23f1b3e06546e2804718fa307c01480590bca098c0f28b27042608840ef4195847e367c02c80c519ee31f460f80290bca0f8c1928195020236a423884050b9e36c2192ccf7049210c46a6419598fa08e467b802901661eb43d487a30fde06546538271184a34b20cac4311a9a33dc63e8fc50fe208041924059847e367c06283e318fa36dc02c840703ae277c6d885cb032a37142f68c0d165e3534122813907fb028431d8cc10cae00c470341959b6236dc6d48c7d19ee0ff4696819508550ff610189290fc2436a0cac2570066172c07b84d9032a080c192c99b1b7101666db80c5047e367c63e83251b8a14742f68047183e00a402c824503ca084c11086a303bf04e40ef8d2d1af60ad466087bd053a359202cc23f1b3e31f406283250bda011c2988dc50396307c1d583e30126162421b8da9080a36c42e583fd194e38746dc89bb1a5a016409c8e0887fb08fc6cf8dc518fa00a41fe8b10886f08fc6cf8c7d018a0c946e28c1f0052040422180bd07fb1eb43e081df897e10dc09c8d7b03be3302192ccf704ae307c01483e3012616241928da9080a36c46de8c390fbe1ebc5888ca71c3a31846dc432599ee095c2e98c1f00522f3c5e881010886065405e8db90f5a192c5f881fd1b7a080477885df110e17e469682d70dc60ff211fc4db064a08fc6db85a58bce103e1318b2e847f136c1928223018a0f8c63e89df047e36a4208840f1b6216941228251165e35342f586a904ce36ec5bd8d2d098a330415c8d7b0dee081c3678aea8b4b270440b88790ba2024c2c485a50712027c6dc8e1d194d08fe11f824504a242146a68db104d6329c08dc09f023508fe4e0881710f217442d28ed10142027c6dc823f1a99136e63e80c5064a136c6db8cf7012616245e78bd104721b3412282491a9a19141358e49194e36c408d8da9021a100430a84ac823703dc08d46cd98fa031419284db1b6e08e467b85d9006a0f8c0498589179e2f442d284411b5204342008411095a36c430a8d4d0d9a36e436e8ca70df224bc3f846dd8dba080c1388d2c8dbb18f467181c28d9b38741398ca71a5a080c88687d90385185612f88410d7e09b46f487c88b4b00d46ff83ba89b733dc01a83e313be270412b8817103221e43d880bd0176028404f8d4d194e136c0818da889b7104413d8db1071236e2192c4db064a136c60f8c7d006a03141f18db70ba211144e08817103221bc3d88521048a09446a682671a5a16946d882090c2916962f0857b844a32c229ac0430315148607f80bc89b7307c63e8035018a0f8c67b85d909b636dc11c85211b5211c41248d4d04d610c41338ca70bb634b40798db11b7a2b7a238c23908e236c461c89390fbd11c611c80930b122f3c5e885db0862353423880b30f5a192c66481fd0402082c6968d7b1c8617fc16b86e3204d11c607880f3095a329c238827110a11486080844119a9136e67b8c1f006a11144e082570a42206410087b11a5a2c44215c271194d04260848096844f17e41138f3a85a30b444f843b98a8638fa1a5c34b0135046e1f6811a832b02f47028ed0818b031463e80930b120a3c6d48937143a065446f8db713e208e4083818b064a00f467b8fe11b3e176466a83ed1b6208b42ed8e93080611e2147c10d096106560628c7d031606546d88bef1b3e04e47c241958126110c46f89f1020e) (ReplayFast.packedGroup 6 0x236660a8bd701ee2f823c6c78d1835233e6d588bf9a8a094463b4899911e365c1f98c12911f0fb41f78c16910f110c43b80f710f3327c1018c8e90ef30f41018c7690d321a43a5487390e633bc5f6821119c121ce439820b041a305a439cd75041e3022434c20704063382431c0f501fe2f823a2c98f0ded0ec61d88da30e8a31e231dc74f015218ea428cd0b1a4e313c4348d208fc334ec6348d7710d235c23efc0f317d91e263c489448f8332846168257191d1ec66748d8f0f5b095c63840d7870e09bc06b81fa8f131e24101820917d91e365fe87f117c11e266778c17040234923adcd9718260824690474b9a4a33141068d1a8c9319243a747458882366237cc2651d711bce6d18ced04ae31d2221cc4f01ee324a1d8c3b1088610fc63944858e9a19dc2f085eb090a1bda371c9f91d92279a36ec32112751b3e2f088868d9b13546e246a99ee237c2351c8130db11a2653e80651405195e4a989890ec225da32ac759037a29ea325c03f211918ee2a281908c2b2b8c577876715e5184e4a989850ece25da2efc6ff121e101620285c98b922e5c3b38b9c85c72dfc5be8763170108fe44082e2817b027c11f40b98172000c05e405781de015c70c45d39406172e500875913f117263b48eea8ae313cc2a6874a8adb279c501875b140114c61bb905482cf2bcc0b38aee8a4300a40384387870e2dba28ec4eb09da182c744451b927a233c46c87651741136e33182f51f7d121615c8f4c88d72fa437f443d97ae30642228c12887313ac23d44379fc63d4c04d442b8d363ac437e84eb0c15103e7158735057e3b4a202d10b16c1015e02b80ee87fb27e44ff875d14050c968488fc915062e8211cca0113f21d8c4ff422789d61bd20eec7ef2009070e0fc851a82cf1d6457a411f8bfe1bcc21c40e78b1e2d8205dc5f10bee349202cc3ad15c100de2fb88f11a5d00b60ae811e8017002c0b3863f005a169413185e7183e19a401b8db100b208244cd40598016059c01682630bce18fc33480371b62169460f8059086a31f411c802904e634b402580bb08a236a408083f3016a10f403840bb80b210d40058167005a098c2d28c1f0bce18fc33480371b6231f411c8d9f1ff2173407f8cd4806f17e4202402d8016059c02c843519ee00b40fe8037183e09cc69682031b623a4c1f1840b1b3e089c01d85d90776353440c87b118fa092426d403799ee08044cd402d99ee059c0058059086a00b460f82271a9a31f4019824909b61eb43258bf10386173c6cf8db1045a102c749402d99ee002c0b38059086a00b401b8d2d009607746d482271a9a31f412484db01761eb46d887a30bb617e445f83e301ce35546bd41dd99ee059c02c843508a2367c63e85d9044e353412484db113233220b3c00b00b210d46db81dd1b62172c63e8167085607f42078c1f04e634b41038d7b064a116c2f68dfb181a0ae412283fd1a990c96005840f183e059c01f842b03fa01646db8c7d086a043413c826d194e353404f82511e361fd43d78dfd017200d448b83248857002c6db81dd1b6231f41398d2d0be609cc6968279194e09b46a6863b04a2387a207c1dd1b6200dc696805918fa00a421a840f194e027c07980b50f5a1e443cd440f84f2002a0eecdb7001601642fc8c7d02ce25f40ee800b04da353412880a100b210d4014846a82cf016463e8db7086a33dc12b82271a9a02840b384da844f09b400541dd983e089c205845a81cf012c0828d0e806f09cc005c059086a36e400580370b4a307c0738db103ba34b41048c7d047200a44218d2f1b3e1f9422887ab1b52040405a423f805203cc21b41dd81ce36c400580370b4a307c1318059086a084c6fd8c7d1b3e3fe411c85cd19aa03cc21540e7801600dc2d28c1f0bce098c6dc8059086a089463e81e51bf608e401480431b3e33041d480e71a9a071c31e81dd1a5a17dc025823f0fca34bc1028d7b05760ab46dd8d650baa121211fc1c7075220443c687fb0222103c6dd41dd806e002c13185e7044a07940218cc1001a169460f8c7d005208e402c843504e2390c5989069194e0c141f1804901ea35ec05a815d047e1eb2073c0370016098c2f3822503ca003c63e85a5183e016421a826b04ce1f543e48ca71a5a15cc3878f0b01ea1cdc31982bb07c635ec1028430806f33dc01b80e7194e09ac4eb40e799ee039c6d881dd1a5a080c6dc8059086a34443f287ab18fa08e40198e4683bb33dc0ee803689b302a480a40e7806e33dc07389d688e3176401d820100960fbc7da8d0c81cf016467b803703ba34b46dc843504d6329c0268c7d047200cc07a80b50f5a1ea43c887b31a22031c0fe90fb0402118c2328c1f1b520434208900d01cd077613389d6819b012407d80c68177016421a8c39019a1f7a01bccf71b72016421a80bb006d03363d7851c8177002c67b8db900b210d41358ca704ce34b40268c7d047200cc05d87ad0f521ecc0668d9f08a236a423280f7018d033632581dc806f31f46a682390c7a382c26d400b9b7201646db8037001603341228db70c7210d42388223210a2cbc1338dfb1b6217242f58d2d1b3e17c41358dbb038a0ea4653804d0a42081c6bd82b9055a13646604521838a17c431c8d0d0c261f94431884d0d121952005c037048a36e46db8521019a307c02c843504ce34b40058db10412))))) (q (q (q (ReplayFast.packedGroup 6 0x15418381070d2219cc3c4430784ea213c37f83b500ca0a54332830708f219242e4878921ba05d223cc3971b150c1e03286610cca196c23e8473060e126423c86758dfe24bc242848d0aee2dcc30e858b8d363e2a073c05504ea039c2c5858d8cc64154202458b876a162c23c40e7850a042c03580e71235162e13a884f0dfe0ed403282950cca162c2c685c98c2619222c6c6c90e3a362c46f8da5127a1d0486e81d70dd62d5465d8eb51b2a369c5af83b30d25162e4f38b610933123c24244798f121d2c209d0dd0315059643c8c9280ab01941da8055175a324c5d58c951946323c478863d03fe080c5f08c97193e11e43198e4b0dfe104c812838702ca0c8a23cc6eb194a175c6168249014200cc81043b58c2a02641f5819995c62bbc3b48af081332b8c577876115e901561da81990f121d2c445810d028a11942c78b8703163bfc23c8055013106661da828500d6066438980650932162c086891b1e1e11942c6458b8d2201942ed82850ce624a433186690b161722339c4690dfe184e375909a8b1b40b45c384690ece2e2a1dac71300ca0a541da85df01ea0c1e18386610dc50ed60328295048a1c4c2ed8307076a100c339858c8807176c20186128ce703dc2218c7b18ae17dc232863d0fe237b433a43b580ca1c4c14a85db0c960c1e37189f911923a1c779419983321e24183810d01ce0512183c5df01ea279a0ccc199060e03d463d430780ca0664078829501e2176c1da8403060e184e0ef8411089a184a183c479060e163607a8c74876b03c43a2858d076a1f7c61e458d92ae313a1dacb61048a17dc1008bfd0f1a18f43fb880d0ce619d439f84631d8e1994256419993ce06646798d4912ba31ea0ccc06513ce0a1424c806b04fe1024183891b20f21a440cc83b48b1716d472c446987d62fa20ccc30716b211a42338198876b342c662895d189d06665b0858b0b1a15e403285db0c1a1c4c326804d0bee233c5d78c3d17da3334014809f0c7a1ac439f838b0ce6066455a887f10fa06cc3d187ab00de02d41da881c8d632d842ed8ec70dfe1bac35887078ae64262358c66b0c8238e20ccc951129e2da4339838711720e2c43f814b167e2ad443286b102821c1c0cc853c919f08045fe895d17ad12662ed84991dfe41fa45dcc95191e0924616488b9a5236b41018cf2860f11945ac416b80a60594183816b1dad1e76006879c8e8b1d1446c487780c6192a431cded1bb9214631c88e28fc3140469847b1820a368a3a2c6cf0df331d40798c9c8d9f040407d8c2c80a3014444546cd8652111a290c04b0a411a2640987fa8c97218c61680f917ad0ca61bb83288c931a440ef874a8c4b313c634820517ad184e23d84ae8bbf21dc627451f8a3e14a43c545a18d6e3efc2c2c2770e9912165c18b510ec22df2207c5471f950dce08687888623348c6b982071b410b8e22f8e10852324e404d428d86e61b0c312406580160a34032821305210196032828b00160a34032831105c6103c21e42e38516177a032c00b051a0c4420782e3087a099c139826f0506019449c806b0c9615c221ec663076309cc137905485c70c44207828d0016177c19282e30aea09cc2c242e38622103c00583250bbe0a34171827304de09c41418a3b07610a4613386f8851b0c44242828d087a0a441498d870316010c15f81e509b7178437b443d851a0c4426d8485062210f41418912887b0a342428311087a168435b818b057e184c1cf862585ea1d32309cff50dee14a42f08aec8b430c4421e826d051a1b3420784850016184c0b3443d890a002c188828d081e1b341418d870b4201ac2e981670c4a02c4867843d189e081c8428c768c4b2e0c5be8759170110f605890cf087a081462746138506361c03588510fc2184c10290850ae32ff460c825117ad0a36242831100160a3414882931b0e37ec2078fd5074e445c192837305c633e40a590cf05da1a22146c4850622002c2b8828d044a0884035840f04721b3c17185751d0208e43248cf90c491b3e0588c7918ee41cc3298b9c8ae3002c188840f090a15c41368fd50d9e184e141806b1b0e37ec4678851040e1f821d8c4ad1bf60ec22b8c485050e1214188800b081e0c942b885750b0b0ddc141874f1bf63e6a2b8c48500160c44207832504723f5417185710b0a002c1bb82830ea201ac6c38dfb09da140405890cf1686313c1038c7689b708941108744890b0c4400585df09b641bc33186130d6e072c13b848489b7002c2ef8311081e136a188c00b0df209b400586f906221ec41349055050641bc33147b180161be4134905500d622ec3d88741173641bc331828b1272291231dc1bd14f90c4600585df062241bc192431180160a0c37c82690c760c423b1c9a10e3706dc50b468994f629d43b18a788c9305540de901e80cb0a1c137871b1272174c03281668c4b29e480f876314f50c465c2864880b3189418885c3075e397c02c461f84f209d482a43118c3e189418882771cb1019603286891d3629d249ed0ed1ae524e618f83a6926f0c4c34848df91be3052497c973129e1d844c34691925e1a4468d492f925e080487a8ce0925f2fb40ff8c08925734a46798201183524a64c189730ece253a48bcfb7071a09fa489cdfb222d21a6189874b8e9621a46ba81ff19dd23c664782011925237e67682011a45) (q (ReplayFast.packedGroup 6 0xa143e6416780ca00e40ef816500b21c24119816708d606645fd874a846718fc13182330b090a067ee8f0482cf0fac0ef405983be05940b384050c3e05940b3840500ca00e402c82890dc61d1411682290dee0a0459c405982ca059c202892903be019401c82890cfa0a0402c84af1672104a0b3c1df0e12059401c80650cfa19e41f5828904f209b413b828102ce1d341d6806b09da13f436186bd053e100c17f891b0e8a110c1148f67072a0b346f08b2885ff022c25684af08a2376420d81d1045224d47b382c912610ac62bb817d0aad05960ef8065007218fc26483770cfa19e41d68287051609e414187cd0cd2059417f8329056208e217fc28b050e0194860888505fe026c3c4899282cb077c2648065050600e459c87cd04f20a2c14383770cfa19e41d684af08260ca40b2823888271adc72b43ad8c7e072c2f38966872f1a6c2b241df807209e41cb81df00720a1c1448281062e104c1d682290c950eb6331806b062e09dc13680650c7e1a8437b88750e620eb422381cb0b4a10ac3a2867b095d111e03286a1062e18fc14f8f67072a394c48d84af0cf624bc215c6630cae162a209c1df050e0a2418b8403845a192a1cbc6ff050e077a183cda1182a0fc46ca42918b3e2bba113cf2f0d0a37520efc03904f20a441458065044e077c14880390c7e0e5c4348307063e14dc4c9430780ca00e411381df052218fc1cb8869060d0eb62948e79075a1bf21dacc4f18ee2f5c4218c72875b1ae433f43978bce098c51f86688523077c113803900ca198c1da829101321e240868145050a163c035826d04ee0a7c1cb8b60870f35141248cee8523026414a831704c605920efc22700ca00e431f85db0bf23a4c13c867f1cf20f5443a866705060a1418b809905221bac32581df1bb611d2148c0650072176c43a828505060c5c131863f04f2192402a84851279089e03280390dfe0a2c2238fb107fa09e4113816582ca03d42ef40a582f639aa02ac3ad075e3ada01cc05500ca00e4322825f014a13245c282430152405442040a58072015413484f880ab0154052828b0cc5015601c806504be191402a80a5064a0a4433442278b4a192a052c03900ca097c23d405580720194135871304be015432281cf052a1bfc3318317014a08841148226814b1a8405242278b821c4c032822f0e8a05c432f8451044e376475886ed1fe6182c1ed84ae86770aec15c90108563221c0a2429186261a82130c5771319029621586f680ab00e4032805504c2176c2bd405589520a2c01c80550952019413587130bb6191412f8669045a073c13480a50b82171c30e8290814b00e4032825f00aa08b4134826b0c8a39242018df30952176c3348633088e0ff4205838712d210b419d82b10b1a24f420980a50e822e6a254c0650952097c01c4485890a198c24786748953019401c866308f71914234cfab216a225a02ac05500ca176c01c8645039e097c1358e490cd21c4c2e085c70e5218742fe84690952113423d828b095d12a601c828b04d624dc3a289bc88d300e40e780650c8a015412f85db0cd2170413587130e520264309869080ab1bfc03280390c8a097c1358e49050e015431984a30a6101563a2810f07f900e601c828709e500e6032805508d2179c01c86631f7e155435b9015123111a684e8038876b098c2f381e50d3e010c80843878ae631144b443118a2a254a01cc51d0516147401c810b08e6019402a85e703961bfc13a90628073015428e828b0e2601942d282630bce072c37f8405070e22e438e88a3051213b427e82330d7a07946fd83b508d2196421780110086106c3ad82ab09520c4415d832302aa3d0432a8da7197600e46af43118c4a0c4432ac88f08822daa28ec4f300aa0a1c03285a504c6179c0e586ff080a213c45182750d7a1b043898dd90a3a1d140b345318c960ff2279c06500aa098c04ec5e71961015602a828900aa0a1c04e827509e613e682a884f080913ce04e827500aa0a04035828706433c3c700829e844f196432f8dd91d62089c30543179de627e20b8ce110a3a150c190409d82e209fc3898055050e019418b83eb071624a402c86dd01390c862a88e1a862f01541408171050e198c18b893b0a620c847908cdd122e13cc27c86b50d7d14c61168fd6862f01540b882870cc60c5c29845c18d2a1c2a298cdf10d3e3c220b8c27f00aa0a1c37f838b080a228c276850102e1147633586431c2105c60b8893a82cf279c4ff876913f1027635b822f0d421bf42e0851c80ab01541458055013a1b3429881670caa0c7c77289928cab015404e86cd0a620c1e18381668b9333bc63b82491a890a7e14f8ce8860f0e9c1ba8fb31325027602a828b00aa0274434809d00aa0c4c18344998ba6195431d43078d22015403283a709320c1c49e449984ea100a209cd2919e607fc6bc43078b1e27e407e8498813b015404e87890e960e7c209827e813b01540328e4b0b6a02741418e9c813b019402a8be9013a2be4319828300d643cc787891b092a0ff40528b8708ca12641cf83068b1b35bc68f81ff19d112661d38275020630b2052c4891e322e3204ec92b0d220e7c1838ba31c9617ec319828304fe01ac8798495123640347d5854f013a029223cca790eba29f2183c58f07fa2e6c0818edc81cf1984743405580aa09d42c680e7076a) (ReplayFast.packedGroup 6 0x184418e43b1976a2c3a1b9c22705ce2c82113c2e716022c3c1b98cf90ad60304795822686e733e42b580c104f642ec5148a2720ce3cac5868a35060604ea173cb0f018217f43818f87161a15843ba8ef9063a40e47368cf900d60a341b98a0905ce28d4513857f003e05e41af86af145a40cc24b8995076228ba1b9cb0f0eea0a3481c8e6d06e6182417882f915122b6414989248c1338845474373961e1dd47a98f87161a0c7481c8e6d00d618245478613160e2a4c1d98d81061e0dca309d0331c1918265878775051a40e403586091512007c57b90331249182658780c11f0e2c343ba8fdf09da15ac03590010232063c2aa8ff68bfb2c3c2b5879915fd045e69c8df5029e045c7a445df8d1a403a297c52f1601174e76a8b188b8f157455445c19bea3c0a2d0c83f1619167e2b58a0c8497092c2cf8d07049e33622cfc24704aa356a2cccc97193e1b44652458d890e2d322c5c209186916162c28c2904b232422c2c25504a630c229dc53b0f8e093c4e5457b9b9a09646d4446b84da09ac38940df88d629e2056c0ad155d034606f80d08acb1bbc36544f395a613cc5cb419587563a7c04540c5818a06544fc455b8eaa241425a44e58ad2229c2cc84aa886313941fe81af08622b3a29fcee5136114de7968faa818b031429b453d835e0872298d1150a6114e60c0833c8a6f2dcc2468b7c8a63070c684452f8ee60e9a28eca7d106e29ba286d01f0ec606cc286450b8a16274a28accf914e9143e67c89a0810302044034493a06e27fa237c55b0ab22dea1d8c3b108dd12160d78aa688ff11fc242849288ff269423f8a768a1b06f44d8450b835e2a62284cad313fe13e60d78a7889e706cc53c44e588f229d226ec6ad0eae404a254c50d0995124e6f58ad0890b06cc814447f836e286223dc9a31b7d11ae0048a6285c31ab438087570d1a29246ce4147828e0b82218c43115ad006600c895888631d7456943bd88622b52098c131089205b2075c0eb0779112601f803d058d10c63ac8ad687bb128c31943bd87ba01f20e8c1d11e250a061ba828086530ef4531427b870608ce477827b222108761948a7881af08cc06b414981e610c208fc21d023d015602a814880b31d5c02c409d8eae0272158c4bd0561111e0148b1088871de451f42d789f60b5a21ed0bd09c910ae1048d52883f31bc6e244138096124a070c0ed01160382201cb4b0eba2d1a1dec48114d50a8e189832480731d5401c41418a12050435984b30afa0a8c1d8c141096605e428483cf108a14f43e984671f8d0eb61d681bf07610eb61d68a5487031adc1c086971d4d0ec60de89ea875b07044d2439794ee06ec4fe42ef904e0bba1b9c63300d60c744a08f1686b30e2c33e80ed147500b63298448805700ac016430b884611fc185433b95a62b543ab8ad685bf1a342b08d9d05be415a11cc35904710ca653d875714f9077e0ef8a7a8333066453c43218ca62afa184c4a508b5026626e8098860f3dc462042ff8b5a416a176ca8115ca2b7216ac2d517b203d45f142d581fe03e4617423984723464596429593da035e06b89ac847314e411c427b84f64132140c183083d08e669f8a9484670d744d54227946a0cbc504417182e229e210fc1b115ad077e50b832f14f105d60ef8175142d077e0d881b5134106660d88ad282eb06c40dd89b082e314bc50b416b95aa007c5c04165929a227206bc36313a90276285868d0ac23a9204cc5611eb101662b0868d0a162282005c00b007300e4138805880cb22641834059807209cc0e6816504321c4c02980d7013a198c01c8273039a059410c871300a6035c04e86ff0072059410c809d04e61c4c02c8099039a019414a86650cc2196c758816b02e214a479486f50c121a745204171807202640b2821900a63a2c0ba416b839a09cc3898eb10501059604e803904e609bc04c84f90c960c5a04ec03904e607341438713013a014c06b80650b4a0a0c035826704de026414f8f0f0e82280c5cd83a70a82059c0b5863a813b027404c81650c9608e20b2c09d043e00e204ec4c9050601ac143803904e6099c137809900ca0274875829f1e1e1d0443b8a0280b3077c03285db007217fc04c81cd0c5e392c29482730e2605c414a843d0cb601646ea8eb1044e162c25d82d502c905c603281df007217fc725819900ca05c40ef80390bfe392c10fc3b10132192c2e94171807201940ef85ff1c9605c40ccc309043d05c601c82730bfe077c03285db0c5e0a0c04c81cd0e26392c2e08dd902e237940cc806b04ce1d1448d821b812627e20efc21b0071059629f805c8133059401c8099051609bc27c40998516198c04c8165007209bc133828500d60cec190409982ca0a2401c806505161bfc33181df0131089e0e685ff0c5e14a41cb41dfa0160a14035826704de1a842ff862f0a5206647b38f0f053e0e543a08f25165a41a4176807f14ad066629485a503ca37ec792879c82cf2ec45d38bb682cb09cc01c4145805e0ef202cceb10d36089a01cc1df007201940b2805902ce24a4202861503321b8c119829504c619f433c85a104f2221c0458711028a1974287423382ca059c49481df00ca00e431f85db0bf219f413b89668333066402c816502ce185420281df0072019431f867d0cf2168413b82850a8a15441d68373128d06660b380650072))) (q (q (ReplayFast.packedGroup 6 0x199c14187751b8e37420c2c1170eaa258411380c0822f10d42d8808d002a16fc33389530506045a099c0c101160ebc24d8de304f211ca060c13312a6038c0ca8977030a04ec04681332046170c2d886ab01160eac2df86670f0e26044b6813712c214441978dc91ba210fc2c8890510b20d64060886113122cf44764195827600541d78575033a2c8c23e8137130204ec0468133204625dc0c285110b22215c30d8e6f12a626144b6895b156e27146118942830b02342ac855d12dd04ce14185bf0b6202343348132826f023409d83711301038e046898481c302c426b408d81c603842c48137011a061409d808b032a2554460801f035e252446d84972159065607180e1011a06140da85890276022c466801f118a125c0d890ad1169038e772890481c304dc0468ee501c604dc0468433011a3b940704137811a3b940ca80e919f204da0cac2830b7e16c43358133850600542d88117822e0a1c0f2408d8b4e06543b585771dca09940c2808b002a0c3c04683111e1a0b9c099846f1dca09940c2813b120e23e447a890d11fa23ec404870506ae109a188c13b0ca21e12187c1951dca061432888ed05ce04cc38f430383762372132c26509920614045801510b60c0c0ca82e7026623e447f88fd037e23440468aab11f504ce09d883902650c0e384808b0b0612e41d785770aae216c13284c9002a0074070843311ed0b9e09d8979098e2402132c08b0cfa06a20c2c7550276022c1d585bf0b8a16e42d881851302258474f88cb044e25dc3ae898910b606dc2ad4227935e022a0c2c435030a1d54045897712da15a426f895b076616c42dc813b0c5626043aa808b0756005400e8ff11fc6232c04a88ed00ce3084369845718160c3c0dd8952830b1d5409d85bf0b621624188898105061d74335890f131104ee67c813b030a254c2368976827704ec0ca85bf0b620a0c33580150526079408b41858ca204ee113818519f204ec46d88b51db607044724227830a33e409d8f5111b506160c2856b1e5606142b5808b0b06089c0bd8e5b1d7a161a113c13b149a06ec0d888b6833b022c1d583af0aea2a920c2c13b19f2061446388c0830b04ec0dd8f06827739b467c88ed12ee06f44654137a16222dc19388d081c722dc07188f8822f11ac03540e981160eac1d789d081c3038445b80e383822402070cf351e2103761ce80388183005401185c501c23eda04cc19f140d020e2a9854709421162035c265046a002604c800901ba33e4519400980d633e404c800905162c040df81b911ae235451a8a0904f63d147b190d314520c0c5138b0d02762c62004ccf90012026451b81bf05162c02035ccf900122c6c04c899f06260e3c1bb852e80ab05ec527808b026d00262d0818b026a0304041837b19f206040048b010132141c03581bf0382235c46a8a27132a0d6c3598df51e963c0480a85c7030a033c516847d09020154517408399f2020c0048b01210e0262060c08300122c0404c81bf038203045458a2915b6270a060c70519f202640048b01038206fc04185070ab2235c46a8a09132a05ec69c8117202a289c6e18a2d13ca13fc7b8848108fa034c517408380120ec45804079889208ba004c009018201e404c81b3010501e6071897500f1038e0608a310131030603c8e85151901e6035814b0182215473f80e300f23bb48668a8c80f301e485a8b1881c7030442a8e7f029601e40c0809900d6038c0d981b71dda174c4ca40e3951a01e486b8a33013203760de89c8818301e44368099018206f44e48099018206cc03c8507013201ac5468b0501ba03a2060c0790012030451980990a0e12fc0358b03139221b40718b0501d31d0c58440e39f2a0232060c099036e2a3486b8a3280f30a2c57f814b0d660264283855900d60d8482780790912272203cc9c9013206f403c8cf9145d01e604c85590a0e1acc0358361209e123c0de81b7001201e42ba80831bce247c4908a8d146603a407189a8810733e4515407999f228b2004c009023201e4546806b01323ddc85f8b0480f30264060800980122c5c04c85070ab201ac03c8b0509160ecc1be85910d0e216440f8083151a0674519852d063e3cfa0cec1b30131020e04c855900d6141c0048b1700f22c14245859110aa12cc0bd80d51cc21acc519813f1dc2293c584407980f23ef454640799242247c04c81b3036e28cc4e4852d063e020c03c8f7c8013062c04c8009151a03060968a3080133d2c364873f0132162438e877f01822a340048119106e13741a883e4801302642c4838f00d600247de8b0481831a3404c8589071e01ac0048b050aea1b241f18507018204648158aff036606dc36a8a3313920c6c4a040c18d1a1ab42838559096615e478f88370c622ecc0ce83e9106902660358b0f01820b9c580831d044e168434685610316046404c86ad0c6218441438ad8844f062c58782e7160239b4113812d1469089e58782e7160239b41138a8f035e17f458782e7163a2c022fecb0f0b3e2722173c2e7076333e470143738cf63aaa173cb13161d089e76d8b0e8307060c070860681332c6c58782e7160202643b88edb220a030204ccb0f0ad63a0411382e716022c3c060806b06e60ec454785a105ee026454486af2002048408c8a3d1515026606085a100d6393c54583430e0602646bd830115b2) (ReplayFast.packedGroup 6 0x2a9c44f872480b31ab42b58283001220fc564901300b204641a2902b154d04fe73680e0811f39b404780e19db62b4a047c56b0b2e13bc070866f050600240478ad7159204fc0a58e7d154e0d14188413f85e2177c241900081c3023c56a402d835e005401690ad00d239b453c8a7d01c229ea016c069035e189c00a8069005a06bc0708cf914f903860c58119107e04b428e836506c6052c2fa8a46805b39b45ce8b9f005a2d1c52c84f8805b1c04736847d050600240bc81af14f220145c884b30ac203845ba84a109362dfc5c480b100590386736880517220a0c004893f0ac2149c1b187011cea05044568b891cde22742898b7e80d30054736828b21aa3b942848015051642d477290d500d227642428a4680d30054736877b2192229c76580691dca11f428290d5034204fc070817114fa29bc50b84970e4629ac45688b1079e186c4178ecd0a660a5a09fc01500d2068414590c9114e3b2c772850521aa280c4d089f7136212cc09ec6ad0afa005400f813d0e4627c445784971cee2112070c01500d206840d7877b1ea643242b58283001204fc7408a93157e038456441a18ef63d4c86a856b051627bc52d81af1d022ae2034c0150ef63d4c86a832f034201a40d78a5a80d300540d0832f219243541a4801503420cbc86a8e6d09f2068419781af065e06841f383f51d9614143bd8297107637e403488a708fa1dec141837f00110fd641588a708fa4354299855f035e298c24b8f7914d50f9e0d0832f10360f9c2af81af00d3068445390d514c6125c5358069050e28921f3c8351d9614143bd8297852e1a1c84d4297a1ca132a0d0c32f114e3b2c28284e70ef63d4c86490d51cda0a2c1418581140626844ff89f713de1ab409e84b307ce1afc4f889d90abe1c140bc8363034220d414b8a9a834315fc3bd87d11cfe21240d08747084202fc33880e287cf12cc09e86ad0afe11f424b90b513ea27641e78ee10e0a05e41b188450f1e223440d87d3115e06843a38467108e0fd41fc86d307ce056426183f687f33c5436d43f589820fd2197c28b0a7e229c23e877b1ea643242b5828300120cbc7408abf15922ae41bfc0b11f5638ac22590a4865f3b2c27790d5027e023c50b413f9d9613bc736813f011e2b4a09fcee51d961dec453849708fa14147a990c91cda2b5c5648ab9158e1ab425980671906052c09f83f9050e18d206ec2830742431c2218313065e301c54840cf850e109a056c0391a99017e350869f06ae38e200accf9031604d400a897305160a0480f401599f229d400a800916c225cc0d881bb159e27e40c58df507ca033c056401596c203745b0837f159e005402f8b96802b00542478d7f14e9123e5b08f6906ff0e1400acb61096a2b3c00a837f1689005625a8acf02f6052c1228b6112e60d0401c848f138e2e6c80a80151e462df45c788ad1f56157c7378b9915621c9a247cb6119f2123a1bfc37f1eaa40f4247c48f14e912d65b081b10a29017e0da805f13f1123e0dd89f889131a64004448398462a9a240c3af0df511ce0d88ab888df347c6088d891b1a2cd46c7446d81520642235c77920d9115e3e48be4889318cc6ef90f2887335dc3688daa88670afc2f58f9102d9109e141818b026a0afc0f285e70a6d07763f381dc883708146974417807236da00ac0150b81100e00a853081cb00540724281802a0a021f4c01513b9070e00a81c287cb0054780423f802a08fa1e8c0150d510ef600a87168113005404443b3802a2bf2073c01501cd0ec600a84b4875f005475843ab802a19da1d0c0150c9d0e7600a90d2854b00541524389802a3d5a1bec01507a10dc600a8d6a86c30054440435b802a226a089c01502250d6600a862086af0054797432f802a188a093c015024d0c9e00a8ede864300546f74025802a009218fcbcd07422ee218ec28300120e9418dc1851a9a31941298cd886230164187c15b01390c1e7918e650a250c0e12c8ce5198e08145f942e784aa0b9c60781ff17f10b9e10582011a390996132825517be082c636426597a630d41028c3a8497100c5a24137826e1bca113cdcb1a66081c6c14137826e095412c8c428437339c3bf408b8506022c00441f5802a0c1a0cecc4d04a6330a099c28304d204ca0caccd704a6318a0c2c185048e27ca0c2ccf7049a312a09dc13b19ee312c12c8d06827704ec1c48db6827709541298c8c826f340c1298c86826719b4035412b86422b5208bc3f117b502662f9809881d30ef40d98ea08127024c10d848309122df2049cb870126123c5bc40e39fbe10e427240c189da13f420d84510839023638a8a3881170e8c125402384a6334a010c0151dde062c0958dee803b0b740a54015907e04ec08b801501c61d944c04015826e022c06080211fe23f8c00a801d0ad6137c04a85b10b7204ec31581170b86023435583ab1b9e309c6e483f10606230a010c021018216c404685bf01d2199a010c13b004204cc71d40218182191c2d8808b03ea256c0608647022e0e3c046813b0f0225843aa8ead0042045c4a183430b8604ec2d8808d0d560eac4b68137082d00860608589011a04ec00a8023004200744c58963003e3b6c484411781c604dc08b818512c20304046808b0b7e16c42b38647092e19a41418a66830b03040748185022e03042e1813b0b62023435585bf1292)) (q (ReplayFast.packedGroup 6 0xfc42154055813a002452880db0ad6005406a805514fa034c4e38a1681b7034c7408a16813b034c50b8edb01a6285c04e88e9073a015453e80d3142e027439e80db14a1027602a8a7d01a6285c1c580df14a202740698a1700aa29f47a28233217e052c52381411e9e0d4c6c740df813a034c50b805514fa0e3c81c8039217e037a04ec0d3142e015453e809d029e29ec1a28347148e29441b58232829f02740698a1700aa29f439e8a51068209ec52340db9342070400a409d81a6285c04e8ee514f502760048a5101a6285c02a8a7d11d20d0c52391110706027469c81f481a7036c5288a9d01b62944069819700aa29f42b58f2b03bd037e0a08f4f01be1dcc20b40db86e206dc00a814f01b6052c02a8a7d0eea0a3206dc0db14f2015453e81b7002a053c3ba800901a629ec2b58f871fbe29bc3cc84ed0d1a291c1a2835f06ee3c9c3a689231b21036e0a781b71cda0052069c05514fa034c1f58a7914a2036c33881a5134206d488d8014836b015453e83eb14f215dc3b68f6d1f5e400c7f890330d0e29bc52d8a6b0c1e298a0d2c0d3029f06d452840db80aa29f40698a51037206a400a40d380aa132453e405580aa29440698a170e7e036c2c4837e81b7015452880d3153a285a069c0dd01a6291c7a3805501aa2942069cd3900aa294406e8761217e05ec47480db034a0f4427f814f02963c8c459885d1e8629bc0e08fa5134211f4069832881b7037402a8a5101b6035206ecedb002903560e089a080ab1cfc02a8a7b01aa23a4150877901b90a8600f8589071e11e406f405580aa035639f801f217e0df450b405585161cfc00f805501aa1d8a02aca630e7e007c3ac8009054201541838a4685431cfc00f87590b120e3c06f871d00123d3c531855d0e0223a417783290916296c294849d219a285c77688ad1cde13541898d390a261c841508a470d0e01ec1f28025054e0b12177c73f003e1d642c4838f01be0bbc8668a1685df1acc3ac855d0e020d94454850709aa29ba02ac73f003e268438d873f003e419453189a10eb2060400488e900aa293c5378a6b05de3e921bfc1b500ed0df60db8371851626821b1c28b10710d76076809282b709fc16f815a848b091422b4349848a1122197c24508650c7e1228e22850709142d940098506002218cc2451c5d0c461228468861f091474b42f9848a2ac2172c2451541039e073800885c3091460342df848a391214bc2451d390a161228946814f09140534263848a1f220f8c24503e1097e1228e4884bb091443a4243848a2c52120c2451f0508f61228800843f09144b5421d848a43ca0f2c3710011068612290848333091483c4179848a422a0bbc245161505c61228dfa81570914055416b84c600220b0c25d0011056e12f800882af09140f24141848a19b209fc24504850386122866881b308f4004409d8482002203bc01f002a00b403b87551ce63b6c5698ab50ebe2b5a03bc75500ee2da47f181b114f901de03b89e70ada1d7c72d89fe80ef1d54739859f1efe419c7f8851b0ad61d542cd847d1dde062c71581190c9a01dc3af8b7f16ea2e441728b8880ef2d445a68b5905ca2d6a016c01f002a00b4292809d19f215ac2cf8f7f1cb63d9424f807716d22d445a68b6716b23b6c2b187011dde3af40c5817706aa046406c8835153613545ad4077813a396c0708a7d14f601dc1ae8e5b14f6167c53185630e0214947b2849f14d615ac7778ebd02ee291c06c889f0a2604f6142800881c3038476d821e81c3027472d81b100ee3b6c56a40778afa14947b2849f1cb6167c2b587011db63bbc75e8ac7157e05dc553842306860a1403b40d99cfe138203bc563001219b486f80771786212a04ec9e7011f33e476d8174805b007c00a802d011e33e44f389a1036205844d8408f805a005400f85691bee167c0478b65173e2dd45bf857d013a2b4c77790b5031605dc5a381190e0a06c453c90ad100a127c5c88b890966157c18c409d92fe0e72047cee51072023c7d78ac8811f167c55f85691bee2ae4481837d07720364563818b0512046431a8e8c805b007c00a8781005a28045ce90331db605aa016c781005a027404788391db62b5a04ecb6519f23b6c0cc408f813a20e4047409d8d5a16748198839013a3b6c55c8ab5157e0bdc475409da0ce3b6c564402d8f02279c50189ff19f21ab44d082f713fe440c8338a9713c627da00fc015051639b4034802d1406124c2878a01002a39b44ff856b003e19bc2cb89f700b21ab43468701050600247c7814b1cfa27641a2830f05bd007e00a8a01003e3cdc4f78e6d13fe1ab42b582830012125c4fa83cf1db626c404e80e113b20604815811909c627dc143901305f226f2070c519068a0d8c5de813c813b1464141800906de0da40a589d91df60bc41a2831e803f005473689ff13e2007c02ccedb136100b603480151cda00b43aa8fe3043a3b6c0d7833a805b01a400a802d00b2023e67c8edb142d016673680e105060164336856b00123b6c56a812b15ae2afc380808f1d7a2a9c1a28e6702b604e47b08ac8811f158c170897080b339b479b805916ea2ae45bb80d5152e0bc408c9001107e2dc202cc56b050600240478497027e3b6c56a8ad7158e1ab402c883f159212cc2b0868d028202741a28ebd154d050628b8283001204640ab902b1dc2) (ReplayFast.packedGroup 6 0x267421f8424826706e467c83851321045639f8115062e162439f8076822b04541898127022a04cc213805f218d04ce08a81270eaa1a7c0e883a0824f045473685ca822b1cfc1fe858900ed01a62f0824280bf017c2c484c900d1017e264805e81c7049c126837080bf017c34f8cf90e5a001432c800905160c4400285751d02002421880ac80ff0a046678253048d017e002803d0e0d001600480050c8a0c440a0403b9e9a15dc77381930a9e0b7a002c03d0012062c00282bf21360502002c3b9031600f40048141043e3eac0be90a50bc60974002828b09ca038c09a80e4800b00240a0803d1f5642942f1818b1dca0b8410f824b015a001467c82930076008c119805f0c5900ee00a82910b1e246c08682bd03f50016004803d015a05047d590a5031605fc772821f002a163c48d84b1095a0f54002850d02d201fa002c009028200f47d590a50bc609740ca800504960ee4056818b099e0adc49a88150c6e00542c7891b1c2209c40ce85f709621c74170838f082200ec1298beb022a0e9c1158232822b00240a08fab02fe087c002818b073e0dc403f815f00a900ee0e48c3718b62f541d4803b0bb208040ed87d90fba1f9c2d4880b03da0a641a64005800a00f400481850772062c145837706ea0da41b78277026609d411e811501c624d4125832b034d001601e8009030a062c1d3906105020a2c0a08ee5000a0abc49a832d034e16240344281853e0934123427d84fa09241268cae84fb32cc1298cac848f0a7c62c8247187d06567878195049a09f2056c1850672336412980ac84fb091c624424b807a002a119c6eb1c95069e1258fb3034d089e01e83a68437008c43981fb83f60834123837083f707ec126812704222f4a0fdc37104222faa0fccba908fd03f607e810306bd049e1a08c6880ff01fc093414d99fa31fc1298d8e828f35dc1288c68818b15dc0c590a91509014623e80931bca031201ec14d074600f4028828b0c0e42fc1ae4051829a014202bcab30029014667c828b0a1900f61458cf9007a1dec772850c807b014400482870542015c67c803d05160e940a090bf0aea053423f899306ce1d2a02bc051050e00242ed8057010f14d40ab405783f201440a38287010e33e401e828b07460e9400490611236103420881fb0ef23b947d58e4b1f6208742a7854b02fe17ec13f849500ad07ee0a090bf132611fc0d383450d2107e60288009030719141888296828f0a1c00486331d221de418c408780121dec3be83191c95014667c803d074a021c0fc814700120a1c29a81570bc2089c2d785ad0b56072c1d1818319be0a2c0c582b30a1a0b743ba877d0ad6164c77786c71d7a153c0bf8321027e014402e81fb049a0e0c68982071a7906966bb82071a4d021e0048287028e021c143842705160e940048f4f0436072c0048281034a010c01f853a8437053428641fb868e31b20fcc14705160a1c0fc814d0396264c29a828083f343dc1438009074a0bbc09682c4828f0534035826b05160e8c67c8146833713d427884bd0465014e27584ef00c100f6133803d00d6066c3eb8009050e066c1d282ef0262055c2d58427029a00f4133828b00a5066e0a6827c828f181c286405380a63dbc2958a610566051a0a6c58906c9021e0b8911680bb36ac60c82111aed014e3c9803f00d500f60e6805d00a60024043803d0281051e0a3821a807b062c01e9014810f017402981cd03163eac01ec03d0641017613883a300ba17fc303808680bb0e8c1438271029a066c0e680871c861bbc370818b202a153c2a5817f00ba07e41f24087810e09c43258267050e0a2c1d183a5001207ec150c37d031507ee14f8873134e067c45d419b810e09c43258267050e0a2c1d183a5001205041708779084e1cb4235814d053e21cc4d38af1033e16620b9c72b05c9021e143828b010e0cd4884818a810f07ec306819b050e0e94004852b010e374c493817308a20b82043c19b010e0e9403f81cd00120e740a0872f05410e762ba82a083f7066c0e68287074a00240fd852b00fe0e74721846b0bfe41a40a081731d0610442058f89024d0e761d28267050e002401181710b4a249a0fdc26700123a3c0fd833486fb179c0218156866b066c1d28ec283f716940114173925a05cc5368b1f09f601720cdc19b06fa09f20a6c335035605340fd4367868a3af40d3427d8516143413883a30c0d066e133828705160e8c1d280090eea001418c8367039a066c13e8fe886cf11fc1b38ba887070e0c62f82591ab10e0e127824d19150dfe3a88e4d0e9d0df62c4801e8047172487c802286e3332c62a82531a750dae2f1825c86cb1dd400f40a981523bba1afcc2b1852091c616434797be0814628434198aa091c61d4339830a3192197c3191eb90c0e72d86330ad20c0a194c645062109961328690860737dc2918ecb05a5008e0118c5e85cf16143e0426584ca0b9c18140eb81d6049a183c1d109010276017809c85df0aec19742a186420642146c3210aad022629180888487074412141c3839a070a13dc5451ac108d60e785b50b7a191421e423380c200920fac45d015608d20efcde5003238a205bc103016d06de1f680350b9a110419c41b581a600520d9c4531121069613582690c0d053e00a80df8366015206dc70f0a7103562f380e081a706fc02a409d8b9a)))) (q (q (q (ReplayFast.packedGroup 6 0x600c804f183200fc0108c790006368c000800702c2088c6a38a7303ba1ea405c90ad086a015a027c04f1a4e00640b0805d1a8d013e138802198f2000c6d18001003219c40038ca1013e119407b811b1a4e008460c80490596026a010c1cb007e08540ef40038032001c010816100063064018c223036e0b4a001c0190042099c0e58063000600f429a84171fbe13ac277826b00c20c847774003803200841338d2700960584000800705a608841128d771b56057c1358269083632846c787eb01f202643d2800300d900866a38021183200c40278021183218f4003807505a631e401480a11c1602ca03ac0010032001c01e8427082e36dc0938169137d01760008237014231e2027c019004230640008221044a084c6bb80bb1a4e057c02581eb0fd61e94018805500da01d4097802f07c61e2c6cc403181fe31e2010c019044631e400381b705a600fc00081cb178a2f1c0c582bf1b6a00c46508109009e29cc86e81130a561044200802102c610e47d58503082e3e7c5784031814200643f880f50fea1ebc04b40018032001c0fe8031194201740db82d318f2058404f8d470fe21fd43d780011b4603d404bc0b3017200d421a8c531b3100063f887f50f5e027c23280f701660004165405d8032017404b809b82c2351a04bc0190062328402e8c19057a31e202ec1fd1b0e021c2f0805c806300640188c1904e20dda018c27118f2006404d81fd000e06dc16981611a8e02846d1803f009e025c68a87f50f5e00c40d28dab0816366401a8441016d00c686e8cbf0062040c059409b98f207f400c8007036e0b4c0b08d47014209c400c81fd000e06dc16981611a8e013c01f8097080e36642088dab07c6069468a82bb21ba1fcc6da86a3197d00660ce8018806f34bc3f587a50c7a012c039806d090e00da00fc58902d2007a019c465019900666508cf118f201ac083801918320124079809f04d2099c6c781a11a4d0066019806b19e2001c208822d04ce026c00c8af903da06dc69381550d92066402685f701b209a41868d8f0556358c16781ef0fd2200c1018d7703fe0bf2101c22d000e0d2a019c06b19e236ac101806b04ce00ca0dbc007007a10dc20b403399e236ac2e78c7900660dd2083c1cf194231e404f8671000e368c07b8465020e30641258dab036e366402082291aee08341bd8d270432077e0ef89b884530104003822903be27d2125c1071832328463c8da301ee1194019809f04ce349c026837b03fe031c6bb87b50f56092c6cc84410169092e205887105020d72083cca11b4631e407b809f1b46041c1008316820f32841bd8316800f001c1258c18813301240cf8b3b0f35001e0868da3000e02640358107194231e404f80f106fe349c1bd826d1b650dfe04c826700d5001e0038dab013201ac678820384060c5e1338d2683af0fbc2208c471f89001e63c809919e200cc03581071942027c078826d04d236cc6c7824b183204346d1819f08ca001c3da87ab016a10d422081d68497041c650809900d6099c693804d04d2363c1368db319e231e404f80f1034308041258d2e823701344704099813230648728cbf0086046c0838ca101e204f41448157057e0ae40b885e11b6a10e46cc86191b55026608d8107194231e404f80f1021a368c18b8d2706f636cc1368d47027a09dc0d08d8f013236aa1bdc04d11cd0c5e0868da3044631e40838ca101e2099c1bf82731a8e36ac6d9831708ca05c40db8d98823704f41bd8c19021a368c0fe8c79020e32840d081711b56046c6cc437b86f636ac0fe837e86ef349c102837686ff1784043813c86f7018c3068d8700b90dde6c38d7686eb38dc693437182be4224036436f87c60a3a0ebc1d71b310dae0df836799f201521b2ccf9029d041e1358c79020e3064078806b027a0a2413881711a4e366408b82dd1b550d7e4358dc505de12da1aec883082d0d3681985691d2a0dac0e0434783622b1a1a2c2d303e20c0434184611e390a7627b82b10d1d00ae14e87bd00550d0e0ab82b909b50d061cf82c286730eb41cb8b62849f093c6ad825918c9093e126824f19190cd63e78a42862f218c3f840cb81961012177c4ed1fa5038632280e083db16bc2db862e8197198c3aa82f5144103260f689e6800f032400380ca85bb178404342c58dde140a160cdc51e6e1e2a028c47d08b6014215ed06b088d0a7e2a185751c210a6611482d2852b2a1c53f41698eea05a2148c22b05a50636190818c85031bc4414425384da287c3c3414f80aa00540a781bf1569092e3f587b91a6d091e5da807680ff01fc14f42339a9e2ffc1f88d5083f704b416041ed8b1a2d620edc63f064d07260728ea3004907063b68e3081af035c4db829483732f7c12a8bd2822b07040df8114834f083c1018bf8833b09ac035414d829a067412c8255187d06763d68ce881c7038c7b341939bae083c1018bf6830b331c682820917e5051e0c2814704a2096469d414798aa093c0a341859a7a31b41268d7682d332ac6c3816919560e7c1bf826d00d505a600285671e3a13b41bb874d0aaa3bba099c1b100a904560dc8cf9132205ec2ae8701022a0d0c80a899906f63ea44cb89f70a0e41944f24115837233e44c8817b202a33e409989971cf622cc42e8115037226440bd8f4313ee3e942838701115a39bc72e861b0aba) (ReplayFast.packedGroup 6 0x1411c40b7800a02da052c00501490586002835482a3001479c4149800a38f209dc00520ed04d600282d2826700144f4412f800a2732093c00513d5048600289e6823700145ac4113800a2d5a084c0050f0d041e0028b66820b00145404103800a286a07ec0050f0503ee002878481ef001455a40ef800a0c8a074c00516c903660028b5a81af150466f87ce819f350c71940cd90f61e240668255034d03363c4887b030a09642c58bd2819714a450a40c9800a0ce205dc00516a102e672f81e3122102ce0028783001502ae0598cf900aa11cc05540b39db633e40da80aa815b0f6c1b940ab800a2d32054c6af05d6048476040a7800a1e1c00540a3888a0fc463b40518de20142045c0050396073c009407d800a2cfa02bc005129d007e002801f1dca0d92028d0090dd618741ab8736807b06ec02a401f99f2001406586630716053a002c28b0009002616682c91a2d001601e808b000a007c2bb800900a202a4122401f800a3abc00f400580ae0014028801f062611ec192405780ae002409d80ab000b022c004856b1fc6028c03e800501133af4044407d80ae01f2051ce6d02d2028a045c01f00ae029c002805f011605a47368fe301460c72045c0a7000a15d402b805f003e01440c0902b0d4e1c541518057014e001402f857500a2060400f902b0d4e022c157833680c316b47ed401f803e0182045c0510e32015c00483330662022c1208340815701444368004814f015c035406180c2014204acbf71812081c60b4057850e109c004803d014e14d41508087031601e42f582b9025a0acc1a1822700ae025402880a39db6028a053cd8704d2089a051c4930a7a0cea04ac16906da0142030c369044d015e13d8ebc80a3018402885e700ae002469c829302ad015e04a805100c200f42d2800b0fae150466f85e7000a15d402b8008812b033c030408989b2098a030c051000a15d4004806108da098a030c03d00c20c6c004405780ae0b92030c051000a018400a808919f215d474080e8811333e4145803d00a200140308fa3007207e40044051812a33e4044800900a20e7c6c38039031601ac09a80a7051607e204ac28b044e014467c8089002a1264028803919f20224004837903f10146004803d05160a1c03c826d04d602ac09d817100a202542bd8c88812b0a7c1714089807a41ba03ec13b001101e61278d6c80c3033c02fc06100be01aa030c0130d3e01e4030870680f3004c1f58489060a42fc05981811d763b9a030c57319be1504035872b013642fc24480130d3e0b1c09a806b0cb2197c0e883af05861cac2a083eb19be0f94030886d0165018634f81d108060a9416c81c304ee0f7c162860a8027004c85f859f06c9004e03584890026018439682d31dca24ec76c812d062a1a0a030c013091202b416986ff0e120ecc05c893b21d20e2c280874f04f206aa009c06b00f2113424b848905a61504030831b1db6162466f8fe304c2004c059805500ee028c1aa830100fe038c13a839b05ee208445d4013891201847f182d31bbe15cc7b687330766006c0e68013012a2e5411740798792018676d876d0912018405981810ae6337c035872b091215043b6806101660624169807901761cb432f86590366423c19e8d01123609d413782a7055202241de80c900fa0a446a1859680fb122416980e3058e0f941ef807d104a0ba417b850a80c3122416980790a8202ec035872b0e5a196466f857303e20c040e882c705860a94030809b885a3bf2030c6c505a6026c13a82d907ca0f7c030822d03ed026e13f834f01dd01e605d876d00d61cac3968659091219fc2dd86050c0217e416982770136154c216833d01660c0467f807906c1026e244876d04ee09e4035872b0136114448d853900fe03f406b409b80d61cac66f8573091215042ab80bb0eda09dc32c867f0c0617e430086050e5a026c4b480830b26140c06685390165033616983011b0a0d140a883fb045d02ee4528497085209e40b240b9862a07ea05bc2ed117a0a52059c239071a01fa051c055035e3b6c55a409b8ade13443c24097a1d603ec45d405d8e12017203ac17f0d49018e45d90eb0292119462b8c4f0146046a02ec76d069a06a202bc17b03f1013e67c8132807f01344284021989e094468540038ad20702000c0011b6609dc0014019807a1e02003cedb1365000e6c78003000e00640108003000e0a1c4de40198032279a010c0210b12000c1238007000627fc01f800903fa008467c80070006015402782f31aee0c8c2b58589000236cc03b81c114021d940d88db713621d2483d404f800e000c01f800913cd00fe0fe80210b12000c003807702d20b4a010c417007a00046d98021003209dc6c74019800600046d9827904e609b46508d271a8e067c02680a30032030c3db87b50f22383c43390190b460d4c0f740218006001c4f34019800236cc0038279194209b46a380a304e6349c02682d303fa000c50380c30be61edc6d587910522061c6bb40038006328400082791b65000e07a8c788003000c6d180010042041460c4001807e000400c80070426015a01fcd270002001c01f804f00af01d4169404f8006368c0108c19003208946d583f3007e2f6c63c403f8042306400187b08063057401b40218002006400380308003000c6d18c790206008400082711a4d)) (q (ReplayFast.packedGroup 6 0x40078009009a062c17a911702be0afc444812d1e9d01366c38146806b00d4133821304de1ffc000800f009a17846c3814702be0e4c45f821119f2040a026c213010d01161f78a0b006500ae04f80a11929003e007857121d600ac5fb803584260a82015c02b001e2ff40e3857121d6179c0048c1307522f5c0268c03011a30742ea8681006a2f9c1be82b9048607f46048065182e042c2f98be1112a1f943fe884d04620a6a01acc1d0d02002460985d50bce0ea401a8111008a131421a812304ba1f1460d863d0f2d0236007898f21d5013600790f721d501160048c13183a03c4050803519a21fea015cbd7001e2ff405090eb0012304c0038135016207f411282130442305c5fb8c090be601145f0827904ea306c608863d059a1f0c3f28e0f102208ec015895e808b001c018c0bf0c9500ae15982b517ce1fec60e400f8056060c5eb826b17c2027c60b8031026a099c078826917ee304402685f3033e030c3db8791001e07bc3c48095059e0ab460140318512007200bc5e70faa005c0aa402b803a0a240048bd70002095c5f6813504d233e40629117207a0482010c19f035a02d2007c26b19f62f82004c009001e0084035883f05810086022801d800e09ac3254009808a04d40078001001201ac2b88213044200840a38031057e0ad46e0802b1a6a09446334009808a04d4003800f0002002c133826904da09ac04b808d003a0024079804918f6313c01fc63903fa00fc479873f08c603ec25786c90c523d6c63b4009808a04d400782e7193208840188009192d00760228135001e00045eb8c1104ae2fb411080311812002615a80090039025e3678bd718362fdc3dd8be0811b1be460a40318016003c04580310211022e39a8171008e17b41108225122a1cec384870d01f6032c183403182e20884112851f0061020663d825719e50116040804503150206007883f0102022c0468dc5079a1b5c2f4888910621c242bb8e8100d621ec133819304d20a2405b814c811b15dc2518e1281171e2c1e583c700be16b41884081907e003c040878b078e167c00580b300d6167c13482f502d1020600780011efe002c08480b319f2020429484a30aea0f0422e840f085a063c094808b039605c41128d7c811715d40fa808d070102060d28150801f20fc00740318016042472080b2804f1b9c117401387560fac3b683270291003e2f280130f160f2c1e2800f004e01142288455089e00c432280a8806f0a0400540318156246c02f90eb07e60c64142831f0046355417f8061032a3a3c07181fd0062018c01b815d04fa30ca031cd0b0492313a01bc03718ae32cc08080070826175c6a586e50dd216540054031995e33340188cc48027004c22881aa80b703fc003401b804a014c6be4019981231a468d8bdb1ae9004e0d58e79035600640bf818104c605f41e185e5002609cc18f805f03960c84347841f04f2014a009c1ab003205f40bf845503520f0c2f280130b12006c0e5815706421a3c499809b014d006e00c817f0302098c0be854b0a9e179422a81a9002e0f0c21a83e300be246c87581950506042407e83210d1e032c35b91190de2287c02d80e304de025c87a80628033179422a81a9002e035a009c5e5035611540d48013002f15342a4855502e5004e00c81ab08aa06a406b83c30bca153c2a5817f02fa05ec009828306421a3c79b8ac5021203f406586b7143e044c02d826f21dd004e2a5854f0786113c22a8013002e25940cb4019835611540d483c30032022c39580170036017c0e580808037073c135832100361f3c5df8bc908ca2eaa00dcbc1179611945d640178e5619641e1844f08aa005c00d809b00be09ac09f818104ce066c8558f3081370f6439583c30bca055c109841f126613b402988d301f5022e1e1844f08aa1794142828301c204ec08480fd0c82032c35b80d70a9e05fc0be83210d1e016c20f88bb123611940ca401988aa06a41e1844f0bca167c2918007026a004c142828301c2190400c80818642035a00cc1fd010207cc1128629123643ac0ca801902021cfc62b8ef7189d004e2cf81350a46160432c872b0eee022c0d8819704c2026c0408263044a004a0d8c4f109760d6420e41ab899a062a0d4cfff0015069e2ca8e170281069617c81bf1e9d0686170862e833b15a4397800a832f15dc146415584c20b7a0a1d003001504ce2ed84a3102904be6a283f11a810276639809d18ed04ae64f83f11935044e08981b114d1049e65e8d97098a36ba02ec0f1029e162402e807682433d3c09581b102a104564788be081a7306c6cd83f11b5903265fb8d2107e23492032c41900ca02aa054c0e11dce04fa047c3f10155001e003836680b3263c4444007800e3b940aa808f0a19001e00381330241001e0908059002a034c08a812701923944592812d0286001c05489d8822b049c06480dd037e045402a9081164a001c0548a2313b501660cb8058824f049c090836b1e8a01da093c12f19f2067402a40c986ce049c0aa81b101923b6c4da419d837e3b6c4e7419986d600520c4c523015504ce02789b0811f023c09040078312001c67c8055036204ca0c4c9fb06d604ca0c3c25d1e7a097a001c0031eda178c3b688ab03b6213a0c2c523082900160028298802700140094169800a094a0a7c005029d0596002905082c7) (ReplayFast.packedGroup 6 0xae00e80190022003c004802b000e04d405080f3016208ac10b8c931086327a015c001003a00ac017c6450622050422980888057006408740298002007432280190022003c004800d0f9607f410081d5026a099c13686910f1204546908d2904be027c21a8021008a348a010c4a3094a00da00ec01104920064000800d001e22ec2a0816701e6001c00e81fd041e082c10083871a76018c1398e8f0bfe390c77f82d7023e14a437886bb00160f840d3401d8022003c00c800d117609240048d410bb21f2c00e80e302be4224416401d8002007421a82e1001a00440078019117603cc12480091a8217643e58049051e0f8c09785db1aa90076008800f0032003445d80f3000e09240048d410bb21f2c0eb891b009200ac000801d1a76242c3d0807107c604bc14085db0456002c25281a0803b03cc0af8ca9105900660088001001e002400687cb04d609c413c8275032a01fc00c810b000e04d40fe801d0492018c6a08d2f0bb238d200ec1fd016202bc20487cb19d6333466283a90c7a012c2fb88431a5e0e1c3f287e90fd608ac3df8e0f1022200c3d280e304760b341968cdb003a0f8c0338021109a0efc17d82fd072a1b243458a05065e1cb467a40218baa0edc67a82b7024a09f200ec3bb166e175465782b719e90066006800104d609e40ca82710022003c00487cb00ca246c2ed8101000e0a2401c8a05003233ac66283ef003a1a44378821d0c5a017c18c401d8096007200cc24900c635042208470802300446168271001e003461e8c4f0402012c0088c2d001231cc2ec87cb04f231ec2fb8e3503d50046018800f00920024639800d187a17643e58011003207f41b781fd0092176405583f118ee08ac1b88c68803300340048c730002003c00c83e307e231dc2ed8e9100c2068418c831100bd0066003800918e6003461e85d90002003c3e580ab0946129c005828f041e082c63b8c690de20872008cf6b000d00060078009001a1f2c000806b0022006409b83ef004209ac367802880430004035802f0202208c409883307de10fc818826d01010066004800d00020044035800f0f96006401a80f102160b9c024809f04ae1114134802119d100d6035800701e600be13582e680530b9c0248c3d00d60004133826d189e0204100801d8fc634ba00cc0010012003400885d1001e1f2c00c810b05ce30f4035800104ce09b4627891d01010066006801d00d50046639825719d5003600881d3007e1934006825b0ff220f40078035189e012c0e2800918e600bc1d485e7026a07f4112822118ee31a41da879b07e217cc2e684350fca1fac3f6881510221e944298637028a01cc59b8617109a157c34584a8802300fc006800f006a313c00480f100320272006c03f001e00d4006801100330894150401180120194008805b021604aa008c011026a088409a81fd000e02c405780191a42324c6928d1b0b9a09e413582750bba34a46858d1f101e205c2f8863d0fde21bc11d8617065a1b4468b82b51a55006609a81fd000e02bc0258019011a327c6ba8d4504f209d46d6863d1a5e1f943f58e0f0f4a08ec59b894b056632f200cc04b026a07f400380b1015e1e6c42187e50fd6028464d8d711c1e1e946a0827904ea2cdc6cd8d89197218f4159823b065a3572008c0f10216326c64f8117192500360078029007e00d400480bf01e6001c00680650076013405584a72096128c00580fb014e0b8411e872d00da006477a80111a4a34ac3688df109e501b62f381cb04420ae40ab83e902de03ba008c0f300522f6c008404d8012003c01f803501920134008c06d002235d2036c04902be0814036879f0fce34440f38dad059a09dc6c6403b801e03cc004800d013e0124014803f0bce00d401d80ab019201340088d7502be0814036879f0fce1ecc68881eb018e36b42f784630c7e0c7c1f5867e809b01241f8820919f61fac3d2806d02b2057c65c82b91ae100ee00780f3000e00240068065007e129c251800b02821cb442f801184420a82006c00f01e6001c01d80bf007e00d40878225001a0f7410e400d8bce08940ab8011001a337c1be8541009a3a4c03081a104fe0354252869f001642fc378856502ee05b416c8152809b179c11281570022003466f8541094e10341ff81330946002c31f81410e5a1b84378827f033a01a4098902705b638540d1815280731d5401c83490a4a069a01dc03f0faa0a241be8cdf007500fe01a800f00120004026808700ca025c005809b0192012c04c83f1014600fc63b80f10216327c04f8269012a11bc102819f1aea030c15c82bb0f6e32f43448dae8133003c01a8009010e00040268065012e002c04d80c918e6365c04c80a08137026c6398d211b2e02840788bda813700fc078810b0136270440c87a70152327c64982090a4102a604f82d0813731dc59a8c4e807f04d4136826b013631ec6168c4f009200fa04dc26b000e02340798b351925025e004808700ca013404b80ab094e007204bc087009a00d400780090192025c639809b0143001c079826b1935026e0048d9718e60194007809981e2042c64d809f013209a46c44097806a002404380c909a601940268001001e0fc40518c77011a042c1848c9f16f602541028d7505720aec0934095801209b405e80d2811b001c079826b193d021e11282dc809b))) (q (q (ReplayFast.packedGroup 5 0xe0fe8223000a000c010c009065204da001c1cf00063b6c7d590b5031600bc79682b70032053200dc1b90001002e000800b00420934600400b9b4232141268d568013006c014802b0b02002c09a847d001210a40568b410062017c2a081e303c20c841ad403184da09ac23b4009801202ac00d8007005633e402a848702363b6c1a3402b801202ac00d800709220052014c0090156006c003848d19f2001c01e80ba8037003c67c805c8017072c0e7805e80130024015847d0aee00c40e585410052011c2f6801319be0f641eb8321001610b41ad4013805217b402381350426089411181cb0aee24cc20e852303160afc094808b0cb2006c13c8275019e004c07d83b08037006c03a826d006500c6015847d006100ce0e782ef083a182c1ab84e8801300ac23e80090063017c2bb8235062100ae015800708fa00cc01883d31b8a021c20c40338aee064469c817d0056001c018847d021e09ac035821f01a100c6042807b17763eac85a817d064205e40e5821f00d500ae078847d0aee00ac7d08092805703c409a847d07aa00c4015852b012204740c3403188fa00c4019402b806200ac10f803504ea03b406d807f0a1a000c0b0403587aa15dc6f2847504ba0c3c33e85510bca178c08e81850a520592019c0f1005601aa018c26b04da3792015c3d50b0604d40148223044a0d7c2778e70805304d411182250831008e256826b04da1dba010cc8117ba321420c808e803b014c3f086fa80330d440b18893016d00466b38c0507e235a2007c9c7207a05ec7778ee5003e42fc07e813d04d2050403c400d83020cfa005c3e5031900262ba800907721162004c5751c260a240b8816a8003003c00680110032007464780f3000e043c00e800d005233340e38011001e006464780f3000e027c024800919d60ea400087cb0042008c08b85cd07e23314055827304de128c253819500fe0504005863d0be2067c39680c319ea1edc40987a310ca1b640388681195e086c1578cda804300440078019001a007464780f3000e0a24014809f0092000400487cb0056065401080e302be00c43cf882d00de43d41f18e8e806301243f387b30836030c662819f04de01fa010c0010bb600440078019001a007464780f3000e0a24010821f028208740d0819d00a100ae2ed863f02662bb2014c001005e00043228011001e0064006801d191e03cc003809f001233ac3e5806519da0a5c1f78441033a02ac136814319e61cb40198cf50f6e17547f5401d8032000400e8029005e043a014c02b0052007400c8011001e002400687cb000e0284079826704d209b42ec8c93192e32646518e3503d1) (ReplayFast.packedGroup 4 0x246c256813500d6087c7d58ee5031605fc075850c801b2b4c3af80f6800b001467c8edb0017001c02a8175035e03da002ccf91db60172000c18b05ea001402182bf0a82072c00180090aee1cec39b8cdf056604a409c82b90b4a0df42f38069000207f41448213001a155c0cb817f02f6002c0098017003602ac00e876d00320084011827504660044126832b18d60e6403e402382fe056c3f0823f01490086003827704f20b5200ec4af0392039433e801d01f5006e04180c110be412c342823f01f61b7c05c88d2802f09740e484ad0956164c767401388a2290a005c5a50396000c004800b14861e2c14e8012801b337c2a98643066a1e54226800b8832002c055400580061c3c159800c80070ee417a8329002e001400180090aee1ce439d8059174a04dc158802304da099c134826b0322117c0e7817f030204fc00d8041080e0724257401b803603ec3a984fd0fc210bc0ec802480371b9401340178512001619485770e7604d4135826904ce003c18880c500420534173819f021a00041c8810504ca03343758b4880073b6c00181351cb63dfc5dd90b5060609a41358263018a053417387db10f5000e144826b04d2001c2c085770006001400d80210a82005c062401b9f56062c0178f2d057e0b9c07a80f9003500162bb83290e71)) (q (ReplayFast.packedGroup 3 0x545da8cf915a600143b286af001a001c7bf859f01562afc4758970800716240014011801a001c0088f7f000500460558013001a001c005856b0b3e2afc0c582f50232436421d8ac7107e19c44f08ac8801b0d9c0dd80f68017000c2c48cf9001601da000c001002e003467c80df00ed00362bb800d00ae000c3b680111ed9005e67c800b81e2002a008c38900210036027800181ee0664481800d00020792009c19901ed003656b80130eaa007c739800c802733e402a80f7037606fc01640118002039c718400986c6001a002c14b00aa0ba417880e880030014000800f000733e40a74001800a000c000805f0012) (ReplayFast.packedGroup 2 0x600340004003800233e402a81bd01b9000667c814f000a002c5da8001000603a408380170012001c2b58ebd00f9001e3aa856b1e3a166c8338189001e001c06c811b061602ea003c4a5000d003e24f8006801b003c0034005809e000e005800101ee2b54008814b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25929 : (runProg 6 (evenMask 217) (s25929,get4 s25929 0) p25929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h87 h88 h90 h94 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z4899 u56 56) u120 120),Z992,Z992⟩,⟨Z1870,Z6812,Z1870,Z1870⟩,(R u113 Z2612 113)⟩,⟨⟨Z177,Z3823,Z177,Z177⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5198,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2051,(R Z7016 u70 70),Z2051,Z2051⟩,(R u49 Z2902 49)⟩,⟨⟨Z366,Z4236,Z366,Z366⟩,⟨(R u90 Z1441 90),(R (R Z5469 u56 56) u120 120),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2240 107),Z7474,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4712 u56 56) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1613 87),(R (R Z5833 u56 56) u120 120),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7753,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1026 88),Z4946,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1890,Z6864,Z1890,Z1890⟩,Z2664⟩,⟨⟨(R u1 Z200 1),Z3874,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1281 90),Z5260,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2086,(R Z7141 u94 94),Z2086,Z2086⟩,(R u90 Z2987 90)⟩,⟨⟨(R Z483 u26 26),(R (R Z4356 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1459,Z5508,Z1459,Z1459⟩,⟨(R u107 Z2272 107),(R Z7532 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3179⟩,⟨⟨Z750,(R (R Z4747 u56 56) u120 120),Z750,Z750⟩,⟨Z1658,(R (R Z5871 u56 56) u120 120),Z1658,Z1658⟩,⟨(R u49 Z2491 49),(R Z7782 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5004,Z1076,Z1076⟩,⟨Z1956,(R Z6939 u70 70),Z1956,Z1956⟩,(R u113 Z2712 113)⟩,⟨⟨Z309,Z4012,Z309,Z309⟩,⟨(R (R u90 Z1354 90) u94 94),Z5289,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2172,(R Z7264 u94 94),Z2172,Z2172⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z531 43),(R (R Z4538 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1521,Z5716,Z1521,Z1521⟩,⟨(R u109 Z2314 109),(R Z7598 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3220⟩,⟨⟨(R u16 Z797 16),Z4801,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1769,(R Z6580 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z7803,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3415⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1128,Z5031,Z1128,Z1128⟩,⟨(R Z1995 u70 70),(R Z6967 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2778⟩,⟨⟨(R u87 Z340 87),Z4100,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1409,Z5376,Z1409,Z1409⟩,⟨(R u43 Z2217 43),(R Z7444 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3083⟩,⟨⟨Z589,(R (R Z4636 u56 56) u120 120),Z589,Z589⟩,⟨Z1585,(R (R Z5779 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u45 Z2335 45),(R Z7700 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3274⟩,⟨⟨(R u90 Z923 90),Z4861,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1833,(R Z6739 u94 94),Z1833,Z1833⟩,(R u113 Z2552 113),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z1877,(R Z6839 u94 94),Z1877,Z1877⟩,(R u113 Z2617 113)⟩,⟨⟨Z183,Z3848,Z183,Z183⟩,⟨(R u88 (R u87 Z1233 87) 88),Z5210,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2058,(R Z7026 u70 70),Z2058,Z2058⟩,Z2947⟩,⟨⟨Z386,Z4246,Z386,Z386⟩,⟨Z1446,(R (R Z5490 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u43 Z2244 43),Z7488,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z4720 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1617,(R (R Z5847 u56 56) u120 120),Z1617,Z1617⟩,⟨Z2435,(R Z7769 u94 94),Z2435,Z2435⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),Z4955,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u109 Z1918 109),(R Z6886 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2674⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1287 90),Z5267,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2096 u120 120),Z7165,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4472,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1468,Z5667,Z1468,Z1468⟩,⟨(R u107 Z2276 107),(R Z7536 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3184⟩,⟨⟨(R Z774 u80 80),Z4769,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6088 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7786 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,Z5012,Z1101,Z1101⟩,⟨Z1967,(R Z6943 u70 70),Z1967,Z1967⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z324 u23 23),(R (R Z4034 u56 56) u120 120),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1361,(R (R Z5299 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2177,Z7412,Z2177,Z2177⟩,Z3052⟩,⟨⟨(R u107 Z551 107),Z4560,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5748 u56 56) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2320 109),(R Z7602 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4809 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z6590 u94 94),Z1780,Z1780⟩,⟨Z2522,Z7832,Z2522,Z2522⟩,Z3433⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5037,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2015,(R (R Z6992 u70 70) u94 94),Z2015,Z2015⟩,(R Z2782 u120 120)⟩,⟨⟨Z344,(R (R Z4106 u56 56) u120 120),Z344,Z344⟩,⟨Z1419,(R (R Z5393 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u107 Z2227 107),(R Z7453 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3092⟩,⟨⟨Z607,Z4676,Z607,Z607⟩,⟨(R u87 Z1600 87),(R (R Z5785 u56 56) u120 120),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2358 109),Z7707,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3283⟩,⟨⟨(R Z958 u23 23),Z4865,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1843,Z6760,Z1843,Z1843⟩,(R u113 Z2556 113),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z4929,Z1009,Z1009⟩,⟨Z1882,(R Z6848 u94 94),Z1882,Z1882⟩,Z2648⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨(R u88 Z1241 88),Z5221,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2067,Z7078,Z2067,Z2067⟩,(R Z2971 u26 26)⟩,⟨⟨(R u1 Z414 1),Z4268,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1451 90),Z5500,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2248 43),Z7496,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4734,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u16 Z1628 16),(R (R Z5857 u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,(R Z7774 u94 94),Z2456,Z2456⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,Z4961,Z1051,Z1051⟩,⟨(R u109 Z1931 109),(R Z6897 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2678⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R u90 Z1337 90),Z5271,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2101 u120 120),Z7217,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u90 Z499 90),(R (R Z4498 u56 56) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1505,(R (R Z5683 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u45 Z2297 45),Z7552,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3201⟩,⟨⟨(R u16 Z783 16),(R (R Z4780 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1731,(R Z6316 u94 94),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z7790 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z5017 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1981,(R Z6955 u70 70),Z1981,Z1981⟩,Z2751⟩,⟨⟨(R u87 Z329 87),Z4056,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨Z2202,Z7417,Z2202,Z2202⟩,Z3067⟩,⟨⟨(R u107 Z558 107),(R (R Z4575 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,(R (R Z5764 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z7607,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4845 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1792 43),(R Z6600 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),Z7851,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩⟩,⟨⟨⟨Z164,Z3800,Z164,Z164⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5044,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2032,(R (R Z7001 u70 70) u94 94),Z2032,Z2032⟩,Z2787⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,⟨Z1423,(R (R Z5412 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R Z7457 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3096⟩,⟨⟨(R Z614 u80 80),(R (R Z4693 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1604,(R (R Z5803 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7734 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3296⟩,⟨⟨(R u87 Z967 87),(R (R Z4879 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1853,Z6786,Z1853,Z1853⟩,(R u49 Z2576 49),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1021 88),Z4935,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1886,(R Z6852 u94 94),Z1886,Z1886⟩,(R Z2653 u56 56)⟩,⟨⟨Z191,Z3864,Z191,Z191⟩,⟨Z1267,Z5255,Z1267,Z1267⟩,⟨Z2079,(R Z7137 u94 94),Z2079,Z2079⟩,(R u90 Z2979 90)⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨(R u90 Z1455 90),(R (R Z5504 u56 56) u120 120),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2252 43),Z7517,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u16 Z726 16),Z4740,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1637 16),(R (R Z5864 u56 56) u120 120),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2484 u80 80),(R Z7778 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,Z4997,Z1067,Z1067⟩,⟨Z1946,(R Z6935 u70 70),Z1946,Z1946⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z271 u14 14),Z3988,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u90 Z1347 90),(R (R Z5281 u56 56) u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7258 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4516,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1514 u94 94),(R (R Z5702 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2307 45),Z7584,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u16 Z787 16),Z4792,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1753,(R Z6533 u94 94),Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R Z7795 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z5023,Z1115,Z1115⟩,⟨(R Z1991 u70 70),(R Z6963 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2768⟩,⟨⟨Z333,Z4080,Z333,Z333⟩,⟨Z1398,(R (R Z5323 u56 56) u120 120),Z1398,Z1398⟩,⟨Z2206,Z7422,Z2206,Z2206⟩,Z3075⟩,⟨⟨(R u16 Z576 16),Z4588,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1578,(R (R Z5770 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z7623,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3267⟩,⟨⟨Z906,(R (R Z4855 u56 56) u120 120),Z906,Z906⟩,⟨(R u107 Z1819 107),(R Z6723 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2532 49),Z3488⟩⟩,⟨⟨⟨Z172,Z3816,Z172,Z172⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5051 u56 56) u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2047,(R (R Z7005 u70 70) u94 94),Z2047,Z2047⟩,(R u87 Z2831 87)⟩,⟨⟨(R u16 Z358 16),Z4216,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1433,(R (R Z5450 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u107 Z2236 107),Z7462,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3101⟩,⟨⟨(R u45 Z634 45),Z4700,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1608,(R (R Z5819 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7738 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3303⟩,⟨⟨(R u87 Z979 87),(R (R Z4894 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1862,Z6802,Z1862,Z1862⟩,(R u113 Z2602 113),Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R (R Z4900 u56 56) u120 120),Z993,Z993⟩,⟨Z1873,(R Z6830 u94 94),Z1873,Z1873⟩,(R u113 Z2613 113)⟩,⟨⟨Z178,Z3825,Z178,Z178⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5203,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2053,(R Z7021 u70 70),Z2053,Z2053⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z368 16),(R (R Z4238 u56 56) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u90 Z1442 90),(R (R Z5477 u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2241 107),Z7475,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z4714 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R (R Z5834 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7755,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1027 88),Z4947,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u45 Z1892 45),Z6868,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2668⟩,⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1283 90),Z5262,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2088,(R Z7142 u94 94),Z2088,Z2088⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4358,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1464,Z5653,Z1464,Z1464⟩,⟨(R u107 Z2273 107),(R Z7533 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3180⟩,⟨⟨Z762,Z4748,Z762,Z762⟩,⟨(R u88 Z1660 88),(R Z5996 u94 94),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2495 49),(R Z7783 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1093,Z5006,Z1093,Z1093⟩,⟨Z1959,(R Z6940 u70 70),Z1959,Z1959⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z321 u23 23),Z4016,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5291,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2173,Z7398,Z2173,Z2173⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z545 107),(R (R Z4540 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1523,(R (R Z5739 u56 56) u120 120),Z1523,Z1523⟩,⟨(R u109 Z2315 109),(R Z7599 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3232⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4802,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z6585 u94 94),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z7825,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3418⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨(R u88 Z1134 88),(R (R Z5032 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1996,(R Z6968 u70 70),Z1996,Z1996⟩,Z2779⟩,⟨⟨Z341,Z4102,Z341,Z341⟩,⟨Z1410,(R (R Z5378 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z7445,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3087⟩,⟨⟨Z593,Z4644,Z593,Z593⟩,⟨Z1588,Z5781,Z1588,Z1588⟩,⟨(R u45 Z2337 45),(R Z7701 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3276⟩,⟨⟨(R u90 Z924 90),Z4862,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1837,Z6740,Z1837,Z1837⟩,(R u113 Z2553 113),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,Z4926,Z1003,Z1003⟩,⟨Z1879,Z6841,Z1879,Z1879⟩,Z2626⟩,⟨⟨Z184,Z3854,Z184,Z184⟩,⟨(R u88 (R u87 Z1235 87) 88),Z5211,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2060,(R Z7027 u70 70),Z2060,Z2060⟩,Z2949⟩,⟨⟨(R u88 Z389 88),Z4248,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1447,Z5491,Z1447,Z1447⟩,⟨(R u43 Z2245 43),(R Z7492 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4724,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R u87 Z1618 87),(R (R Z5848 u56 56) u120 120),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u16 Z2451 16),(R Z7770 u94 94),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1033 88),Z4957,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u109 Z1924 109),(R Z6888 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2675 u120 120)⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,Z5268,Z1306,Z1306⟩,⟨(R Z2098 u120 120),Z7168,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z2993⟩,⟨⟨(R u78 Z496 78),Z4484,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1471,(R (R Z5668 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u107 Z2277 107),(R Z7537 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3186⟩,⟨⟨(R Z775 u80 80),Z4773,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6134 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7787 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,Z5013,Z1102,Z1102⟩,⟨Z1969,(R Z6945 u70 70),Z1969,Z1969⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z325 u23 23),(R (R Z4036 u56 56) u120 120),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1362,Z5300,Z1362,Z1362⟩,⟨Z2178,Z7413,Z2178,Z2178⟩,Z3053⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1541 u26 26),(R (R Z5749 u56 56) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2321 109),(R Z7603 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4810,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R Z6592 u94 94),Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z7833,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3436⟩⟩,⟨⟨⟨Z161,Z3793,Z161,Z161⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5038 u56 56) u120 120),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2017,(R Z6993 u70 70),Z2017,Z2017⟩,(R Z2783 u120 120)⟩,⟨⟨(R u87 Z345 87),(R (R Z4107 u56 56) u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1420,Z5394,Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z7454 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3093⟩,⟨⟨Z611,(R (R Z4678 u56 56) u120 120),Z611,Z611⟩,⟨Z1601,(R (R Z5792 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7708,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3291⟩,⟨⟨(R Z959 u23 23),Z4866,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,Z6780,Z1847,Z1847⟩,(R u113 Z2557 113),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1016 88),Z4931,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1883,(R Z6849 u94 94),Z1883,Z1883⟩,(R Z2650 u56 56)⟩,⟨⟨Z188,Z3861,Z188,Z188⟩,⟨(R u88 Z1244 88),Z5247,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z2072 u56 56),(R Z7086 u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u65 Z437 65),Z4296,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1452 90),Z5501,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2249 43),Z7497,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4735,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u16 Z1631 16),(R (R Z5858 u56 56) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2478,(R Z7775 u94 94),Z2478,Z2478⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1063 u23 23),(R (R Z4962 u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1939,(R (R Z6908 u70 70) u94 94),Z1939,Z1939⟩,(R Z2679 u120 120)⟩,⟨⟨(R Z268 u14 14),Z3885,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u90 Z1341 90),Z5272,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7218 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u90 Z501 90),(R (R Z4500 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1507,(R (R Z5689 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u45 Z2299 45),Z7553,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3205⟩,⟨⟨(R u16 Z784 16),Z4781,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1742,Z6336,Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z7791 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,Z5018,Z1112,Z1112⟩,⟨Z1983,(R Z6960 u70 70),Z1983,Z1983⟩,Z2754⟩,⟨⟨Z330,Z4060,Z330,Z330⟩,⟨Z1385,(R (R Z5307 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2203,Z7418,Z2203,Z2203⟩,Z3070⟩,⟨⟨Z559,(R (R Z4576 u56 56) u120 120),Z559,Z559⟩,⟨Z1573,Z5765,Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z7608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨Z883,Z4846,Z883,Z883⟩,⟨(R u43 Z1793 43),(R Z6716 u70 70),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2529 49),Z3463⟩⟩,⟨⟨⟨Z165,Z3810,Z165,Z165⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5046,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2043,(R (R Z7002 u70 70) u94 94),Z2043,Z2043⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z354,Z4120,Z354,Z354⟩,⟨Z1430,(R (R Z5413 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u107 Z2233 107),(R Z7458 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3098⟩,⟨⟨(R Z616 u80 80),(R (R Z4694 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1605,(R (R Z5807 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u109 Z2363 109),(R Z7735 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3297⟩,⟨⟨(R u87 Z968 87),Z4882,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1856,Z6789,Z1856,Z1856⟩,(R u49 Z2579 49),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1022 88),Z4942,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1887,(R Z6853 u94 94),Z1887,Z1887⟩,(R Z2654 u56 56)⟩,⟨⟨Z192,Z3866,Z192,Z192⟩,⟨(R Z1276 u26 26),Z5257,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2080,(R Z7138 u94 94),Z2080,Z2080⟩,Z2983⟩,⟨⟨Z463,Z4328,Z463,Z463⟩,⟨Z1456,(R (R Z5505 u56 56) u120 120),Z1456,Z1456⟩,⟨(R u107 Z2269 107),(R Z7522 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3153⟩,⟨⟨(R u16 Z729 16),Z4741,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1638,(R (R Z5865 u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2485 u80 80),(R Z7779 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1068 u23 23),(R (R Z4998 u56 56) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1949,(R Z6936 u70 70),Z1949,Z1949⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z272 u14 14),Z4008,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u90 Z1348 90),Z5282,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7259 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨(R Z1515 u94 94),(R (R Z5703 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),(R Z7588 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u16 Z794 16),Z4794,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1754,Z6553,Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z7796 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),(R (R Z5025 u56 56) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1992 u70 70),(R Z6964 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2769⟩,⟨⟨(R u87 Z334 87),Z4084,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1399,(R (R Z5359 u56 56) u120 120),Z1399,Z1399⟩,⟨(R u43 Z2211 43),(R Z7435 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3076⟩,⟨⟨(R u16 Z577 16),(R (R Z4608 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1579,(R (R Z5775 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z7629,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3268⟩,⟨⟨(R Z907 u26 26),Z4858,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1827 107),(R Z6724 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2549 113),Z3491⟩⟩,⟨⟨⟨Z174,Z3818,Z174,Z174⟩,⟨(R u87 Z1190 87),(R (R Z5052 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R (R Z7006 u70 70) u94 94),Z2048,Z2048⟩,(R u87 Z2832 87)⟩,⟨⟨Z360,Z4220,Z360,Z360⟩,⟨(R Z1434 u26 26),Z5451,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2237 107),Z7463,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3102⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4704,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(R (R Z5824 u56 56) u120 120),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7740 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3306⟩,⟨⟨Z986,Z4895,Z986,Z986⟩,⟨Z1863,Z6808,Z1863,Z1863⟩,(R u113 Z2603 113),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,Z4902,Z997,Z997⟩,⟨Z1875,Z6831,Z1875,Z1875⟩,(R u113 Z2614 113)⟩,⟨⟨Z180,Z3830,Z180,Z180⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5204 u56 56) u120 120),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2054,(R Z7022 u70 70),Z2054,Z2054⟩,Z2942⟩,⟨⟨(R u16 Z371 16),(R (R Z4240 u56 56) u120 120),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u90 Z1443 90),(R (R Z5484 u56 56) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2242,Z7479,Z2242,Z2242⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z659 109),(R (R Z4716 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1615 87),(R (R Z5839 u56 56) u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7765,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1028 88),(R (R Z4948 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u45 Z1898 45),Z6869,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2669⟩,⟨⟨(R u65 Z231 65),Z3876,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1284 90),Z5263,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2090,(R Z7143 u94 94),Z2090,Z2090⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4360,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1466,(R (R Z5659 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2274 107),(R Z7534 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3181⟩,⟨⟨(R Z772 u80 80),Z4749,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1669 88),(R Z6044 u70 70),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2496 49),(R Z7784 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨Z1962,(R Z6941 u70 70),Z1962,Z1962⟩,(R u113 Z2714 113)⟩,⟨⟨Z322,Z4020,Z322,Z322⟩,⟨(R (R u90 Z1356 90) u94 94),Z5293,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2175,(R Z7402 u94 94),Z2175,Z2175⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z547 107),Z4548,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1528,(R (R Z5743 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u109 Z2316 109),(R Z7600 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3234⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4804,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z6586 u94 94),Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z7826,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3420⟩⟩,⟨⟨⟨Z158,Z3769,Z158,Z158⟩,⟨(R (R Z1146 u70 70) u94 94),Z5033,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R Z6970 u70 70),Z2006,Z2006⟩,Z2780⟩,⟨⟨(R u87 Z342 87),Z4104,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1411,Z5381,Z1411,Z1411⟩,⟨(R u43 Z2225 43),Z7449,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3089⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨Z1591,(R (R Z5783 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u109 Z2356 109),(R Z7704 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3277⟩,⟨⟨Z932,Z4863,Z932,Z932⟩,⟨Z1840,Z6751,Z1840,Z1840⟩,(R u113 Z2554 113),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,Z4927,Z1004,Z1004⟩,⟨Z1880,Z6843,Z1880,Z1880⟩,Z2628⟩,⟨⟨Z185,Z3858,Z185,Z185⟩,⟨(R u88 Z1238 88),(R (R Z5218 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2062,(R Z7033 u70 70),Z2062,Z2062⟩,Z2958⟩,⟨⟨(R u88 Z398 88),Z4252,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1449,(R (R Z5495 u56 56) u120 120),Z1449,Z1449⟩,⟨(R u43 Z2246 43),Z7493,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4728,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1621,(R (R Z5849 u56 56) u120 120),Z1621,Z1621⟩,⟨(R u16 Z2454 16),(R Z7771 u94 94),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1034 88),Z4958,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u109 Z1925 109),(R (R Z6892 u70 70) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2676 u120 120)⟩,⟨⟨(R Z244 u70 70),Z3882,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1335 90),Z5269,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2099 u120 120),Z7189,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4492,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1477,Z5671,Z1477,Z1477⟩,⟨(R u107 Z2278 107),(R Z7538 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3195⟩,⟨⟨Z776,Z4774,Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6136 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7788 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1103,Z5014,Z1103,Z1103⟩,⟨Z1972,(R Z6946 u70 70),Z1972,Z1972⟩,Z2734⟩,⟨⟨(R Z326 u23 23),Z4040,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1365,Z5302,Z1365,Z1365⟩,⟨Z2179,(R Z7414 u94 94),Z2179,Z2179⟩,Z3063⟩,⟨⟨(R u107 Z556 107),(R (R Z4573 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5757 u56 56) u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),(R Z7604 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4839,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z6597 u94 94),Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z7839,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3437⟩⟩,⟨⟨⟨Z162,Z3795,Z162,Z162⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5042,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2018,(R Z6997 u70 70),Z2018,Z2018⟩,(R Z2784 u120 120)⟩,⟨⟨(R u87 Z346 87),(R (R Z4108 u56 56) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1421,(R (R Z5404 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z7455 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3094⟩,⟨⟨(R Z612 u80 80),(R (R Z4680 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1602,(R (R Z5798 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 Z2360 109),Z7718,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3293⟩,⟨⟨Z960,Z4867,Z960,Z960⟩,⟨Z1849,(R Z6784 u94 94),Z1849,Z1849⟩,(R u113 Z2558 113),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z4932,Z1018,Z1018⟩,⟨Z1884,(R Z6850 u94 94),Z1884,Z1884⟩,(R Z2651 u56 56)⟩,⟨⟨Z189,Z3862,Z189,Z189⟩,⟨(R (R u88 Z1253 88) u120 120),Z5248,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2076,(R Z7098 u94 94),Z2076,Z2076⟩,Z2973⟩,⟨⟨(R u65 Z440 65),(R (R Z4298 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1453 90),Z5502,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2250 43),Z7512,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4736,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1632,(R (R Z5859 u56 56) u120 120),Z1632,Z1632⟩,⟨Z2482,(R Z7776 u94 94),Z2482,Z2482⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1064 u23 23),Z4963,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1943,(R Z6932 u70 70),Z1943,Z1943⟩,(R Z2680 u120 120)⟩,⟨⟨(R Z269 u14 14),Z3976,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1342 90),(R (R Z5273 u56 56) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7248 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4502,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1509,(R (R Z5694 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R Z7579 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u16 Z785 16),Z4782,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1743,(R Z6368 u94 94),Z1743,Z1743⟩,⟨(R u113 Z2511 113),(R Z7792 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,Z5019,Z1113,Z1113⟩,⟨Z1986,(R Z6961 u70 70),Z1986,Z1986⟩,(R Z2755 u56 56)⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,⟨Z1388,(R (R Z5308 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2204,Z7419,Z2204,Z2204⟩,Z3073⟩,⟨⟨Z565,Z4580,Z565,Z565⟩,⟨Z1575,Z5767,Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z7612,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3264⟩,⟨⟨Z896,Z4849,Z896,Z896⟩,⟨(R u107 Z1815 107),(R Z6718 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2530 49),Z3464⟩⟩,⟨⟨⟨Z166,Z3811,Z166,Z166⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5047 u56 56) u120 120),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2044,(R (R Z7003 u70 70) u94 94),Z2044,Z2044⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R u16 Z355 16),Z4212,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1431,(R (R Z5414 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u107 Z2234 107),(R Z7459 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3099⟩,⟨⟨(R Z617 u80 80),(R (R Z4695 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u87 Z1606 87),(R (R Z5811 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7736 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3300⟩,⟨⟨Z970,(R (R Z4885 u56 56) u120 120),Z970,Z970⟩,⟨Z1858,Z6795,Z1858,Z1858⟩,(R u49 Z2587 49),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,Z4943,Z1024,Z1024⟩,⟨Z1888,(R Z6854 u94 94),Z1888,Z1888⟩,Z2662⟩,⟨⟨Z193,Z3868,Z193,Z193⟩,⟨(R Z1278 u26 26),Z5258,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2082,(R Z7139 u94 94),Z2082,Z2082⟩,Z2984⟩,⟨⟨Z474,Z4352,Z474,Z474⟩,⟨Z1457,Z5506,Z1457,Z1457⟩,⟨(R u107 Z2270 107),Z7527,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3158⟩,⟨⟨(R u16 Z730 16),Z4743,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u16 Z1641 16),(R (R Z5869 u56 56) u120 120),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2486 u80 80),(R Z7780 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1070 87),Z5002,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1953,(R (R Z6937 u70 70) u94 94),Z1953,Z1953⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z273 u14 14),Z4009,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u90 Z1349 90),Z5284,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7260 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z519 43),Z4532,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1516 u94 94),(R (R Z5704 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),Z7593,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u16 Z795 16),(R (R Z4795 u56 56) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1755,(R Z6569 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z7798,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),Z5026,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1993 u70 70),(R Z6965 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2770⟩,⟨⟨Z335,Z4088,Z335,Z335⟩,⟨Z1407,Z5363,Z1407,Z1407⟩,⟨(R u43 Z2213 43),Z7436,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3077⟩,⟨⟨Z579,Z4628,Z579,Z579⟩,⟨Z1582,Z5776,Z1582,Z1582⟩,⟨(R u45 Z2332 45),(R Z7698 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3270⟩,⟨⟨(R Z908 u26 26),Z4859,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1828 107),(R Z6725 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2550 113),Z3493⟩⟩,⟨⟨⟨Z175,Z3820,Z175,Z175⟩,⟨(R u87 Z1193 87),(R (R Z5053 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R (R Z7008 u70 70) u94 94),Z2049,Z2049⟩,(R u87 Z2833 87)⟩,⟨⟨(R u16 Z362 16),Z4224,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1437 u26 26),Z5459,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2238 107),Z7464,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3103⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4708,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1611,(R (R Z5828 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7749,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3309⟩,⟨⟨Z989,Z4896,Z989,Z989⟩,⟨Z1866,(R Z6809 u94 94),Z1866,Z1866⟩,(R u113 Z2604 113),Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3598,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,Z4921,Z998,Z998⟩,⟨Z1876,Z6834,Z1876,Z1876⟩,(R u113 Z2616 113)⟩,⟨⟨Z182,Z3847,Z182,Z182⟩,⟨(R u88 (R u87 Z1232 87) 88),Z5207,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2056,(R Z7023 u70 70),Z2056,Z2056⟩,Z2946⟩,⟨⟨(R u88 Z385 88),Z4244,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1445,Z5485,Z1445,Z1445⟩,⟨(R u43 Z2243 43),Z7485,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u109 Z660 109),(R (R Z4718 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1616 87),(R (R Z5843 u56 56) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7768,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨(R u45 Z1899 45),Z6883,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2670⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1286 90),(R (R Z5264 u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2093,(R Z7144 u94 94),Z2093,Z2093⟩,(R u90 Z2991 90)⟩,⟨⟨(R u78 Z486 78),Z4470,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1467,Z5662,Z1467,Z1467⟩,⟨(R u107 Z2275 107),(R Z7535 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3182⟩,⟨⟨(R Z773 u80 80),Z4768,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z6068 u70 70) u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2499 49),(R Z7785 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R (R Z5008 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1964,(R Z6942 u70 70),Z1964,Z1964⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z323 u23 23),Z4032,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5294 u56 56) u120 120),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2176,Z7407,Z2176,Z2176⟩,Z3047⟩,⟨⟨(R u107 Z548 107),Z4552,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1534,(R (R Z5747 u56 56) u120 120),Z1534,Z1534⟩,⟨(R u109 Z2317 109),(R Z7601 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4805,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R Z6588 u94 94),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z7828,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3432⟩⟩,⟨⟨⟨Z159,Z3773,Z159,Z159⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5035,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2012,(R (R Z6983 u70 70) u94 94),Z2012,Z2012⟩,(R Z2781 u120 120)⟩,⟨⟨(R u87 Z343 87),(R (R Z4105 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,(R (R Z5386 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u107 Z2226 107),Z7452,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3091⟩,⟨⟨Z605,(R (R Z4660 u56 56) u120 120),Z605,Z605⟩,⟨Z1599,(R (R Z5784 u56 56) u120 120),Z1599,Z1599⟩,⟨(R u109 Z2357 109),Z7705,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3280⟩,⟨⟨(R Z957 u23 23),(R (R Z4864 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1841,(R Z6755 u94 94),Z1841,Z1841⟩,(R u113 Z2555 113),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,Z4928,Z1005,Z1005⟩,⟨Z1881,Z6844,Z1881,Z1881⟩,Z2636⟩,⟨⟨Z186,Z3859,Z186,Z186⟩,⟨(R u88 Z1239 88),Z5219,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2064,(R Z7073 u94 94),Z2064,Z2064⟩,Z2960⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4266,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u90 Z1450 90),(R (R Z5499 u56 56) u120 120),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2247 43),Z7494,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4732,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1625,(R (R Z5853 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u16 Z2455 16),(R Z7772 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,Z4959,Z1039,Z1039⟩,⟨(R u109 Z1930 109),(R Z6893 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2677 u120 120)⟩,⟨⟨Z250,Z3883,Z250,Z250⟩,⟨(R u90 Z1336 90),Z5270,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2100 u120 120),(R Z7193 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z498 78),Z4496,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1490,(R (R Z5676 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2294,Z7547,Z2294,Z2294⟩,Z3198⟩,⟨⟨(R u16 Z782 16),Z4779,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6313 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7789 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1104,Z5016,Z1104,Z1104⟩,⟨Z1975,(R (R Z6950 u70 70) u94 94),Z1975,Z1975⟩,Z2742⟩,⟨⟨Z328,Z4044,Z328,Z328⟩,⟨Z1371,(R (R Z5303 u56 56) u120 120),Z1371,Z1371⟩,⟨Z2201,Z7415,Z2201,Z2201⟩,Z3065⟩,⟨⟨(R u107 Z557 107),(R (R Z4574 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5758,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),Z7605,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4844,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6598 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z7848,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3439⟩⟩,⟨⟨⟨Z163,Z3799,Z163,Z163⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5043 u56 56) u120 120),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2021,(R Z7000 u70 70),Z2021,Z2021⟩,(R Z2786 u120 120)⟩,⟨⟨Z348,Z4112,Z348,Z348⟩,⟨Z1422,(R (R Z5408 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2230 107),(R Z7456 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3095⟩,⟨⟨(R Z613 u80 80),Z4688,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u87 Z1603 87),Z5802,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2361 109),(R Z7733 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3294⟩,⟨⟨(R Z962 u23 23),(R (R Z4872 u56 56) u120 120),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1850,Z6785,Z1850,Z1850⟩,Z2575,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1020 88),(R (R Z4933 u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1885,(R Z6851 u94 94),Z1885,Z1885⟩,Z2652⟩,⟨⟨Z190,Z3863,Z190,Z190⟩,⟨Z1254,(R (R Z5254 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2077,(R Z7128 u94 94),Z2077,Z2077⟩,(R u90 Z2976 90)⟩,⟨⟨Z455,(R (R Z4300 u56 56) u120 120),Z455,Z455⟩,⟨(R u90 Z1454 90),(R (R Z5503 u56 56) u120 120),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2251 43),(R Z7513 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z724,Z4739,Z724,Z724⟩,⟨(R u16 Z1635 16),(R (R Z5863 u56 56) u120 120),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R Z2483 u80 80),(R Z7777 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1065 u23 23),Z4965,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1944,(R Z6933 u70 70),Z1944,Z1944⟩,Z2681⟩,⟨⟨Z270,Z3984,Z270,Z270⟩,⟨(R u90 Z1343 90),Z5276,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7253,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u78 Z503 78),Z4504,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1513 u94 94),(R (R Z5698 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),Z7583,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u16 Z786 16),Z4783,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1745,(R Z6416 u94 94),Z1745,Z1745⟩,⟨(R u113 Z2512 113),(R Z7793 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨Z1990,(R (R Z6962 u70 70) u94 94),Z1990,Z1990⟩,(R Z2757 u56 56)⟩,⟨⟨(R u87 Z332 87),Z4064,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1394,(R (R Z5309 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2205,Z7420,Z2205,Z2205⟩,Z3074⟩,⟨⟨Z568,Z4584,Z568,Z568⟩,⟨Z1576,Z5769,Z1576,Z1576⟩,⟨(R u109 Z2328 109),Z7618,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3265⟩,⟨⟨(R Z905 u26 26),Z4854,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1818 107),(R (R Z6722 u70 70) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2531 49),Z3465⟩⟩,⟨⟨⟨Z167,Z3813,Z167,Z167⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5049,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2046,(R (R Z7004 u70 70) u94 94),Z2046,Z2046⟩,(R u87 Z2828 87)⟩,⟨⟨Z357,Z4214,Z357,Z357⟩,⟨Z1432,Z5446,Z1432,Z1432⟩,⟨(R u107 Z2235 107),(R Z7460 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3100⟩,⟨⟨Z618,(R (R Z4696 u56 56) u120 120),Z618,Z618⟩,⟨(R u87 Z1607 87),(R (R Z5812 u56 56) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7737 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3302⟩,⟨⟨Z971,(R (R Z4890 u56 56) u120 120),Z971,Z971⟩,⟨Z1859,(R Z6797 u94 94),Z1859,Z1859⟩,(R u49 Z2588 49),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z4944,Z1025,Z1025⟩,⟨Z1889,(R Z6855 u94 94),Z1889,Z1889⟩,Z2663⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1279 u26 26),Z5259,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2084,(R Z7140 u94 94),Z2084,Z2084⟩,(R u90 Z2985 90)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4354 u56 56) u120 120),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1458,Z5507,Z1458,Z1458⟩,⟨(R u107 Z2271 107),(R Z7531 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3169⟩,⟨⟨(R u16 Z732 16),Z4746,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u88 Z1656 88),(R (R Z5870 u56 56) u120 120),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2490 49),(R Z7781 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1071 87),Z5003,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1955,(R Z6938 u70 70),Z1955,Z1955⟩,(R u113 Z2708 113)⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,⟨(R u90 Z1353 90),(R (R Z5288 u56 56) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(R Z7261 u94 94),Z2155,Z2155⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z522 43),Z4536,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1517 u94 94),(R (R Z5713 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2313 109),(R Z7597 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨(R u16 Z796 16),Z4798,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1756,(R Z6578 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z7801,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1125 88),Z5028,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1994 u70 70),(R Z6966 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2777⟩,⟨⟨(R u87 Z336 87),Z4092,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1408,Z5372,Z1408,Z1408⟩,⟨(R u43 Z2216 43),Z7439,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3078⟩,⟨⟨(R u16 Z582 16),Z4632,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1584,Z5778,Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R Z7699 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3271⟩,⟨⟨(R u90 Z920 90),Z4860,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1830 107),(R Z6727 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2551 113),Z3495⟩⟩,⟨⟨⟨Z176,Z3821,Z176,Z176⟩,⟨(R u87 Z1200 87),Z5197,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2050,(R Z7012 u70 70),Z2050,Z2050⟩,(R Z2834 u120 120)⟩,⟨⟨(R u16 Z364 16),Z4232,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u90 Z1440 90),(R (R Z5460 u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2239 107),Z7467,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3104⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4710 u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1612 87),(R (R Z5832 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7752,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3311 u120 120)⟩,⟨⟨Z991,(R (R Z4898 u56 56) u120 120),Z991,Z991⟩,⟨Z1869,Z6810,Z1869,Z1869⟩,(R u113 Z2605 113),Z3557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25929 ok25929)
