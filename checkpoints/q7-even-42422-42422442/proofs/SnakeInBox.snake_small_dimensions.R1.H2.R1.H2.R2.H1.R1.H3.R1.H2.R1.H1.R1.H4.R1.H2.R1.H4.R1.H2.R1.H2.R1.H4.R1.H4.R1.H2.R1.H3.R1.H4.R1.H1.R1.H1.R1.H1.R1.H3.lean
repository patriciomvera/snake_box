import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s35958 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 70927023743041) (lf 747687700647411724) (lf 90117)) (node (lf 101716168335525) (lf 1080963977066709046) (lf 1071984262045827120) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 8265069173412979130398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 15033401440) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3473719) (lf 1153055653616320524) (lf 13624270987)) (node (lf 1433647) (lf 6862900447727854010392) (lf 8707908152260916215888) (lf 1433647)) (node (lf 15772278987) (lf 8265096200508301541416) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 900825486644019264) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2080563219) (lf 3211631) (lf 9445831925420820168724) (lf 2080563219)) (node (lf 34638307680295) (lf 7379535382582227583000) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965257) (lf 1008900882584829996) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 1080987064193646688) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6510092319) (lf 1008913529518686238) (lf 8781496947082539794470) (lf 6510092319)) (node (lf 35738356244535) (lf 7527046288075924013086) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 1080959576134516782) (lf 15101272277) (lf 15101272277)) (node (lf 70926621139001) (lf 9002650693891923230728) (lf 70926621139001) (lf 70926621139001)))) (node (node (node (lf 1597579) (lf 141303419248833) (lf 1062940778772611084) (lf 1597579)) (node (lf 1400875) (lf 927848738507571264) (lf 7674692312553558081592) (lf 1400875)) (node (lf 117111747289221) (lf 86869741076510) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 864791192066850870) (lf 7852597349) (lf 7852597349))) (node (node (lf 113811198697607) (lf 3293509) (lf 828740400520232974) (lf 113811198697607)) (node (lf 34637770711055) (lf 7600815246673852039192) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 105564659515436) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 9371900858127027437632) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825410069) (lf 3473785) (lf 801730896981262372) (lf 3825410069)) (node (lf 35737953558569) (lf 9371810764144247308312) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080987069898653896) (lf 131953073193006) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926083956785) (lf 116008006582286) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10773348923200854310916) (lf 107213927448620) (lf 7010591503803715354666) (lf 10773348923200854310916)) (node (lf 69823216672815) (lf 102265185058846) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827037) (lf 139650191573046) (lf 1827037) (lf 1827037)) (node (lf 8389615675) (lf 7010528434717234380808) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 127550328537100) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 954875282128011340) (lf 9445831945212029468728) (lf 8633913991695749628042)) (node (lf 1646665) (lf 109962437656616) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1080963974449463350) (lf 16443547845) (lf 16443547845))) (node (node (lf 5436219407) (lf 3539279) (lf 9445561706144642564110) (lf 5436219407)) (node (lf 855780147877691534) (lf 6862972505321892069400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858300615) (lf 819749698234925100) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080994218402152652) (lf 8855365006862502707272) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3959676955) (lf 3473791) (lf 9445561718239270469668) (lf 3959676955)) (node (lf 101717040758936) (lf 927825094444171288) (lf 101717040758936) (lf 101717040758936)) (node (lf 9003002017000365523092) (lf 837765196524503086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837136) (lf 1098994318964588586) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 127005338443943) (lf 13087752250) (lf 9445831937515448074282) (lf 127005338443943)) (node (lf 140200551866551) (lf 819742001653530654) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 131954281152576) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672121417788) (lf 9445561702846107680776) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4899151881) (lf 3326245) (lf 1071960072789655564) (lf 4899151881)) (node (lf 59927477755949) (lf 1080987068958376032) (lf 9445795918614033694780) (lf 59927477755949)) (node (lf 128107668971721) (lf 7379562412976084877352) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 8855392020763685584954) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3408225) (lf 6272631656766815633428) (lf 1220629)) (node (lf 4362477613) (lf 116558433779736) (lf 4362477613) (lf 4362477613)) (node (lf 62127843434573) (lf 9371846803936382615596) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 1080976069077368908) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14765490324) (lf 927848735823216664) (lf 6936741474914936373286) (lf 14765490324)) (node (lf 7010609527555859234970) (lf 1143997876692549656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023647) (lf 8855355985369596788782) (lf 2023647) (lf 2023647)) (node (lf 16443654372) (lf 1098994320709419076) (lf 16443654372) (lf 16443654372))) (node (node (lf 26940786663433) (lf 16107462768) (lf 1062952873400696880) (lf 26940786663433)) (node (lf 4362592317) (lf 864777998195752990) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 13691191372) (lf 1827023) (lf 1827023)) (node (lf 140204578889919) (lf 8781695088973470040072) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590849) (lf 828752495148040204) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 878307492936286266) (lf 1099008059235991600) (lf 128105521160359)) (node (lf 140750441906360) (lf 8265096195010743402526) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 139654083887216) (lf 1990887) (lf 1990887))) (node (node (lf 5167489035) (lf 3359035) (lf 6936714440123032567822) (lf 5167489035)) (node (lf 61026184060971) (lf 7600770210677578252312) (lf 9445795942803289505896) (lf 61026184060971)) (node (lf 1679437) (lf 9371954888128416448552) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 8265060184905422045248) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10671562903) (lf 3375473) (lf 7674593222366639472676) (lf 10671562903)) (node (lf 105015777091751) (lf 8264979098121896673304) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595533) (lf 9372026947921477763116) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202605) (lf 1144037459111149664) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 794689) (lf 107212987924510) (lf 9445795906519405789222) (lf 794689)) (node (lf 35738356211743) (lf 774706005379743774) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 1144009971320422446) (lf 15101272217) (lf 15101272217)) (node (lf 66528306077785) (lf 6125057697579801018376) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1409359877) (lf 141303352131776) (lf 828755793682972684) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 107215269593152) (lf 9002857885863061717048) (lf 90068884532266470469812234)) (node (lf 8412634141899923931268) (lf 774711502937882664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 8265060179407863906358) (lf 7315693637) (lf 7315693637))) (node (node (lf 927837190347636870) (lf 3424585) (lf 936826793187737614) (lf 927837190347636870)) (node (lf 91277957943850287122169870) (lf 6715389545532692463640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 116559775957036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 9371954901322555981888) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 101715094462613) (lf 3219847) (lf 882795691481890852) (lf 101715094462613)) (node (lf 66524279136281) (lf 8855337958876459368472) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990867) (lf 6863008546213539004462) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 1004396186398179364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1026915284316102818) (lf 878307492130979886) (lf 8707709972986590625834) (lf 1026915284316102818)) (node (lf 106115691405495) (lf 113260301500446) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810587) (lf 113262180548666) (lf 1810587) (lf 1810587)) (node (lf 17114816699) (lf 855758700152225800) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 140746078683148) (lf 9597689991)) (node (lf 26941055131661) (lf 112163273244748) (lf 8781505966376422457404) (lf 26941055131661)) (node (lf 57729259970569) (lf 131952670539816) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7527136375461634375738) (lf 1892455) (lf 1892455))) (node (node (lf 401421) (lf 3473749) (lf 8707709957593427836942) (lf 401421)) (node (lf 1071961176664227982) (lf 7822203197156533583896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 7527109346167288709164) (lf 114912858267791) (lf 114912858267791)) (node (lf 1067481769849749676) (lf 1008916275747618888) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1532059) (lf 878288798956634136) (lf 8707709969688055742500) (lf 1532059)) (node (lf 34638710399019) (lf 954846691940007960) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 8265006131814288850990) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 116011093688368) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005338427527) (lf 13087801408) (lf 855785088431358000) (lf 127005338427527)) (node (lf 105015642808479) (lf 7527109338470707314718) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369933) (lf 112163608428616) (lf 8389369933) (lf 8389369933)) (node (lf 70927023726655) (lf 8560136001704948105224) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 92919001325701) (lf 3326247) (lf 1098982770468175884) (lf 92919001325701)) (node (lf 59926403915789) (lf 131954482544752) (lf 9002893917958615629886) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 864783495485456424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 1008908579166224442) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1243039678052057092) (lf 3514795) (lf 6789167512429386874900) (lf 1243039678052057092)) (node (lf 7583834161) (lf 10201563160) (lf 7583834161) (lf 7583834161)) (node (lf 5436465225) (lf 918828890037256236) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058031) (lf 9371900865823608832078) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86441664369572064459407374) (lf 107212585238552) (lf 882796790993518630) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 7379454321087469649950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 7822347324439237607470) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443539668) (lf 639585914816921608) (lf 16443539668) (lf 16443539668))) (node (node (lf 57727112241161) (lf 1335420) (lf 882809985133166640) (lf 57727112241161)) (node (lf 4362575929) (lf 7822320294045380313118) (lf 4362575929) (lf 4362575929)) (node (lf 8657838161) (lf 123159127523406) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099197104318) (lf 9445795890026731372552) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 70926621089889) (lf 1044925280483049484) (lf 1335429)) (node (lf 128104447385737) (lf 1008913531397734458) (lf 1153055653616320560) (lf 128104447385737)) (node (lf 1663171) (lf 9371900839435329765406) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 7084387493895012302902) (lf 1925315) (lf 1925315))) (node (node (lf 3154370575) (lf 3277119) (lf 6936723447322287325198) (lf 3154370575)) (node (lf 34637904994319) (lf 711652312061558808) (lf 9445804952201567518828) (lf 34637904994319)) (node (lf 44535388872717) (lf 92367299215400) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 9371864829330008408128) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159251) (lf 3482023) (lf 765702099828031524) (lf 12282159251)) (node (lf 135802505322663) (lf 9371783742546483036184) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556937) (lf 100067235512366) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 139646433460344) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 417827) (lf 1008913530189774888) (lf 846770192460939306) (lf 417827)) (node (lf 69823350956063) (lf 6715398556030482104350) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 109963377180726) (lf 1007709) (lf 1007709)) (node (lf 113643749955258445950943320) (lf 8707601867903835865096) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1098971775351734284) (lf 2483200005)) (node (lf 102815948431499) (lf 927851487487967304) (lf 8560172056890246201400) (lf 102815948431499)) (node (lf 5302198343) (lf 7600842277067709333544) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 927841587118587958) (lf 6778560549) (lf 6778560549))) (node (node (lf 122893) (lf 3391821) (lf 1098956382188994574) (lf 122893)) (node (lf 131403384971431) (lf 7600833261072361553944) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464516) (lf 11543740460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016382146554406048989228) (lf 105561438748736) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007049) (lf 3441021) (lf 1071946878650023972) (lf 119309428007049)) (node (lf 11511056563710617518104) (lf 8855355973274968883224) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 102762974726248130400632900) (lf 7822239238048180518958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 116009885630506) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1368103) (lf 1008913530592428078) (lf 7231979454286396899370) (lf 1368103)) (node (lf 106115691372719) (lf 10604183582) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056403) (lf 12483231802) (lf 2056403) (lf 2056403)) (node (lf 70926889558125) (lf 1071931485487235080) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 1062950674377408524) (lf 10134610055)) (node (lf 59926403964965) (lf 1080977173353726030) (lf 8560226102284798001212) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 7084369471799921393704) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 9371810782835944980538) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219401) (lf 3408215) (lf 9002947934765865107470) (lf 5436219401)) (node (lf 62125695688749) (lf 783709906368053272) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405532684431) (lf 837764097012875308) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574767) (lf 109959485259848) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12550627467) (lf 10939990040) (lf 8707908128071660404772) (lf 12550627467)) (node (lf 105016045559979) (lf 1008889887468552216) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777875) (lf 7600959373956556062766) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 130856044576816) (lf 16846315699) (lf 16846315699))) (node (node (lf 8486322021408760414342) (lf 13691805772) (lf 1062950674377408560) (lf 8486322021408760414342)) (node (lf 7084410014100092207262) (lf 837756400431480862) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832804045) (lf 131954818023496) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 9445579717244617195528) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 756688309476966532) (lf 3326251) (lf 1062963868517138444) (lf 756688309476966532)) (node (lf 130304812884139) (lf 13087244408) (lf 9003074061943710777406) (lf 130304812884139)) (node (lf 8560262142083443769480) (lf 8855337967672552390696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 9372026955618059157562) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268876933) (lf 3178857) (lf 1098959680723877908) (lf 10268876933)) (node (lf 837769598262853778) (lf 7527091320773662916632) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750395977) (lf 8855364991469339918380) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1144027563506499662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552459918) (lf 878296495940796446) (lf 1098969576328527910) (lf 999903581552459918)) (node (lf 68723839311917) (lf 756691606870229022) (lf 68723839311917) (lf 68723839311917)) (node (lf 8120901717) (lf 8855392014166615818286) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 846751500762972168) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338833158153) (lf 878304194132918326) (lf 1098982770468175920) (lf 31338833158153)) (node (lf 8657575993) (lf 900806795214782494) (lf 8657575993) (lf 8657575993)) (node (lf 9445746397716005191888) (lf 139651802185806) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023841401) (lf 846754799297871884) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335431) (lf 116061638510497148122693696) (lf 1153011673150554124) (lf 1335431)) (node (lf 1044928033423917192) (lf 900825489529700416) (lf 9445795913116475555890) (lf 1044928033423917192)) (node (lf 97926681115943859833552900) (lf 9371954882630858309662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 9371783759039157452854) (lf 1597603) (lf 1597603))) (node (node (lf 96217938911371) (lf 3522881) (lf 6936741461720796839950) (lf 96217938911371)) (node (lf 61026049810471) (lf 92369177608216) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 6862972516317008347180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 927847084676726848) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 3375481) (lf 7010528450110397169700) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7822284261949826400280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 112161863598126) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084186193) (lf 122606955347980) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1466531) (lf 11544059948) (lf 1062942977795948586) (lf 1466531)) (node (lf 34638576082975) (lf 8264925058224903012382) (lf 34638576082975) (lf 34638576082975)) (node (lf 679963) (lf 123157516910646) (lf 679963) (lf 679963)) (node (lf 113643749955258445145505848) (lf 8560036922513145774088) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 103358119936012) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 109964249989192) (lf 8781713129760258621496) (lf 6862972516324592599178)) (node (lf 13490512007) (lf 9371729708147047514152) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 8855446061760190873654) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288457225) (lf 3408207) (lf 6936804512115580141582) (lf 3288457225)) (node (lf 105015105872015) (lf 774702707113295896) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 7527091331768779194412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 8265060189303468556360) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969822186296669536392) (lf 3359103) (lf 7674674287159932289060) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 7822347312344609701912) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704470204565) (lf 7084387489496965791790) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 950363986388828202) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88859811084653856798556166) (lf 1144021519413788718) (lf 9445588743135569625130) (lf 88859811084653856798556166)) (node (lf 140200686117039) (lf 7084369466302363254814) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056347) (lf 112163071557696) (lf 2056347) (lf 2056347)) (node (lf 68727329366077) (lf 7010591485112017682440) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 882808885621522444) (lf 13356032135)) (node (lf 33538393350181) (lf 1080980471888609364) (lf 9003056046445689634876) (lf 33538393350181)) (node (lf 128106595147913) (lf 819747499480105000) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 918836586618650682) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3359067) (lf 8781713106670514438158) (lf 12013707411)) (node (lf 4362477615) (lf 105563317338136) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092016033906830) (lf 7822320301741961707564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834670) (lf 1008918474770874444) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14765211796) (lf 864780748853870616) (lf 9445795905419894161444) (lf 14765211796)) (node (lf 138001394393259) (lf 1080947481775046680) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777815) (lf 900815591307804718) (lf 1777815) (lf 1777815)) (node (lf 68727329415253) (lf 1044951124375568440) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31338833174565) (lf 14228676692) (lf 855787287454646320) (lf 31338833174565)) (node (lf 9371810785588483047582) (lf 7600923336363444011038) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778319) (lf 113263388508236) (lf 778319) (lf 778319)) (node (lf 141304358985919) (lf 9002893888271801679880) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 900812294652502148) (lf 3162419) (lf 1071986461069115404) (lf 900812294652502148)) (node (lf 129753983303844) (lf 6346391613663047041048) (lf 8707908145663846449220) (lf 129753983303844)) (node (lf 7181295691) (lf 8855355982071061905448) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 7527172407557188288576) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954846693886673028) (lf 3178861) (lf 8707800032884510294036) (lf 954846693886673028)) (node (lf 1499191) (lf 819738703118647320) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 8855392013067104190508) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017742) (lf 9372026969911710318676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4362330137) (lf 878301993499017246) (lf 7010609516003201613862) (lf 4362330137)) (node (lf 12685107373) (lf 94568603549726) (lf 12685107373) (lf 12685107373)) (node (lf 6510288921) (lf 8855446057362144362542) (lf 6510288921) (lf 6510288921)) (node (lf 17114783927) (lf 6272532570977943535624) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728186064937) (lf 900827140072210486) (lf 1153029265336860720) (lf 57728186064937)) (node (lf 141300197744829) (lf 918821193455861790) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564909264) (lf 14228095060) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023808625) (lf 765693303332175884) (lf 70927023808625) (lf 70927023808625)))))) (node (node (node (node (node (lf 155653) (lf 70927023611969) (lf 765702099425329164) (lf 155653)) (node (lf 92919941079177) (lf 1080971125167358006) (lf 1099005860212703280) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 927828392710619166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 139653010145376) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3506487) (lf 666610813397794830) (lf 11476885643)) (node (lf 26941189349415) (lf 7084261376612771282968) (lf 9003074071839315427408) (lf 26941189349415)) (node (lf 13893197963) (lf 8855446054063609479208) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 900825486912454720) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2080563207) (lf 3260783) (lf 747687701318516772) (lf 2080563207)) (node (lf 93696104730989123407855638) (lf 7527109335172172431384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7584096337) (lf 1008900882853265452) (lf 7584096337) (lf 7584096337)) (node (lf 9372022478413690945710) (lf 9372026976508780085344) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 532505) (lf 1080971123556745246) (lf 9002857875967457067046) (lf 532505)) (node (lf 35738356244527) (lf 7600833264370896437278) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564368585) (lf 1080959576402952238) (lf 14564368585) (lf 14564368585)) (node (lf 70926621122665) (lf 9445372551661757775880) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1597587) (lf 141304291786976) (lf 1153012772662198284) (lf 1597587)) (node (lf 32438747504683) (lf 954870336271843392) (lf 8560136028093227171896) (lf 32438747504683)) (node (lf 125907840311429) (lf 1144001175227400222) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 864791192335286326) (lf 7047258181) (lf 7047258181))) (node (node (lf 113811198828687) (lf 3342661) (lf 846754799298150414) (lf 113811198828687)) (node (lf 61027123585063) (lf 8264898033328603856920) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323595) (lf 109962706092076) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 8855446067257749012544) (lf 16846250155) (lf 16846250155))) (node (node (lf 3825410057) (lf 3506553) (lf 828752495148138532) (lf 3825410057)) (node (lf 35737953558553) (lf 7600959361861928157208) (lf 35737953558553) (lf 35737953558553)) (node (lf 696403) (lf 11677925422) (lf 696403) (lf 696403)) (node (lf 111225898279995991998988336) (lf 950362884998135822) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 95119098552453) (lf 1144008874291871788) (lf 8707691958588081111082) (lf 95119098552453)) (node (lf 69823216672799) (lf 105563719991326) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 105565599039546) (lf 1810643) (lf 1810643)) (node (lf 8523833403) (lf 801715503818473480) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 882795696851320965) (lf 3424537) (lf 129749620228108) (lf 882795696851320965)) (node (lf 1417261) (lf 954875284275494988) (lf 7231979464182001549372) (lf 1417261)) (node (lf 57729259987013) (lf 113260972589096) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 9372026953419035902006) (lf 16443547813) (lf 16443547813))) (node (node (lf 106505) (lf 3375445) (lf 7231970431693979353102) (lf 106505)) (node (lf 1071961176664260774) (lf 7084333434206809341976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967755) (lf 819749698503360556) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994218402152620) (lf 8265096218100487585864) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1302683) (lf 3506559) (lf 7231970443788607258660) (lf 1302683)) (node (lf 105565532782744) (lf 9371873814539030609944) (lf 105565532782744) (lf 105565532782744)) (node (lf 729171) (lf 9371783754641110941742) (lf 729171) (lf 729171)) (node (lf 1153054011731804368) (lf 1153037514493132842) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 100616656707719) (lf 12885426211) (lf 882803388063301680) (lf 100616656707719)) (node (lf 105015911243935) (lf 819742001921966110) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389402717) (lf 12885884992) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 7010609499510527197192) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4899282953) (lf 3162407) (lf 1098981670956531724) (lf 4899282953)) (node (lf 59926672416781) (lf 123158389522528) (lf 9003083068043453907004) (lf 59926672416781)) (node (lf 119311039013001) (lf 7600923341861002149928) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 954865383637680186) (lf 1908841) (lf 1908841))) (node (node (lf 1243006692703223812) (lf 3440993) (lf 738671705970737172) (lf 1243006692703223812)) (node (lf 7583703085) (lf 123155503644696) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 7600977387255553949740) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090799) (lf 112158508515404) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302559) (lf 954870333587488792) (lf 828753594659766310) (lf 1302559)) (node (lf 9224227824150620029098) (lf 6420223629252828135454) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023623) (lf 918829989548884014) (lf 2023623) (lf 2023623)) (node (lf 16443654356) (lf 1099008059235991635) (lf 16443654356) (lf 16443654356))) (node (node (lf 57727649128487) (lf 16107724912) (lf 1071960072789655600) (lf 57727649128487)) (node (lf 4362592313) (lf 9371810767442782191646) (lf 4362592313) (lf 4362592313)) (node (lf 2089183) (lf 13691224140) (lf 2089183) (lf 2089183)) (node (lf 140204578824383) (lf 9003056017858387312648) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1106053) (lf 70926889525345) (lf 846766893925957644) (lf 1106053)) (node (lf 128104447402121) (lf 900827140340645946) (lf 1153051255569743920) (lf 128104447402121)) (node (lf 565315) (lf 8855392005370522796062) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1015928) (lf 1892547) (lf 1892547))) (node (node (lf 5167489029) (lf 3391803) (lf 8707601871202370748430) (lf 5167489029)) (node (lf 34637904994343) (lf 7822131139562495524888) (lf 9003083092232709718120) (lf 34637904994343)) (node (lf 59928551710789) (lf 1080956277599633448) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992018976014504) (lf 8855355995265201438784) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10268893319) (lf 3408241) (lf 8560036937906308562980) (lf 10268893319)) (node (lf 101717107859607) (lf 8855274908481676066840) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573321) (lf 94566322470956) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 131949717815408) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 303139) (lf 1144021518340046878) (lf 9445831935316424818726) (lf 303139)) (node (lf 69823350956087) (lf 774706005648179230) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564270233) (lf 1144009971320455214) (lf 14564270233) (lf 14564270233)) (node (lf 66528306077753) (lf 738665108900970504) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 846770192460890124) (lf 2483101701)) (node (lf 102816082665643) (lf 107215269625920) (lf 9445579743632896262200) (lf 102816082665643)) (node (lf 8412670170696942895236) (lf 6715398561528040243240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 918834387863830582) (lf 7315693605) (lf 7315693605))) (node (node (lf 927837191354310794) (lf 3457353) (lf 1044913185855242254) (lf 927837191354310794)) (node (lf 91277957943850287122137102) (lf 6862963498122637312024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989769924) (lf 123156845821996) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930605) (lf 1080969471739166784) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715094462601) (lf 3375485) (lf 936838887815643172) (lf 101715094462601)) (node (lf 66524816023593) (lf 900803496411463704) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728659) (lf 7084369475098456277038) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 1044951123033391140) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8412490009117514285188) (lf 900827139535339566) (lf 8781496949281563050026) (lf 8412490009117514285188)) (node (lf 106115691405487) (lf 116558836432926) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827019) (lf 116560715481146) (lf 1827019) (lf 1827019)) (node (lf 16846315707) (lf 936823494652854280) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 1071954575231434764) (lf 10134560903)) (node (lf 59926672416811) (lf 112163273277516) (lf 9002866895261339729980) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 11275272232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 7600923351756606799930) (lf 7449944167) (lf 7449944167))) (node (node (lf 663565) (lf 3490133) (lf 8781496933888400261134) (lf 663565)) (node (lf 26941189365801) (lf 8264925054926368129048) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967695) (lf 7600896322462261133356) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994217999302828) (lf 1008916276016054344) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671579283) (lf 774708756306296856) (lf 9002857874867945439268) (lf 10671579283)) (node (lf 33539064487979) (lf 954846692208443416) (lf 33539064487979) (lf 33539064487979)) (node (lf 974919) (lf 8855301942174068244526) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 122608163455024) (lf 16846332147) (lf 16846332147))) (node (node (lf 6715398561535624495238) (lf 13423108168) (lf 882806686598234160) (lf 6715398561535624495238)) (node (lf 140200551833775) (lf 7822257243650597011486) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305045) (lf 113263120072776) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186634747998) (lf 8707709954294892953608) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110511187370117) (lf 3457321) (lf 1153025966801928204) (lf 110511187370117)) (node (lf 59927477723149) (lf 131954482577520) (lf 8560226103384309628990) (lf 59927477723149)) (node (lf 7969930299079227113608) (lf 864783495753891880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 1008908579434659898) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243039678253408260) (lf 3162467) (lf 7010528441314304147476) (lf 1243039678253408260)) (node (lf 91882494649641645491191848) (lf 139648178307096) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192783) (lf 918828890305691692) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 1008919574282502222) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 105014032031887) (lf 107212585271320) (lf 936839987327270950) (lf 105014032031887)) (node (lf 1548349) (lf 7527028273677414498334) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 927837188803641390) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 738665108095467528) (lf 2023543) (lf 2023543))) (node (node (lf 31339370061861) (lf 1597564) (lf 1044939574134423600) (lf 31339370061861)) (node (lf 4362575921) (lf 8265042151815214858270) (lf 4362575921) (lf 4362575921)) (node (lf 106390194929471084095537232) (lf 131955220676686) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881518900173848766) (lf 9445831918823750402056) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597573) (lf 70926621089857) (lf 1062939679260966924) (lf 1597573)) (node (lf 128105521160329) (lf 1080971125435793466) (lf 8707709977384637136946) (lf 128105521160329)) (node (lf 1613893) (lf 8855446048566051340318) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 7822257256844736544822) (lf 1925283) (lf 1925283))) (node (node (lf 5301854223) (lf 3350935) (lf 8781397854696597929998) (lf 5301854223)) (node (lf 61026184060943) (lf 711652312329994264) (lf 9445831973799331790956) (lf 61026184060943)) (node (lf 59928820162573) (lf 1144006672785539112) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 7822347334334842257472) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671546503) (lf 3506545) (lf 6567806592340562624548) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 7379562404179991855128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 102266258800686) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202545) (lf 950352988990685192) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1351843) (lf 1080971124227833896) (lf 855777391849898026) (lf 1351843)) (node (lf 34638576148527) (lf 7084333437505344225310) (lf 34638576148527) (lf 34638576148527)) (node (lf 761883) (lf 112162400469046) (lf 761883) (lf 761883)) (node (lf 113643749955258445950943288) (lf 747672308155727880) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 1153014971685486604) (lf 4630683653)) (node (lf 129205167038635) (lf 954873085252239432) (lf 8707746009480191049784) (lf 129205167038635)) (node (lf 6912860231) (lf 8264925063722461151272) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 8265096208204882935862) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288457229) (lf 3457357) (lf 1152999578522746894) (lf 3288457229)) (node (lf 105015105904783) (lf 7822194189957278826520) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815684) (lf 139649520484396) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057873101) (lf 1144019866925072448) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 828746454143238280) (lf 3473789) (lf 1098968476816900132) (lf 828746454143238280)) (node (lf 11511308769138242404392) (lf 918817894920978456) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 102762089264516544363790356) (lf 819750797746552878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363537) (lf 122606955397162) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30239724216359) (lf 1080971124630487086) (lf 8560145027595900534826) (lf 30239724216359)) (node (lf 106115691372703) (lf 10604216350) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728667) (lf 12483264570) (lf 1728667) (lf 1728667)) (node (lf 70926889558077) (lf 1098953083654111240) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 1071957873766367244) (lf 11208351879)) (node (lf 33538124898317) (lf 113262784872526) (lf 8707800054874742849596) (lf 33538124898317)) (node (lf 110514274869385) (lf 7600878305864728363048) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 7600959380553625829434) (lf 16577798375) (lf 16577798375))) (node (node (lf 663601) (lf 3424599) (lf 8707908115977032499214) (lf 663601)) (node (lf 35737416622121) (lf 9371729699350954491928) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 9371783753541599313964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 1144024264971616328) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12684845205) (lf 13087473688) (lf 9003056033251550101540) (lf 12684845205)) (node (lf 138001528627387) (lf 1008889887736987672) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827033) (lf 7822320302841473335342) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 134154579509296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8486322024707295297670) (lf 13825761358) (lf 1071957873766367280) (lf 8486322024707295297670)) (node (lf 9371810785588751548590) (lf 9371783745845017919518) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1810645) (lf 13422755912) (lf 1810645) (lf 1810645)) (node (lf 115457101795695841518534718) (lf 8707718961494147710984) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 900803497552822404) (lf 3457327) (lf 1062977062656868364) (lf 900803497552822404)) (node (lf 130304812884133) (lf 139651063988344) (lf 9445795919713545322558) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 900812292772921384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 102262903865402) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295441557) (lf 3211625) (lf 1153002877057630228) (lf 14295441557)) (node (lf 1089971177395601554) (lf 7600878297068635340824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 927836089292013612) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 1008922872817385556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999903581552427150) (lf 878297595452440606) (lf 1153012772662280230) (lf 999903581552427150)) (node (lf 1423205656265465900) (lf 756691607138664478) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 5973385241) (lf 954858786567913518) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 855758700151930888) (lf 17114783987) (lf 17114783987))) (node (node (lf 57728185999397) (lf 864791188308672547) (lf 1153025966801928240) (lf 57728185999397)) (node (lf 8657575985) (lf 9371846796239801221150) (lf 8657575985) (lf 8657575985)) (node (lf 1013431976714764496) (lf 123159530176596) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70927023841393) (lf 936826793187459084) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1597575) (lf 141304358904033) (lf 91262686642188) (lf 1597575)) (node (lf 8560118005452542083208) (lf 900827140743299136) (lf 9445831941913494585394) (lf 8560118005452542083208)) (node (lf 117111747322053) (lf 1080950780041494558) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 7379562420672666271798) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 3547567) (lf 8560054940210190172174) (lf 113810124955787)) (node (lf 34637770743823) (lf 6715371531134182948888) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344237589254090412032012) (lf 7600842279266732589100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 9371873836529263165504) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 3408249) (lf 8707628904894762926116) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 8855301930079440338968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080978823360118984) (lf 113261375242286) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084186161) (lf 14160363532) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1351717) (lf 918841537910636588) (lf 1098971775351783466) (lf 1351717)) (node (lf 69823216705583) (lf 783713204634501150) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007691) (lf 131953610063926) (lf 1007691) (lf 1007691)) (node (lf 113643749955257345633878072) (lf 765686706665242632) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 104457765781516) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 109964250021960) (lf 9003074058645175894072) (lf 8633913991695816810658)) (node (lf 15503843527) (lf 100066832859176) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 1008906380142968886) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435940873) (lf 3440975) (lf 7674674275065304383502) (lf 5435940873)) (node (lf 131404458746023) (lf 9371720692151699734552) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 7600878308063751618604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 8855355999663247949896) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 972878684850667656) (lf 3383707) (lf 8560118002699601379364) (lf 972878684850667656)) (node (lf 106115288604825) (lf 8265069170114444247064) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406084) (lf 7600896323561772761134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 950367284923760682) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88859811120682653817520134) (lf 12215148598) (lf 9445615764733333897258) (lf 88859811120682653817520134)) (node (lf 140200686117023) (lf 7527091324072197799966) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956932425629850) (lf 113262583201856) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419804) (lf 8560117987306438590472) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 936852081955274764) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 116561319755860) (lf 9445777904215524180028) (lf 26941055082509)) (node (lf 128107132035269) (lf 9371765736944066543656) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 918836586887086138) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3391835) (lf 9003074035555431710734) (lf 12013723795)) (node (lf 7583703087) (lf 109961363914776) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 8855337969871575646252) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 1008918475039309900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120958896783508) (lf 878307490654584856) (lf 9445804912619148918820) (lf 120958896783508)) (node (lf 105015911276715) (lf 9372026936926361485336) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 9371846805035894243374) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 1062950674377629752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 22542605918217) (lf 15033172003) (lf 882808885621522480) (lf 22542605918217)) (node (lf 9371806279240076607646) (lf 7822284265248361283614) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1040479) (lf 116561923440716) (lf 1040479) (lf 1040479)) (node (lf 141304358953199) (lf 9445615746041636225032) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2885787659) (lf 3227955) (lf 1099008059235991564) (lf 2885787659)) (node (lf 129754989961386) (lf 6420178589958019465240) (lf 9003056050843736145988) (lf 129754989961386)) (node (lf 13893214411) (lf 918826691014000680) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388457) (lf 7600959383852160712768) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237015) (lf 3195245) (lf 8707908119275567382548) (lf 1237015)) (node (lf 34638441930803) (lf 819738703387082776) (lf 34638441930803) (lf 34638441930803)) (node (lf 7583965261) (lf 954857687056285740) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017710) (lf 116556555026516) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6509813785) (lf 900827138461597726) (lf 7231970444888118886438) (lf 6509813785)) (node (lf 12953559213) (lf 6715389548831227346974) (lf 12953559213) (lf 12953559213)) (node (lf 8120901705) (lf 1008901982096457774) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 639585917098639368) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727649128457) (lf 918841538581725238) (lf 1062963868517138480) (lf 57727649128457)) (node (lf 141300197744825) (lf 918821193724297246) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 139652204838996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023808609) (lf 81367081844748) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 90119) (lf 70926889590897) (lf 90163174998028) (lf 90119)) (node (lf 128104447402149) (lf 107214598537270) (lf 1153049056546455600) (lf 128104447402149)) (node (lf 140750441922748) (lf 927828392979054622) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 16107110512) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3178809) (lf 6936642382528994508814) (lf 13624500363)) (node (lf 34637904994347) (lf 7379409281792660979736) (lf 9445831958406169002064) (lf 34637904994347)) (node (lf 15772246155) (lf 1008898683561574440) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 9371846814931498893376) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3691241495) (lf 3285391) (lf 6789149506826970382372) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 7600896311467144855576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858317001) (lf 1080958476622889004) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 123153624793184) (lf 1974385) (lf 1974385))) (node (node (lf 794649) (lf 107212987891742) (lf 8707908129171172032550) (lf 794649)) (node (lf 35738356244511) (lf 7822194193255813709854) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 9372026949020989390894) (lf 14564368537) (lf 14564368537)) (node (lf 70926621122649) (lf 6272559592575707807752) (lf 70926621122649) (lf 70926621122649)))) (node (node (node (lf 7158066364012550996100) (lf 141304291786944) (lf 93461709930508) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 1008913531800387648) (lf 8707709980683172020280) (lf 90068884532267570048622626)) (node (lf 8412670172896167502018) (lf 1144001175227432990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 9371810780636921724982) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3375433) (lf 855761998687109134) (lf 783713206178758790)) (node (lf 61026049777679) (lf 756688308335345688) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 112161729380396) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 1008911877701107776) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252196339615170568) (lf 3539321) (lf 846766893926055972) (lf 84628054252196339615170568)) (node (lf 66524816023607) (lf 7822320290746845429784) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 11677958190) (lf 1745107) (lf 1745107)) (node (lf 111225898279995991730552880) (lf 950352989795991572) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 125905692598437) (lf 11678277678) (lf 7010609518202224869418) (lf 125905692598437)) (node (lf 69823216607263) (lf 109961766567966) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810635) (lf 109963645616186) (lf 1810635) (lf 1810635)) (node (lf 17114816755) (lf 828737101985349640) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617319431) (lf 3473689) (lf 130849266073612) (lf 2617319431)) (node (lf 26941055131685) (lf 1008918479804039244) (lf 7674701321951836094524) (lf 26941055131685)) (node (lf 40136939708425) (lf 116559507521576) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 100063880609846) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288440841) (lf 3391829) (lf 7674692289463813898254) (lf 3288440841)) (node (lf 1071952929991475342) (lf 7527055291976643887128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858300559) (lf 9371765739143089799212) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855504637150434525356) (lf 954873080487510088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269907) (lf 3539327) (lf 7674692301558441803812) (lf 1269907)) (node (lf 1531963) (lf 8265096191712208519192) (lf 1531963) (lf 1531963)) (node (lf 778329) (lf 7379562416274619760686) (lf 778329) (lf 778329)) (node (lf 1153054011597586640) (lf 116010422517808) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 127005875314855) (lf 12886237248) (lf 1098976173398310960) (lf 127005875314855)) (node (lf 140200551866543) (lf 9371765731446508404766) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241820749) (lf 12885917760) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792886373586534460) (lf 7231970428395444469768) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 92919001325703) (lf 3211559) (lf 1153024867290284044) (lf 92919001325703)) (node (lf 33538124849165) (lf 123158389555296) (lf 9445831947411052724284) (lf 33538124849165)) (node (lf 128107132035209) (lf 8265006128515753967656) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243881) (lf 9371900854828492554298) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10182981044251920580612) (lf 3473761) (lf 747678905225494548) (lf 10182981044251920580612)) (node (lf 4362477609) (lf 131951596797976) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 7822338316140471222316) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 1144026463994871884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4228112407) (lf 1008913529116033048) (lf 846767993437683750) (lf 4228112407)) (node (lf 9224227824150620029082) (lf 92369580261406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1630359) (lf 918829989817319470) (lf 1630359) (lf 1630359)) (node (lf 134706416615636) (lf 1099008065611399276) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 31338833174537) (lf 1335416) (lf 1098981670956531760) (lf 31338833174537)) (node (lf 4362592305) (lf 7527172388865490616350) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 139651667968076) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 9445777875628221857800) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 70926889525313) (lf 855774093314916364) (lf 1138821)) (node (lf 101716168319113) (lf 918841538850160698) (lf 1099009158747635760) (lf 101716168319113)) (node (lf 1614019) (lf 954849990474891294) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 17046683768) (lf 1892515) (lf 1892515))) (node (node (lf 5167751181) (lf 3522875) (lf 9002749776382260445198) (lf 5167751181)) (node (lf 26941189316623) (lf 8264852997332330070040) (lf 9445831971600308535400) (lf 26941189316623)) (node (lf 42336231399437) (lf 1080956277868068904) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 918839885153534016) (lf 1925227) (lf 1925227))) (node (node (lf 12282175639) (lf 3441009) (lf 8707610890496253411364) (lf 12282175639)) (node (lf 135802102669479) (lf 837753101628162072) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178595529) (lf 1144008871808794668) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084202601) (lf 1144046255204139120) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 319523) (lf 11275624488) (lf 801734195516145706) (lf 319523)) (node (lf 35738356146207) (lf 9371720695450234617886) (lf 35738356146207) (lf 35738356146207)) (node (lf 778333) (lf 102266795671606) (lf 778333) (lf 778333)) (node (lf 70926621024313) (lf 6789140484234552836104) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 855777391849848844) (lf 4630585349)) (node (lf 96218878664843) (lf 1144021520621748288) (lf 8707718987882426777656) (lf 96218878664843)) (node (lf 8412670172895966150788) (lf 7084333443002902364200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 9371864823832450269238) (lf 7852564549) (lf 7852564549))) (node (node (lf 927837191354310790) (lf 3490121) (lf 1062927584633159694) (lf 927837191354310790)) (node (lf 105015105904807) (lf 7379472332187444281368) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697860) (lf 131952938975276) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722466349) (lf 1080969472007602240) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094446217) (lf 3391869) (lf 1044925280483147812) (lf 101715094446217)) (node (lf 66524816023577) (lf 900803496679899160) (lf 66524816023577) (lf 66524816023577)) (node (lf 1744981) (lf 7527091332868290822190) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 116009617195046) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1026913085091496068) (lf 918841538044854318) (lf 9002857878166480322602) (lf 1026913085091496068)) (node (lf 106115691405471) (lf 123155906297886) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 123157785346106) (lf 1826971) (lf 1826971)) (node (lf 16846250171) (lf 1044909887320358920) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 846777889042399244) (lf 11208302727)) (node (lf 33538124898341) (lf 1144026468625399884) (lf 8707746011679214305340) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 11275305000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 7822284280641524072506) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219405) (lf 3539285) (lf 9002857862773317533710) (lf 5436219405)) (node (lf 35737416622125) (lf 8855220865286147522584) (lf 35737416622125) (lf 35737416622125)) (node (lf 113813078204559) (lf 8855274919476792344620) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1080973869785677896) (lf 1957999) (lf 1957999))) (node (node (lf 10671579275) (lf 878296495538143256) (lf 9445579732637779984420) (lf 10671579275)) (node (lf 34638576115755) (lf 9371900836136794882072) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 864786794020339758) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 127557509644336) (lf 16443662515) (lf 16443662515))) (node (node (lf 8486322024707362447522) (lf 13423370312) (lf 936849882931986480) (lf 8486322024707362447522)) (node (lf 140200551833759) (lf 8264979101420431556638) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 116561655005256) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186634616894) (lf 8781496930589865377800) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110512261111941) (lf 3162411) (lf 1062957271447273484) (lf 110512261111941)) (node (lf 103915460059301) (lf 1144046259834699888) (lf 8707908142365311565886) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 7527172394363048755240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 9371954898024021098554) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268876947) (lf 3309923) (lf 9445498659048394145812) (lf 10268876947)) (node (lf 1466419) (lf 7084369463003828371480) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 9371864818334892130348) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735727) (lf 1080977168320561230) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999886538786652302) (lf 1144021517937393688) (lf 1044926379994775590) (lf 999886538786652302)) (node (lf 68723839311931) (lf 8264898036627138740254) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288981) (lf 927837189072076846) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 74770012012552) (lf 8523817079) (lf 8523817079))) (node (node (lf 26940786647049) (lf 17046986878) (lf 1062953972912341040) (lf 26940786647049)) (node (lf 4362543153) (lf 8855337962174994251806) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474257) (lf 13825409102) (lf 141302345474257) (lf 141302345474257)) (node (lf 9408965512754617893054) (lf 78068546912268) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 70926620958785) (lf 1071946878649925644) (lf 1138823)) (node (lf 828755251310133384) (lf 107214866939962) (lf 8707718984583891894322) (lf 828755251310133384)) (node (lf 46734412161093) (lf 1008893186003435550) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 8264979114614571089974) (lf 1990851) (lf 1990851))) (node (node (lf 5301985295) (lf 3408193) (lf 9445480641351349747726) (lf 5301985295)) (node (lf 34637770743847) (lf 9371657641756916432920) (lf 9445831974898843418734) (lf 34637770743847)) (node (lf 59929625468997) (lf 1144006672785571880) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 8265069192104676802624) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282224791) (lf 3309941) (lf 6789167521225479897124) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 7527136356769936703512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 105564793733166) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186217) (lf 116007603929096) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1368227) (lf 107213658980392) (lf 882798990016774186) (lf 1368227)) (node (lf 34638576148511) (lf 7527055295275178770462) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 113261912113206) (lf 680011) (lf 680011)) (node (lf 113643749955258445950812216) (lf 6789149491433807593480) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 97859890708492) (lf 4630814725)) (node (lf 102816082649227) (lf 1008916280780783688) (lf 8707908139066776682552) (lf 102816082649227)) (node (lf 13893181639) (lf 8855220874082240544808) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 8855392018564662329398) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940877) (lf 3490125) (lf 6936777490517815869454) (lf 5435940877)) (node (lf 131404458746027) (lf 8855211858086892765208) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 6863008545114027376684) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 1144019866925105216) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 972861642219094152) (lf 3506557) (lf 1153011673150652452) (lf 972861642219094152)) (node (lf 106115288719529) (lf 918817895189413912) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632852) (lf 819750798014988334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 950357389318963242) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88858040197222780681601030) (lf 107214061633582) (lf 8707718980185845383210) (lf 88858040197222780681601030)) (node (lf 140200686117047) (lf 139648580960286) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056395) (lf 139650460008506) (lf 2056395) (lf 2056395)) (node (lf 70926889492541) (lf 1152996279987863560) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 1098979471933243404) (lf 13355835527)) (node (lf 59927477723179) (lf 113262784905294) (lf 8707908141265799938108) (lf 59927477723179)) (node (lf 128107132035271) (lf 8264961092519480180776) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8265042167208377647162) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457404407816) (lf 3473751) (lf 8781695092272004923406) (lf 10035389090457404407816)) (node (lf 3288719401) (lf 100065759117336) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 7527172396562072010796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 8855365009061525962828) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14832607381) (lf 878301993096364056) (lf 9445777891021384646692) (lf 14832607381)) (node (lf 103916399648939) (lf 9371954879332323426328) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777863) (lf 8855337970971087274030) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 134155384815664) (lf 2007157) (lf 2007157))) (node (node (lf 1384489) (lf 13826023502) (lf 1098979471933243440) (lf 1384489)) (node (lf 9371810785588751548574) (lf 7379562407478526738462) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810637) (lf 13422788680) (lf 1810637) (lf 1810637)) (node (lf 141304358985975) (lf 9002866866674037407752) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 900812293645844612) (lf 3178801) (lf 1099005860212703244) (lf 900812293645844612)) (node (lf 103365704237220) (lf 139651063988348) (lf 9445831948510564352062) (lf 103365704237220)) (node (lf 1663051) (lf 9371846801737359360040) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1144016568390189114) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117108257235077) (lf 3228009) (lf 8707691946493453205524) (lf 117108257235077)) (node (lf 1089973376418857106) (lf 7822239225953552613400) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436448841) (lf 927836089560449068) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 9371954912317672259668) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140077751713934) (lf 10940039198) (lf 7674674288259443916838) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 9371702681051725103134) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288969) (lf 954858786836348974) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 936823494652559368) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112224777) (lf 864791188510081078) (lf 1044942872669356080) (lf 57727112224777)) (node (lf 96718788228421268288241712) (lf 8265060166213724373022) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942040) (lf 131955623329876) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023841377) (lf 1062927584632881164) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204363) (lf 141304358904001) (lf 828753594659684364) (lf 1204363)) (node (lf 1044936279962468488) (lf 918841539252813888) (lf 7010609525898806263864) (lf 1044936279962468488)) (node (lf 125907840344261) (lf 1080950780309930014) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 7527136373262611120182) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3195205) (lf 9002776797980024717326) (lf 96217938911367)) (node (lf 61027123585067) (lf 7084306412609045069848) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114947084) (lf 100067101294636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 954868682172563520) (lf 16846282987) (lf 16846282987))) (node (node (lf 3825410071) (lf 3424633) (lf 9002776810074652622884) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 864774699392434200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670284) (lf 116559910174766) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084153425) (lf 129756532932620) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 88255274378863047984037892) (lf 1080958479508570156) (lf 1153014971685535786) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 783713204902936606) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 12214796342) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 6789167505832317108232) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 107756703318028) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1144024269602144328) (lf 9445795916415010439224) (lf 8633859947400709554314)) (node (lf 13893165191) (lf 102265856147496) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 1008906380411404342) (lf 15906676933) (lf 15906676933))) (node (node (lf 401423) (lf 3457359) (lf 8707691943194918322190) (lf 401423)) (node (lf 131403384938639) (lf 95667712540696) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 7822239236948668891180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057627309) (lf 918844283200045128) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 972878684850651272) (lf 3408255) (lf 8707691955289546227748) (lf 972878684850651272)) (node (lf 105565532897448) (lf 8855364980474223640600) (lf 105565532897448) (lf 105565532897448)) (node (lf 8117540287063797563540) (lf 8264979110216524578862) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837160) (lf 1044951123436044330) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100617059377319) (lf 13087719478) (lf 9003074050948594499626) (lf 100617059377319)) (node (lf 105015911309487) (lf 7822239229252087496734) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810525) (lf 116561118134336) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 8707691939896383438856) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1122313) (lf 3260709) (lf 1044938474622779404) (lf 1122313)) (node (lf 59926672416805) (lf 116561319788628) (lf 8781713131959281877052) (lf 59926672416805)) (node (lf 114912455598217) (lf 7822257249148155150376) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 927843785873408058) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 3318163) (lf 9003083042754686468110) (lf 12013756563)) (node (lf 3288703017) (lf 112160387203096) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 900814491527741484) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361574202983892762670) (lf 9371954907919625748556) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14765490330) (lf 900827138058944536) (lf 9445831934216913190948) (lf 14765490330)) (node (lf 105015911211163) (lf 83571206193176) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 7822338317239982850094) (lf 2023635) (lf 2023635)) (node (lf 13724936101522781798484) (lf 1044951124644003900) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 57727112241189) (lf 15033720928) (lf 936852081955274800) (lf 57727112241189)) (node (lf 1581121) (lf 8855301933377975222302) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 123158993305676) (lf 778271) (lf 778271)) (node (lf 141304358953151) (lf 9445669789237164769288) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 10403045515) (lf 3408183) (lf 1153051255569743884) (lf 10403045515)) (node (lf 1062952877763674276) (lf 86871619387416) (lf 9003074065242245660740) (lf 1062952877763674276)) (node (lf 15772262603) (lf 8855364989270316662824) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 7822320312737077985344) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080579607) (lf 3244397) (lf 9003074038853966594068) (lf 2080579607)) (node (lf 31339772796967) (lf 9371765728147973521432) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192777) (lf 954857687324721196) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 1144030862041382996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 532511) (lf 918841536971112478) (lf 7674692302657953431590) (lf 532511)) (node (lf 105565801365676) (lf 6862963501421172195358) (lf 105565801365676) (lf 105565801365676)) (node (lf 5973286937) (lf 1008901982364893230) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280365750) (lf 6936615357632695353352) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57728185999369) (lf 954870335600754742) (lf 1153035862406725680) (lf 57728185999369)) (node (lf 141300197728441) (lf 9371864810638310735902) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 131956428636256) (lf 1892581) (lf 1892581)) (node (lf 70927023808577) (lf 1071938082556772364) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155659) (lf 70926889590881) (lf 801730896981164044) (lf 155659)) (node (lf 101716168335497) (lf 1144021519950659638) (lf 1071986461069115440) (lf 101716168335497)) (node (lf 140750441922744) (lf 9371873817837565493278) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 16107143280) (lf 1925351) (lf 1925351))) (node (node (lf 909820593553129611) (lf 3211577) (lf 738668407435853838) (lf 909820593553129611)) (node (lf 26941189349391) (lf 7526983234382605828120) (lf 9003074085033454960744) (lf 26941189349391)) (node (lf 8634004080183119200394) (lf 1008898683830009896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1049465172316979368) (lf 7600977398250670227520) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268893331) (lf 3342703) (lf 6936723459416915230756) (lf 10268893331)) (node (lf 105015777091763) (lf 7822257240352062128152) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573325) (lf 1080958476891324460) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 1144037459111116896) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092313) (lf 89620801880094) (lf 9445777892120896274470) (lf 6510092313)) (node (lf 69823350956091) (lf 8855211861385427648542) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 95665834098734) (lf 15101272265) (lf 15101272265)) (node (lf 70926621122617) (lf 8707529810309797806088) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1089541) (lf 141304291655872) (lf 801734195516096524) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1080971125838446656) (lf 8781496956978144444472) (lf 90068884478223274941366282)) (node (lf 7822338331541218279556) (lf 94569274638376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 900819989354315830) (lf 7852630117) (lf 7852630117))) (node (node (lf 927828394254614662) (lf 3408201) (lf 882783596853985294) (lf 927828394254614662)) (node (lf 61027123585039) (lf 94568200896536) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306960662733) (lf 113261241024556) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1008911877969543232) (lf 1941613) (lf 1941613))) (node (node (lf 84122774184073) (lf 3187075) (lf 855774093315014692) (lf 84122774184073)) (node (lf 66524279136297) (lf 8265042148516679974936) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728707) (lf 139649654702126) (lf 1728707) (lf 1728707)) (node (lf 111225898279994892218925104) (lf 950352990869733412) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 774711505958748292) (lf 13087653934) (lf 7674692304856976687146) (lf 774711505958748292)) (node (lf 96114251527134608588390430) (lf 112160789856286) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2056413) (lf 112162668904506) (lf 2056413) (lf 2056413)) (node (lf 17114816747) (lf 846751500763267080) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617368583) (lf 3490073) (lf 134148203610124) (lf 2617368583)) (node (lf 33538393350187) (lf 1080976073842098252) (lf 8707718990081450033212) (lf 33538393350187)) (node (lf 57729259986953) (lf 123156577386536) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1144014369366966326) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435924489) (lf 3424597) (lf 8560136005003482988558) (lf 5435924489)) (node (lf 1071961176664260750) (lf 7600842268271616311320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405666967751) (lf 7379535393577343860780) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994218401956012) (lf 9371900862525073948744) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1269899) (lf 3211649) (lf 8560136017098110894116) (lf 1269899)) (node (lf 34638710399027) (lf 8855392002071987912728) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 7527136368864564609070) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 116010825220144) (lf 7852679219) (lf 7852679219))) (node (node (lf 100617059360903) (lf 12885450816) (lf 846777889042399280) (lf 100617059360903)) (node (lf 140200551866527) (lf 7084387480700872769566) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 139650862661696) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 7674692286165279014920) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110511187370119) (lf 3227943) (lf 1062953972912341004) (lf 110511187370119)) (node (lf 59927477723173) (lf 1144037463741677664) (lf 8707746012778725933118) (lf 59927477723173)) (node (lf 128107668906121) (lf 8855301938875533361192) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 8855446063959214129210) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981044251920580612) (lf 3490145) (lf 765693303735009300) (lf 10182981044251920580612)) (node (lf 7583703081) (lf 10201530392) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 8855355984270085161004) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 954876378753957966) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4228112399) (lf 1080971123154092056) (lf 855775192826642470) (lf 4228112399)) (node (lf 9224227824150619963546) (lf 6715371534432717832222) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023575) (lf 9371864819434403758126) (lf 2023575) (lf 2023575)) (node (lf 134706416615636) (lf 1153055653616320595) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57728185999399) (lf 1597560) (lf 1153024867290284080) (lf 57728185999399)) (node (lf 70922862583857) (lf 7600959365160463040542) (lf 70922862583857) (lf 70922862583857)) (node (lf 1843297) (lf 116562057658446) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 9003074032256896827400) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 70926889394241) (lf 936838887815544844) (lf 1204357)) (node (lf 128105521160357) (lf 954870335869190202) (lf 1153052355081388080) (lf 128105521160357)) (node (lf 1630403) (lf 954849990743326750) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 17046683772) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3195197) (lf 747675606690611214) (lf 1171471)) (node (lf 61026184060967) (lf 8855148807692109463576) (lf 9003083094431732973676) (lf 61026184060967)) (node (lf 59928820162629) (lf 9372026945722454507560) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 918839885421969472) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 3457393) (lf 9445480653445977653284) (lf 10671546515)) (node (lf 105015642742935) (lf 837753101896597528) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353743) (lf 1144008871808827436) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 1144046255204171888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 900827139132686376) (lf 828755793683021866) (lf 352291)) (node (lf 69823350956079) (lf 95668115193886) (lf 69823350956079) (lf 69823350956079)) (node (lf 761931) (lf 105565330604086) (lf 761931) (lf 761931)) (node (lf 70926620893241) (lf 8560027915313891016712) (lf 70926620893241) (lf 70926620893241)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1062942977795899404) (lf 4630618117)) (node (lf 129204361732267) (lf 918844288233209928) (lf 9002866893062316474424) (lf 129204361732267)) (node (lf 1630279) (lf 7527055300772736909352) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 927841586850152502) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739465) (lf 3375437) (lf 1071934784022118414) (lf 1006739465)) (node (lf 96218744414351) (lf 7527046284777389129752) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472298815690) (lf 11543707692) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68726792233005) (lf 9372026958916594040896) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007061) (lf 3416479) (lf 1062939679261065252) (lf 119309428007061)) (node (lf 66524279021593) (lf 8265060162915189489688) (lf 66524279021593) (lf 66524279021593)) (node (lf 64327135043605) (lf 7600878309163263246382) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 950362886608748582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1026915284114751620) (lf 954870335063883822) (lf 9445579735936314867754) (lf 1026915284114751620)) (node (lf 140200686117051) (lf 131951999451166) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728715) (lf 131953878499386) (lf 1728715) (lf 1728715)) (node (lf 1144052310303654074) (lf 1062924286098276360) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 1044936275599491084) (lf 13355786375)) (node (lf 24741897609229) (lf 954876383787122766) (lf 9002893916859104002108) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 139649252048936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 864793391090106426) (lf 7449927719) (lf 7449927719))) (node (node (lf 401417) (lf 3359063) (lf 8560145012202737745934) (lf 401417)) (node (lf 3288719405) (lf 783709906099617816) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 837764096744439852) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 9372026963314640552008) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12550660251) (lf 878297595049787416) (lf 9002866882067200196644) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 8855446045267516456984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 864786794288775214) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 129756532932656) (lf 16577880243) (lf 16577880243))) (node (node (lf 8486285992611741450374) (lf 13691543628) (lf 1044936275599491120) (lf 8486285992611741450374)) (node (lf 140200551768223) (lf 837756400163045406) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843421) (lf 123158724870216) (lf 1843421) (lf 1843421)) (node (lf 115457138711704186097745982) (lf 9002857859474782650376) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110512261243017) (lf 3244331) (lf 1153029265336860684) (lf 110512261243017)) (node (lf 130303739125925) (lf 10939760760) (lf 9003056047545201262654) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 7822320299542938452008) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 1080966173204283450) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14295408787) (lf 3342691) (lf 1044916484390125588) (lf 14295408787)) (node (lf 11289668611578869858322) (lf 7379517368183718068248) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583965263) (lf 7822347323339725979692) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 113258020143182) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 999903581552459926) (lf 774708756708950046) (lf 1062940778772693030) (lf 999903581552459926)) (node (lf 68723570860077) (lf 8855193846986918133790) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973385289) (lf 9371873826633658515502) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 828737101985054728) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727649128485) (lf 17047249022) (lf 1071961172301299760) (lf 57727649128485)) (node (lf 70922862534705) (lf 900806794946347038) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345441489) (lf 13825441870) (lf 141302345441489) (lf 141302345441489)) (node (lf 2105473) (lf 828740400519954444) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 70926084087873) (lf 1098968476816801804) (lf 1204359)) (node (lf 1044936279962468516) (lf 107214866972730) (lf 8560226096787239862322) (lf 1044936279962468516)) (node (lf 97926681079912863791333380) (lf 1008893186271871006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 8855274924974350483510) (lf 1990819) (lf 1990819))) (node (node (lf 43433863667727) (lf 3440961) (lf 765690005200125966) (lf 43433863667727)) (node (lf 25841409253391) (lf 6420223625954293252120) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 95669054717996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 927847084408291392) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159239) (lf 3252619) (lf 6936741473815424745508) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 7600923333064909127704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 109962840309806) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 116009885581324) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1400995) (lf 107213659013160) (lf 1044928579018031146) (lf 1400995)) (node (lf 69823216705591) (lf 7822203200455068467230) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007699) (lf 116560447045686) (lf 1007699) (lf 1007699)) (node (lf 113643491687329514818043960) (lf 6936723444023752441864) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 101158828245004) (lf 10000343173)) (node (lf 129205167055019) (lf 1080973874818842696) (lf 9003056044246666379320) (lf 129205167055019)) (node (lf 15503794375) (lf 783718702461075496) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 954863184882860086) (lf 15638241477) (lf 15638241477))) (node (node (lf 122889) (lf 3359055) (lf 8781451897892126474254) (lf 122889)) (node (lf 131403384971407) (lf 774702706844860440) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 7379517379178834346028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 7600977402648716738632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878684850667668) (lf 3539325) (lf 6936804524210208047140) (lf 972878684850667668)) (node (lf 106115288719513) (lf 9371864807339775852568) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974708232082422267924) (lf 9371765740242601426990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856721) (lf 950360687853895722) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811120685952419553314) (lf 107214061666350) (lf 9002866885365735079978) (lf 88859811120685952419553314)) (node (lf 106115691307167) (lf 6863008537417445982238) (lf 106115691307167) (lf 106115691307167)) (node (lf 1663131) (lf 109964048269376) (lf 1663131) (lf 1663131)) (node (lf 70926889361469) (lf 6936804508817045258248) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 1153022668266995724) (lf 11208417415)) (node (lf 59926403964941) (lf 1008922877850550356) (lf 8781695117560772362300) (lf 59926403964941)) (node (lf 114912455614601) (lf 819747499211669544) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 8265060181606887161914) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3490135) (lf 9003056021156922195982) (lf 3422724115)) (node (lf 62125695688745) (lf 102264782405656) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 7600959372857044434988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 8855446073854818779212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12617728148) (lf 878304192119652376) (lf 9003074047650059616292) (lf 12617728148)) (node (lf 103916399583387) (lf 1080947481506611224) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023641) (lf 900815591039369262) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 140752454680624) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26940786663461) (lf 14228414548) (lf 1153022668266995760) (lf 26940786663461)) (node (lf 9371810785588751483038) (lf 7527136360068471586846) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 794719) (lf 139651399532616) (lf 794719) (lf 794719)) (node (lf 141304358985967) (lf 9445588724443871952904) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 900812294652502150) (lf 3244337) (lf 1153049056546455564) (lf 900812294652502150)) (node (lf 1062952877763674276) (lf 6198817661073102192664) (lf 8707800059272789360708) (lf 1062952877763674276)) (node (lf 5302231115) (lf 8265060171711282511912) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 1144016568390221882) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408773) (lf 3342697) (lf 9002866873271107174420) (lf 14295408773)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 9371873825534146887724) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773255855) (lf 1080980467123880020) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 253977) (lf 13087522846) (lf 8560118003799113007142) (lf 253977)) (node (lf 12953559227) (lf 6420241643651337650206) (lf 12953559227) (lf 12953559227)) (node (lf 8120967257) (lf 9371900848231422787630) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 1062924286097981448) (lf 17114783975) (lf 17114783975))) (node (node (lf 31339370061833) (lf 878307492667850806) (lf 1098986069003108400) (lf 31339370061833)) (node (lf 106115691421881) (lf 8855355976573503766558) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564942032) (lf 14228062292) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841345) (lf 1098956382188716044) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335435) (lf 141304358772929) (lf 846767993437601804) (lf 1335435)) (node (lf 1044936279962452104) (lf 927847087293972544) (lf 7231970454783723536440) (lf 1044936279962452104)) (node (lf 117111478853765) (lf 9372026940224896368670) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 7600923349557583544374) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955783) (lf 3260741) (lf 801718802353356814) (lf 113810124955783)) (node (lf 61026049810447) (lf 7527028270378879615000) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114897932) (lf 102266124582956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 954868682440998976) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677893641) (lf 3449251) (lf 9445498667844487168036) (lf 1677893641)) (node (lf 1515577) (lf 864774699660869656) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670280) (lf 123156980039726) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084153393) (lf 134154579509260) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10773348921001831055364) (lf 1080971124496269356) (lf 8707664936990316838954) (lf 10773348921001831055364)) (node (lf 34638307647519) (lf 100066161770526) (lf 34638307647519) (lf 34638307647519)) (node (lf 104576584825608356753915930) (lf 12214829110) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 6936741458422261956616) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 114354578391052) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 927853686511222860) (lf 9003083065844430651448) (lf 8633913990596238000266)) (node (lf 8486430125394151096454) (lf 105564391079976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 9371954895824997842998) (lf 15906676901) (lf 15906676901))) (node (node (lf 663567) (lf 3490127) (lf 8781478919489890746382) (lf 663567)) (node (lf 131404458745999) (lf 6715398552731947221016) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644899552838074382) (lf 8855256905078282829868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 918844283468480584) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269787) (lf 3441023) (lf 9002839860469435924516) (lf 1269787)) (node (lf 105565532897432) (lf 927825094175735832) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406036) (lf 837765196256067630) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 1062965521945559082) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96218610196615) (lf 12483584058) (lf 9445795908718429044778) (lf 96218610196615)) (node (lf 105015911309471) (lf 8264961087021922041886) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 123158187999296) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658288700) (lf 9002839845076273135624) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2751668233) (lf 3309861) (lf 1062952873400696844) (lf 2751668233)) (node (lf 33538393350157) (lf 1144030866671910996) (lf 9003074060844199149628) (lf 33538393350157)) (node (lf 128106595131529) (lf 8264979106917989695528) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 8265096210403906191418) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 9445831922122285285390) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 113259898847256) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412365) (lf 900814491796176940) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 1080976068808933452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120958896783508) (lf 918841536568459288) (lf 765703199339659302) (lf 120958896783508)) (node (lf 138001528610987) (lf 1143997876692516888) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 8265060175009817395246) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 1098994320172548156) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 31339370061863) (lf 15033983072) (lf 1044938474622779440) (lf 31339370061863)) (node (lf 35738356260921) (lf 864777997927317534) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843423) (lf 131955086458956) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 8707908112678497615880) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11476787339) (lf 3424567) (lf 1099009158747635724) (lf 11476787339)) (node (lf 129754989961380) (lf 6715326495137909162008) (lf 9445831951809099235396) (lf 129754989961380)) (node (lf 13758980235) (lf 9371873823335123632168) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 8855337980866691924032) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691192343) (lf 3162479) (lf 9445795896623801139220) (lf 3691192343)) (node (lf 34638441930791) (lf 7084387477402337886232) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223433) (lf 9371900847131911159852) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762365821102) (lf 1080987063925211232) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 794655) (lf 954870333990141982) (lf 8560136018197622521894) (lf 794655)) (node (lf 1564735) (lf 7379472335485979164702) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 9371954891426951331886) (lf 8120901657) (lf 8120901657)) (node (lf 70926621139049) (lf 7010402333927667777544) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 89464347826477860678582280) (lf 1008913531129298998) (lf 1062977062656868400) (lf 89464347826477860678582280)) (node (lf 106115624304824) (lf 7822347315643144585246) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 15033368672) (lf 1925349) (lf 1925349)) (node (lf 70927023743073) (lf 1153002877057400844) (lf 70927023743073) (lf 70927023743073)))))))
set_option maxRecDepth 524288 in
private def p35958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ef63cf9366a777173c0a185e50212162495085f527730fe40ae53698ba64da29dbc6f127654ed69b58918919f24ec467854ea7671dcc3bb861aa763178c9c683bb0ace1f9a975c52525d54ebe2ef85170b0e17c244cc89b11314eb6070815aa757250445ec91111794ea633386a924a94e9e2f283c725514e962bd86670f314e8e1d493a186ee0ffa9cfc14326ed13f62ba84fd0bd54e7629485baa7374b2c0ae5399813200929cbc54b089d4e562f293948ac315842b39395875a4aa2992c5252649215644d885486070c0c43fc91f10fd210e48f8842a7271aa494953918dd6134a9c7c5e307761f9c2dc816ea71b178c1dd92a0a7171e9c3d2861aa71314a43d28752a70f0a7c8f153858bc61ea41e387ec8a7f149429f453b883614ea9c1c6330d854e06292853a91cf23a447340798bc60f3c37687ea80ef01dc0058078a6ff1b34392537d8de21bd430d537b8f420db43df53798dbe1b9430d53778bca0ecc9bac11502dd4dce0a1815ca6e34d54462536f8d3608f29b6c8df26d724ec49c536981e6056a9b3c5db0ee20e8c3e6536581e203b40125363886a11c29b0c92f1259231e46387bf123e24c29afc45126bb2314453c92f114d4d6e48f88c6a6b30efc08a92a8a697176c3cf87f726961f349abc92d26ab24bc49e5353821204da9a8c6510fc94b06960892c90a723a4429534f91ce23a4491534d821a1de418b534b8fee4d263cf87bea68f042495446cb8bbe1b2a9a2c14d02dd067601a819ca687160c2e9853ca683197c32e8568a67f1a8437d533d8f524cee3bc87e6a61f18843c1866e90af065432f930e80b3065419e830d0ad2197c02c40dd8c1e184c06e82f4908f248c47488469093212442b53118c824c4299cc6330d05068612186c28007062c177800303414cde3048760a66b1f2438686d8a667183c3b053318c761b22997c0830b754cb630786c29f5706647d5532b814a01442b4532981b20bc60cc82f0a64f0614623488790b224a444353258b9614fa02cc059039d4c8e2e9815ca64306643a682f291bb06643a882f291432374450531f8c661b0298ec86310ad4c6e0c581a0a63318ec3b053178c6a1d8298ac43900494c4e2c18568a62314e43b4530f80b20742968c03f25a123d648b88f4a61b1a54361530b8a9e1e54467893b12314c261578053047a181c0e952fd8ca21cbc97e529b8c7e1b0a48ac40b0c5a14bc20c487983264a6a424c92710f120de41b884881d31d74074882f905e24520d6c1930c7206b2983c63f260b064c0d653038cae1a0a980c0550ad110b6206842ca5ff01642b452fd8fbe1bea97dc053039d4ba60e581cd002a181c12041a9832606a27d5c0d925d1218e49388629dab01ec24b8ed5045123be0c980410c8a06b2433c6510d0520c647c86b0905720ac4334225844a1a4443885fb106223ba7bacf7501923eaa268c40f00aa134432c843e844b1a4411252f98d824bde34b86990b7506be0c9800d035d4bd624b8ca4a5e7064c0d752f1881a01043228428907f10340208645085520be417883e90db064c31c81a88967249c43644ad8966169425652ef881a10b401285d508fe12ba976c58325d7174c29f52e98e9a0bd20d3c193034d216e48b885aa5cf18ac01881a0a5cb1a94042823e9f431a6c3644ed58d6221b449388f88d97172c2c085f28d8f1b1c2ff86ca9d83125c746484b9276212a056c6370d0102ae055801501593ade76a8eb71d76138c7604eb789f613bc75b4a9b86560c941968a9a9ef33de47d052e3900a1fc44048eaea51f06640a2814905e93b5628084f509d23b527bccf79250e1c249464fa19ef24a2a7bfcae700c2374a5f6c78317d930a6614866b19b93de67bc87150e0e4a527bcd28f0e1a4a4a5f7c1992596009406c815897db1c543d88f0a96d302142dd429b85362da47d082871efd2da614882851ef10a6e7d48f7b05363e6a455c07f0d36090241ac91d123e225a345c68b16d22fbc3348bec906724844918833106a22ac423844f0a9a0492970c91111554b7e5d28bb10cce2eba345c68b16e2199c5b7468b8cd619b460d46898d1617f434452dd8bbe14942c085689f1f078c0eb8f8ea5b703e40ac52d98bbe141c23d84d4a5af050c0b652d58d421bf2969c6a304791eb634f86f88f571eb43d5861a88e70534012446d88e6155423652d1881a14e4320842ca59f064c32281aea59b0a0404892cc8d3f1a7c34e85baa59b29ec04a8a88a59705140a38024a593162c09d52c791c24b1649788c4a587053404352c1925e238295fc47709354af624184d88437064c0ca821a8fab178c2b487d50b751f862f185690fc216ea45fc835117d4aee2f0843508f6141426a52b984560b1a95bc4350bbe142c26a52b58f521fa2959c5df0a2217342f852b188f612a27e1c5e30ef21ea43f682b706cd0a2e7d38f9705163f0a957c7a90ea20bd2380cf931f4a079c7d646ff8d4209021b1c7010c0e1bfa09ec239047a052435186a50b7504ce09e855902650d5e1ab8083047d0d861b185b906c14ab615e81d2a55718d434052a9829e05ba953c5630aae01bc23752a593ce279430d52a38afe0ca43ca458d8b1a06240be8c148b1b2f7c0bf8ea48a8b148c2a2858d0a694a860a1816ea53f2b9c6e183231b394a7630985ff253700f40d7529981b20bca94bc18b0339) (ReplayFast.packedGroup 6 0x51ce45e84baa8ab1db43cf88d311a224fc498892328a951c63cf876d0f954d9e9b393b5254551be41692c50a6151b601b8072a8d720dc4a254698c6a4aac304875ea8cf11449aed35d0a615196350823c9f873f0c2dd5463a7661f92267c69f099e121a9fbc32927ed518621a84d4a8bf11fc255545d886212e2a2dc03b084d51663ad93978cce4e5aa2bc63b0d85044608b8110a8ab1f2c3c887bb0d9a514e33186a70e7d4b1e9638530a8a34eac25b544f882a14cca26c499116722cc464544b897a4eac3e754498a664b1447085ea9227050c0ac48bf917e244aa23c5cf27894f5621893d4a88b043c01254438eda51063cf87cca87f1aa4391543d8ab24b5aa1dc641085150e69e38530a86f11ec2694769886212f23b1c7690c021d8aa1ac5cf0be550ce3b785730a461d6c2e392a31232246c46792c5088a14c2a00c5bf100e1d6c2f592c70a694fd60a193e58ba605629f1c7a30f994f463bc87e6a72318dc2145335837a0c6a977d2ef0f214c263ad92a2a59f010496752ef8a96112a974c477096d4b9e01f8428a55b06f41894fc388fe00927c7d2f1043d3b5601b803b0a7924ee08b804f0ad124be2e585f0822304440124929807e4bba112c18f0449249e3148ed4923f170ca00491d8ff24f8a462c7f9118920ce2be8832827b065c09e49118ade4fd2483c77127c924163fc93d091ff192c99a43bd877a3f0a47dc50d27210676318819c91ef065c97448e9832e4c2244dc1e11f1d06d60c592e6831b06340da42ef832a4ab20c8c19105dd06e60c681b8836f06340db4227831e089a114c18f0451105e20584168833102c20c45378a4614da25cc5d9097114d629185348a63148c29845eb8bae17aa3e6c5db0f9905a62ee81688f9f176c3e747cb8bb61f2a3e9c5db0fa512fe2ec84be897b176425e44b78bb212da25dc5d90975067e0c5819e911b226c44648d191d22342456c8e911592276494889c911f24a4447485992522162476c92911f522ce48888b290d7244443548d3923e234a475c91f1239235649788d4916324bc458459f9276167a444c93b1111224e449890691b7224c47b48a39126228a448c905112120f6482883c8bf7249c2fd48d9924e23fa2fdc8eb0bf5235e47685fa8b3f23642cf48d591b6167a2a7c8d50a9d234e469854e91a3235c2a7482d91a2153a004c82d001106ee0c681ba89fb175c27e5431803a0bd229dc5830ba214eaa17c143285b04240b747d18bb61f42951c76f25454d462f19350a68b17949a253438a4a4d0a48ac03312294bee0ca92faa5af179496b48ab832e22aa969c19725a54ad62f192b4a57b178495e52af83324aba37fc1970dfd109620684248857103421547538a521d4a1abc19706ad037e29580de8357064c0d541d1832a07420e9c19503a508e60cb82388bef177c2fb45f38bbe17ca2f8c5df0be1073e0ca81ce839b06540e641cb832a072a2a0c5250a8114f6292853c890f10442434427881a109a214c40d085113562f084d48bf3177c2fc443f881e10fa120c197048108ee0cb823a847f065c11f423d832e08f226bc5e109ad134e2f084d289b3178426c47ed8bc61fb23f2c5e30fc91fa62f187e885eb066417a42f783320bda179c19905e54a660cc929882e717940b9416d8bca05b20b7c5e502dd1f9e2f187e68fd7178c3f5490d8b0e24329c4c77327114b960cb92e4a567161c959542b804a4d940838134a7eb13d49fa54298b9e17d62ef85870be9509e2e785df0b0e145c2f95425807612aaa11c36b02b95086070815882eb17940ba52a18bca4a82a0fc5a702b5507600b80f8a83711ec25741718bca05c2a0cd3b50f2950562f194148b430f342d054178c121a0aa0ac115079a4a829a8c77726a1504e2b38136a8233dc480f81e920b9502e9e0884c921b177ca0548a9921a22a2a07c935116b23a445a540d919624d2453c431257e113445388b08d0b18e4342540b8b9a14442f954018aee201ca005409864e1dbc3ca5407862a1efaa02c5cd2807141c25453478bbe4d1aa00c92d0f7d4ffe48d8790906b20d41fa53fd923e22a29fdc6cd058524e63cc8919122f24ec2ed89390f9921ee48b887aa6ab1e8c2ed83970ee21f32445d35511154fe619393f78ede1e629fac66d00c61054228533b8bca0f3499d48a5916e2292299c5230a654fce2ef85f4a7e319a43368cdaa7df10c422753ed8e4e2474486c91f12194cf62f1933ca7d704cc09a810d06794e4621a9390908b4b8442253df8f321b3c9ef8920919723a446553e98bbe16242fa53e780aa02a245bc93b116d4f8e2ed876d27c54dbe0cb936ea7cb0e849ec53e38da21c943e893e1a6d6242229dc5250a754f7e392890f9222243a9eec3c70bc64d1a9edc5e5268d4aa62f292a88e0345b40fe8700a7b306cc1824873922221ca496c795062b0c544964895a6c222529ebd3c70f294f56333844ea7a715942b18316a7a3171c4624315925e246a189c3130ace0c52462c79f0eda148c2b8875b11894f3e40e8402a72f4e5c3c853cd81e604342c28136a797169c2d48364a793148c3ad8534a6b317949ac533d87824cf29bac4cb015516862d485a126e9231629a88c5119624bc474891b127a24d43c887cb0e0e1eea9e3d2c512354f169658158a7871db49a552ed8a4a4bb29e0c92f11154efe29184150a61)) (q (ReplayFast.packedGroup 6 0x40c2aded1e5208e094c8cd541d80165072addc03d2b73190c97955b59a4236bc1118caca89f003400e80f8a53b2b5c0bd8ba0924b4a7411f48418aee56d2221c5230886230c46692c5119e20dc48d8125088e1e5a2a2c477289d14de01f842c888b1f449da87988887148c2a28537088a04944208837119e24942214445888a112446789190f2d56de3e8936da6da17aaadac5710afe2d12ad9c5c50a69115623084550ad1195632a86530ad156c637c82c4a8d751ac0924ef38b7e14d25a4cb490af23bcaad7cae102ee2eaaad6cba72b5705dc56e55a995b605dc5d255a78c861d925a7cb4f02ee304aac9c7fb2b25569628284aaab47093412c919cab430614575559f830a2b9aacec771122f245c2f5559b979a05dc58440fd81fa03fc6d083bb173d5666acc88110ff63822acccdfd0ff2380aacbc17715c556560bd8ae4ab2716fca4a5591aa762b9aac7cae92b1b05dc5d9558b8cce3732ac2c5c72b09562620a8532ab0f50349a452678d5e1054933555daaba2d2aac2d5850eda1dbc5e255858ae255d45d9558382ee2d32abecae702f62ec2abdcdf3175605ec57054198f3e50643e6557782f62ecaab2c14906ee55940ae556d91ce17aaab2c33b066a173c2de956d2aca038418f95772a9e0cec5735577aaf655dc2bb957d2afe2b82ac0c795269e17aaabfd57515d155f63b6876f15f955de5a98b452af255daabdc1851c0255e42bf95751be555e63b6876f1c7d55de2b895758eb65252ab6c33b06ee05240708335075e1ea4a918367253203643a786010c1e03e43f387ed001a00f440f881d02ba1754360827f047a0adc0b8956d2ae755cc548817f16a155ce0c28177182955b6ab69571830a55be0bb8bacaadb2b8c2bb817f15162a4c547850328015596ab287ef2ad70ddc20252d386ca4b4c1b05569801a08f2ab2c33b075a0ebcaad85cf2aaf555cab295678fe2201c7015565aaca2d7c611817b1e0d55963fa8dfeaaaf555cab1ce010ff6383aaa0c7f10eb65504575556182ee305aaafc50f0bed55760bb8c0eaab70524aacc37702b9555e7828b5d02f63082aaac22b06cd554e2ea815caa7b382c18f8ae71b6236747068df701fe176c3b893550a4615cc2e3893d127e250c962884311a614cc092842f088a01746e9955102ee54f40a18bb0aaa3173caa7c1851bfd54f64738ae702ee2ec4a9e8ae71bee15cc0b7855908d6136c2f5815d1bfe55361fe93f2aa9715c4aa4c75b0b8e5252aa3cdfb0ae21d6c2e394952a8b1dbc6d055438a2a17daaa0c57f0fde171c40287f1100e14d47048da11c0623349d780ff106e375ca9fc061024954f61fb815caa5b01840c28ed10bea3c123c2c7852a521d6c57447858f061e143f795290eb6383c3fd87f91c02381c9d785f72a5a3752a9dc177176154e62dc941eaa6f4fcc1fb855902dd51be3f78ae71c163674706857301fe171c2ed87710fe61fd47028dff275e374c2fb85230a2a143c6f08ded082a10c4a375535a54654ce9da9354aa6336743ad8d9e86071dc4181893eaa5f16e42d38158aa5b136c28a806126be378aa95c91b26c21efc1b5815aaa5337dc6fd87f11bf1549e21a850d08e154960378339021a4b22a91c14929dd548620f80f72685542ea858468aa3f1bb43f5551d8dda1fa248bc91711bd546e1948b7aaa331d6c3ca55178cae074aa8ac00d00e5544e16d86d10e4923a603f88e8aa23028c26c529b8d364a6aa3ed47d0979543e3d1839b0f995436377850909ad542e01d842caa1310442dd55078dda4ad2221c4430f2d541621880950979540e37584d2aa030dac3df54ff87721bdc3f554fd8ace05d2a7dc1c7004951ee1cd947aa9f34e2c3f254f78eda1e52a7ac1bd042d53ce33b867d0c3553c61dc87e691af235c450c8a1082d53be3d48364a9db0cbc334879aa9d717542dd48a3876a4e2c3f3486191462182a74c7ef29c5539e2c494e2a9cb10fc2b454e38b9e4fcaa70c92b0f75537e049945c916714c4459849ea57f171495f88b30a61537645a8942a9b74f1c3c854d98f42167aa67c8eb27fa234c3cc844f01f60c7ca6748d191a2248a955c105277a1dc4469893e926f18d499b92aa911b223449b54d788fe12c2a6ac74b0ec1534e0858074a9a31ea43f654cf80ba04eaa66c43509a5532e086813aa99301940858134a98f166c24e54c591d64ff497754c3856e4b52a60c6eb0fc952fe0a084770b3d52f62ab8567026952ee21892e8a89316fc2b684f1082a5122a5cc03f085552de215863d095d52d604c809d00490bbe02982eea56319b49fc49138baa244a418c509256117ee2fd8830a96712f405c8724a9631dc4a20537f811e02e49bf84d8a8b34ff44759458a95f191421654ad82124b5aa55c5670275239645e88e4a953042409d54a7821650aaa52c4350a39528e2098532a943013410b549f88261d549c0549d8ac61362a4dc3cd02dd526645e89410fa1525e01b8158a6bf10542e2935f0a6552569eb8534a92750343dd5491a8e62502a47c4b727561f2aa46c09f25ad522e2e7815ca913159c0b754618a1a5182a43c5b5096152163bc83cd0fd9520e402879f28f31db4a3c5481878e51fe3d487e6a8fb22f4428547b8da21f3aa3cc6cf0f9551de25b94758b361f2a036c06d083e11aa2a7c54f25c2113a497c581125d1b8624086e109a5) (ReplayFast.packedGroup 6 0x1b1c949538f8ae215ec592530b903e4b349f985570ab24e3a468c8d10f314b362d485a707765224934c3bb0fcd486e2e695428a9f1764218854ea13b38243338dd69faf101439e836b0d4e1f0234ec7a10d521f022ebc5870a2e17e22a2c0a302e1110e00885cf213a110a223cbb502ee2baa221c31f067600443b4869d1fae486c19a92cd0a8a1d8c2e284890b9e17d49f9855708860fdc0ac85b90fce175c20a947d088d1e5e0bb8ae8888f15c4291876f0a62230c962891b0f2e1e542238bb30fe22ed2223c5dd020a0e544679269088e109c01d8fd48baf2e946ea8dd70eb6175a2a2c5cf213a1da42e7831f0a8a4c2ca3ec75b2b1d4c2e08285dd0b9e17dc2b885230ede1da418f947d02ee2ba456e95430a0e2b9456f880508624c2aa3ec5f52b5115162fa85f70ae2148c3b78bb314fa2e945d3875b01fe550c28392df175215142ec843111a14b363b485cf05362e840bb8ad6a43700443b48bab06764ec284ec3fd02c13f5e19d80110ed25642466d47d02d122ce0a2815a8d3b0cd46ce80110ed20cd434e8d96906f173c0ac47698b9e050c0ad83fd2a6d1a7600885cf05360cd46c68b9f08860ff41fb93f30ec6367ca98855702b216e43f38da10baf1fc41ce92748887173c0b0429b82920ddc0ad40fd8b8a1054459401181fa004419a829b173e0cd419d829b1b3205ec56a429b8676175c00880e1063e0a6cabd876f06760c7c221954b100e565a221ce0102f62ba214dcbab17661dbcaa58807175903f619d80112b1e110c40f833b0b9e00442eb87c72aca038419a831f05364fcc2b585f50d3a557caa195af0b8e1d6c29a88cd106e1da453e8ba501fa54fa3b4c5c70eb614d446185230bba05dc56b8adf15ba1e84a5f469dab5e171c3ad8535258a246c2a292df02ee2b6c3338ae48a8b1e6c3cb88050ede366a14dd21b0886207c19d85cf27e615ac2ab85550022175c3b1944f2aca038419a831f0fd61f9c3ce85b90a8a1bfc14d955f25b205741b5837b0d8e1a742e3875b0a6a4d6c49887bf100a3484ada8baf0122427214dc443103e0cec2e785f5283a51b414d469d8d3a32a214dd5650676513c221881f0b9e4fcc2ab87eb0a8a1bfc366921b0ad617dc26d85f500220a6c2eb469d9b2e37d44028fd685370384ad785c70eb614d446188b70d3a05dc5d28b8f00c20a6a34ecadb15be2af496687688a8b110c40f833b0b9e4fcc2ab87e70f3a1fac34e921b0ad617d400885d7289e559407083350dee1bb4202836b06f608fc16082070a8a56bc2e3875b0a6a4d6c49887c30d5651be5d7943382ee2b929d8c17715c1486e221881f0676173c9f985570bee0044a0e944f014a0ee43f584cb014d3f5e3b7954b1b562eac6fa83950d5649ca2a2cca7195a2de46548c9f154e328c2ec8805193a04141ca94331fad0046221938d0ab200442e7881f27e5004619d84432aca0eec0a18171271a159c08780f9007a15142eb80e1066a0c7ca378011195632a464e88070ede552a008c3350676559422185d702860eec0b8938d0ace043c07c803d0a8a513c718946f108200fc009801126521d8c9c480e1063e57041b583fd27621fac3ce921b1b3237cc3b785c70eb6552c29a880526b637f449893790f8619ec3538646a437201c90d876f030a552c570521b9b1a365c3ad921b24ea0d348e054a38726088c8dc546f9c024afe0c28ae89c834ec42d393729c6308e411f82b70f4e1fb2713d047049e466a2ebc4430676175cac847858d5e1f022ebcae72aa24e342ac8ae726e60ff49f9954e8a8b0dec13a827f02ba22ac2d382b70fd9110eab2833b066a110c7058ae71bee36742e38e0d01c215cc2eb87850fde1fcc3fa87b11c0a37fc2e785f7284e550caaf84db1ba637842a28dec8f0b36c42b980e126aa24f49628533082654f22ebc5730b8e3834070853511864dac2eb93551b61175e3fa8dff0b9e51ba221c33b01c20cd418f85d72946110ca9485cf2a81110e707833b0bae173ca5187ef0bee136c9f985870ad60cd407087850ec650743fc8ae9088638dc7208e272a86557ca368e2b1c62018420a8fb301924afa221c3350676175ca5185cf01c21e1457487ef27e615ac2c395632a52176c18f80ff08863752a51c5d7066a559419d80e1063e551c6fc8db32ac615c42918e0f1b3e2ba42ed935501fe24f449f92c511d6210c4698799024a10bc331805d088e375448685871bc611bc2e294a2aac71dbc3b68e46aa8f175c070833b066a0c7caa3876d2a96558cac2857f15c1561618f80e12a8e1db4aa585cf1b2e2b849aa80ff127e210c092817700c256146e685872aff4fcc1fe9372aac70c7c070876d2a9655fa2ebc3352aca0cec070831f1082558c2eb8d8d0ede36ccaa4957faaca36aa2ebc33506760384ab1831f1082570c6fc8e010a46175c2df8d9f0ede55fc07f8e0f0f460e5c9aa8917127a24fc26d92c511d6210c46985330f32049422384130cc601742368dd4ab870c7c07083350676558c42095470eda570c2e19575030a2b82ae1c76d1b324d5449f88eb0f2a559e3ad8df29cef559c73b87fb1cd5559e3f888071cd9558eab39562ab0b56145d555c1ab825714ae1919104ca4092ae2c24504b6096481555c3849a093c81c55c1ab824494802825322215706ae0900304be445aae0c249048e402aadfc24504b6))) (q (q (ReplayFast.packedGroup 6 0x1c3e19d95ff15ce08d40b08ae9100e0cd456a876f0aee55fc53e831f0f3e584446f88e326d623ac9aa87cb0f9a1e6456b86cd06fe0e8455e8fd715ca520c9d2870f0e221c1c56f8adb23fa482c28280a325721b1a7ebd5ff06760cd456a8ae70ede08d40b08ae9100e1e7cb0888df26d61f3418f857711c623ac3cc866306fe1f2c36688e126c2170c7eb5611abfe0cec574879f046a05842e18ae7100e0cd456a876f0aee55fc53e831f2c1e17ac57284db2c2210141b5961326aa0ddc56b5613927a24fc9b088eb0f821e6435386630e89584626d879f0b86201c2bb831f06fe0eb43e68ad7127a24fc9b088eb0f32198c3a286a70f820dbc55386bd2b95583e28185eaac1b2ec44038bb2ac17382c3fa8e0cac1311dc6f85607a0c61e0c82e56018c7a5802b01d6032c0b1fa43f587772715580e36f86e527664e2c93456018ba64e342ac9380aa4f19fca9355ff846a06140b053e38eda4f8aafec5c10bd557ee30286170ec157e630186150ec157de3d0891eabeb165446955f3832a064c10c55f197621dbc5cf55ef807a010429e55ed8c16184437e55eb83a61ddc32d87ecabcf174c9c055cdab9a2b72aedc95112a6576c2768adeabb71424aed55e58b8617046f155e3abc61aac3548ca4abc7378c3568cb0aaff08d40bf8160a93f174c14d453f90a222f442785dd012610c44698595097108d600885810b960cec9f98821046a2b9429f884382ee2eba11ac33b002216042e593f3103e08d4575853f0ed305dc5da42358676004411a95910a7f16042e5957e846b0c7c19a833b002216042e593f3103e2084af1877107f61fbc36584db2a9a08d4285853f15d2375433393a500c220cc3b4958e8a7f0044365831f0676172c2c0954d27e60fec40f8821066a578c11a850b0a0e1dc43f784db0a7e2b746e48667274a018441995ad0ed303843b4453f8d5217243cf80110d960c7c19d85cb0b0255349f983fb103e208419a95e3046a142c28387ef09b6210c48c891b26d622c49b093550f761d549c0853f08264bc401f849f0852023431e827f193e51de0a4815c90871dc42c085cb27e61fbc9d289cb15b627349518755270214fc07b84290bfa17fc42193992b51210e68b86fb05b60e8436891ee846b16042e593f30fde1b2c26d85df28ee579448682352bce24f449f88b111d6210ca4f8adf1bb203fc2bf92a30b921aa43aa93810a7e104c070849f01860492a4fc5810b964fcc3f795e71282243c49f884311d61b2c26d86cf046e2b744e789d101fe15fc95187550a7e038409295ad019e1c8c3dc91e327320d8a11bc5c9293d08d629289eb13d237bc6f195210d9e11dc11a8941117a12ec047809308e62eca11ac77126aa1f2c3e88db30f3a0e840a483670b76349411a8237090d51de3b893a5123222dc9b595e71bde1b3c2189476abd3166c25b55e78ee21e7ca4193bd0f9a274c4ea8ba907424e6468d55e58b964dccad455e38b02172c9f987ef15aa36746cf8d9b1b421db4af38d952906579449f85c92bc5579e2bf85810b964fcc3f786cb09b6142c6c880610cce4e94419892101c24b8429e841308a157963b685810b964fcc3f79483293e24fcaf1cd9311d624349d28d90abc305cc2db856509b1527e3cf86a90b02172c9f987ef0d96136c23b9483127a22c49b08499293e1eeaa6ec4770d9e1274a6e87caabbb0b8c655539982964fd4950814302e203dc0899398abab1d84320853caacb169c2d48366a8a31fc43cf8795276a1f2a8a7c5650226135424180249c83207472050f78742453a0b0c16106762b8c87b8010a29f1b5c218847728a21f4a87bc177175a41a62e993729fab0dbc7004473829605cc0b8811308e5248e9d987ea82c30fdc19d8ae3066a36644ef89dd00220dec1bb8cab1b5a05840a980f701de05dc5d692a102e2044c012807f0132347c16783930446464a0b0d3f52add004619a801108861d8c49195d51bfe37cc6cc8e010eb655945d6816107ee0dec1bb8cab1b5a0e5487b91f1023e3f54106914f04b641a20b0c01102af055c2d48160aacb110caea8011124637fc6f983351b323804aa88e030b8e1d6cab292a32bba246c6ee93610baa574c14d836b1b5a577e3d087beaacb050c3f79564abbb4e342b381432546246c9b095dd0f3a49a41fe8156abbb050c3dd87bf0d520dac6fe815b103a4b32aa8c5c70eb61fc43cf92a326ce246c5d6936126921eec1b595d32aa237743578caaabb71bac23d874309a619d433d856329f157669c593b78fce4edc3f455d78a1a1bac3a154c78f760234a63556b875e55aaaeac1851245574e0a195d18baa056a491c7630886004419d8335063e2b9c5718ae115aa2ba442085bf0ede201c3ad87951232246c491936b258a4d8447385310bd6140c57295d1103a2bac3cf93550f762b5c247829b0baa2b72ae8c0d32421573e1d68404ab9b136c26f84f115be2b6c375867f0e85572e27c8adcab931e8c48b55c7829e05c2ae2c5590aca11baae1cba709be2ea2adac7fb100e2d823b2c60f0ec9564e3b695928297052c087816eab0b1fbc202557b8fea2d7aab2d2cd02b1558e4308416aaa30dec0a18156aa8f043c9ca55438f2a0c543e255418286056a2b0c7a90ac21f9aa9fc4cb0a3954f623b84baaa6f06949d955298b6a1fa2a22c113288952fe1ba8404a8fb) (ReplayFast.packedGroup 6 0x24342838961103e4fcc2ab94f092c300840b1801b014e180c305868101c2103430886f902ee25849f4918d0fde293c52aca7114d629d452a8a3b0cce4352527c6030c161a042ee8a3d2d4627bc527969d2d4a29643338a5aad4b184430a860b0c06524c3ad92a4947b28cc51b8a3d120a28e2b51c56f0af6296a527c60b0c221be44f7969d149e29a4b508a58949f00840b1801b014e177486a8a53120a293ab50c75b29255a7e0bf89dead3b1e8c3cf8a16ad37103420884b0ad331db4ae456978df61362b4ac17f02ee25924b0c60b0c221be401081630036029c301868112ce25b4b41896121ab1b3c04990d4a9e353c43f2568392d2199c4ae560fac1e29827c4c5bf122d226e7c496831136442c0f68f98ad27571496456918336445c1339614ad1f0d742dd568dac4609dab45c5e30a4e103cb40c7792d0128c6b4584df09e228c2b45ca3f09ca28ba8c6c58523195a26b448815100629cab44ca290ff628b2b43d03720a2092c81456858822103ca8156839f123eb489681db22d959feb3f880b0c3659ec5385681821a15a2b3fc61b2cf6298ab3ec3ab08090b461689198acf720444028a64acf3287420a8a22acef293451e841514bd22a627393ef11521c9ab26d62f0d821a5c3f256378ada17aaa49c5c7292614d2a1fc4fb287d14f62e5853c8a7314e421547c585c658da3dec7bd0b221f12b1bc6ab0e45326e0498091193550062bb9400aa6701fc3509636992b15fca9993f699270e8c1ce8cb49913178c2ef964d192a324c4038c888dc71ba4371861a80b70acc02d4c958bc6177cb268c94aceb3bfc78587f51e1959ce3a9861aace30134038566f832e08fc3088024acdb18e4108803903555996105966491e32364478566b8e6a4ce2b34c37f07fd599e1d883fe8393182c0e48024a9f708b4a7d5653aca62f8a708c39d1c21599632b8849809a07420c8c19110924c6ab31c6cf1ad9598632d81ccacbf014c0e5565d8d1e1ac2b2dc7f11af5596601b8074acaf01340e75655809a072a7abc657039d3d567a58f570f663d52b26d64d0fea1fc4642564d99221fec6434c5bac9a2dd41cf8c5aac9b0e941d08b66a63b4c74b264bb787220e2c1c38bb6978f0e8c1cb8bc6ac8f0114b235653872a39420ddc0450375594640a88091e11593e3498226ac9b011c1529646ac970134012564989be245ab23c64f03711ade35b861aac8b1fec78056438e660d8ab20c07f0dfd31f6276850318f9236e46d8868ac7f01240534a77ac7a2db40c28a76ac7b05fc0bb8aa2a5f7196c97d4fe19f5a3f843858fdeac7701fc157823cac7311749785637856e08f2b1ac6d70f9d58ce21884e5097129065218a41004958c63b687f90f9557b62c48136a9e31844af694f10df158be34a86c08dcf1b9c21d84d2a587026c96154438fe2510a07ec56f01f958b62ba84e50bd558ae2ba96298b8617aaa3dc7a328f553162bd86672989589e4a08943117a239c25b85470bd54f9607993e4ac4b40e4892826923c1588e13f823a88bf00ec31b845f08511b1634d863f04de1b12b10c26f06c9587e0088400a31b03cc29e4c419892199c6204f89a31a07bc0f181fb1f1146368c681f503ba3e4a8c6d18d1f15587689a82652091586e8998265208d5866b0c914720ba096c8ef5619ac32410412c9010ac33099412f912ca7e31bac28c87449853309c9f88c291a09585e00e82f2a22f585c88b902b04a2402a88bc257222d585e82f9149049e46a2b0ad61504a6099488d5615a05e0934809561383ba078c89256118e524ce2b07ca630cce28d2b01c6630036004c2068993132a01c42378667131d58060ee81e3224d57fe6ce8c3b0cd2366aaedc5070be1566e94e959aa22f09a488b55cd80220d02abfc06d068154166d8839517614c861ca8393171d444e1119112a37344748ab824b2265456689a901904c64562835d1b923e6092483552cd9a3e088c6d652b98d4208ea8fec06900ca00928c6c1e92205444e1659110a04f34441948abca00f05fc5e7470f8e1e401c12290348e1f093c12491208ca7409c8c6825b22250d9631f81a885df196c17742358b9616049f941618ca61df2036c01106760cd418f823502c255fcaff8ae715aa29f42bb876f0e1e1fbc1fd83fd029601b440e8ae915d6170c3cf92b909b647f43aa93210f2a514448c891b0d9a4dac9b093550f762b5c353814f06ca1cfc33d94d4a57357fc19d870f00da20745758ae90f3e08d40b085c307f655fc53e87ef066a2b54573876f0aee254c4a88011122e0e849cc8abca3fb13e456e853b09fe2b6a036c70f046a0cecaff8ae510461c3c1fd957f067657fc53e814b0fde0cd456a8ae70ede08d40b0857712a62544008831f15d2170c8fe960f0b4e16a42e888df11c605c40b78add116e23ac04785590aca159c08984f7274a1fb456d86cd2a7a2b7c04d84cb00da0092387c33b2bfe55fc53e870f15d64b34abf833b2bfe29f43878aeb077608d40b08ae90b862b9c403833515aa1dbc2bb895312a2004418f91fd15ca580c33d92b90bd6237c47188b711d61e543aa96010e7a1d1436686eb0dda2b7c55e95cd15ba144ca828adaab9b0254a9e52b9abb657328fec5c3100e15dcb0788e111c622c49b088eb0f2a4e943aa8adb0b0614ec9c08add082613dc35484990b363f5e3e0836b26e5)) (q (ReplayFast.packedGroup 6 0x1abc949572186d60ddc1bd8daf0b921e843e0971f8d5e32b2638c06118e15c761978c48ae371d6c6fa448b89161eeaa63d3611162172435794c6ae3303cc0ab571781c2055ab8ad2f10a815c4e2c296c8ae23088c1a7570f95ca0ca46cd570d81e65bd4b85ced502695c260a4837902b95c1e18a8548ae0b1d6ca1c57039a3a5b7468b566987120e1470c4bb7976e59a45e953ed89f61b4c9b188bf287d4d8e369953ca507002c00680a4a4ef161c28593628f334fb43cc50f9a50643e42979276ae0303bc07b8024adff0c543dd56fd832e511ab7dc6750cf64e2a909c3c50f52484ab7cc76f0eda3892ad8cdc50eb636f2aaac36f0d39491e16082c7037e070496587aca42b2f840bb8b1ea42705241bc9554a36b18340cb86132b61467e0a3815c86930d248da92150696491a1a4c34923520d1c8cf4349869a0d2490956f7881e149c2b44bdd82ee2f72af9c6050c1a1a04af956f5918a1614a1d96c8a94f1564a5351b9a3725bd412e824523795bd6904825123355bce81b84912399037e08380dea827155ca0941c983920742b78c6050c1a14dc34195c4addf16cc96585690c1a10fab76c1470906021ab75c199032a0c62922c55d0a520bd418c5243a48e490c2479244a43b4874b74c3e907c60fb48ec521dadd247241f5921cadd30f941f091c6acd30e14b3456e7831237cab72c58b026a04dc037833cadc705f4b70c18917595b7e2c588c501e6117409a53df8a46171446a535d8eda4f7a3cdc57b0b9210543ad8793a6ba112a2a4c7930a921e6ab6ec4f30cce4d7ab6dc6ef29995b664f789ed26c95b5e3b696d2adab274c4ea9364ada71b3cb68c7d12d9f4eaca9e54398b8a15c4333841528721e6aa6cc14129b15a862b896a0a66b0f2c3bc810d06724cd24c3c98713120092b66c10b00ce04d2b65c0f302b15b2607992eaad8b0e1c1b696c4a5530f0c954492189e624823b2c5ff0ec924862e284150afe4e94333891b12424b149708533023e1142b63c7790ee60bcab62c76d0b8a1d6c9a556c38b0e142c2f956c18d521abc5c356bf8b9210549eb56bd82fa2a4ab5dc5550be50f2608a83c925415ae60be8a78ad6f1714ac456b58c1a06540cb86130df20b0ab34c381070e2f12a28c76d28a1564e2bb95928d3b172434e4e3180fe38c2a76c57f29d9133e2d284cea6bf15bc9af41c9832a07225e3c38b178d15861e38560969321045a453f78afe4fdab1bc7fd2cd158462df96368a73190429c55db8ca25842a4dc5cd2bb54b0e24192c2a71f15fc9c7545f8baa517a47dc115293506762f188fa8317062c0ce47518e9e183c30486fd0ea21fb2b59c5db12095ac608493948a7b160429e56698f460e1ca6e54f1866e0434af654ef8d9e57a43e754dd8eda1f32a02c90f0e4d500e3bb877327164de43f453138a4a4c4a9ebc75b27ae14c2952c4e5086212da93ec5bb099f0204267492d8eda24b49a44453809e114c21f527b829e05b290fc40d0c2a180c2e994f0a31b11dcb1950dda1ba203c4038a28a1bb28ac40a8a70a1b348948268497243d42361bd84089343266c4d08a4b0d5a29aa7c0c9d90eb627aa536c6030c2a184430592a494ab55b449a48c78ada171c3ad8807118e14d2529c36b02ad266e4cd86a90d5e267a4cdca470d56266a528c5d52d3528fe1bb8149075e53ba51ec6812c1e4a1a4c9c93d131f4d843dd496189c25372462c5d32319110e30a86030ec223144c989610c22182c2e78a3d13d6110c35485f5103e1be440f802102c6006c0538a3f131e294c539809314a128fe86d80bd241128f64628a3d149605dc486896b14aa207ca734a3d8b9e00840b1801b118a029c4c986110c1629b44c78a3d121a17d451f881f0126293437c86cf21b929b62e78961081a10442588a4894a31b3c86c4a3d8b9e23144b0840d0822263c258802102c6006c053851b1d6e28fc04990d0918b264c4b0860b0c0628f43408a4114da292c528898f118929b651e844313d52906206841128092316402840d2d5e004c0118021003617742e78a6d148228bc2e385710cce4a3493d881f2cee1db4462879101c2246414d936b141a0e74a214a6d881a1044a014a51881a1044a028a488887279c4c78442947b161c2859434931f1034b57875b13b1110e301860b0d02264c40286a90b92122420696af12c21774949928724fa207c33386692cee28f44c7879f02ee038422187bb12ba57b4495810d26d64ef44fc499392c2103430a860b0c0629a453596ad02ee173c3af8a5912ce171c2b8875b27d2162440f85f314da294428585070d0228dc523841524fa49ec29886af0cda230c4cf899326d60dec2219669288529462e7817712ce4fa440f8a6d0b1217cc3f78a6b14d25ab452c875b0ae2148c30186150ebe1844010860b003617740b180a714a21be404990dd0dae26cc7c08a47121a1a0451b90d7086219b49558993140606f41d882c89f03004c30184890a3642c40678f8108ca01bc86b899303de4c1484656af8b02172c9c056ad881a185430185810b9653c2b55c75b25195aa64029292a0db1054357906cad4f585488b56a58772101ab4ec40d0c2a180c2c294f18ec24e0252ac60b0c221be401081630036029c301868114a9293e3d785ba92c3180c30886c30d821a9c20684110c160dec2ea815702ba12ac2dc81492d3e) (q (ReplayFast.packedGroup 6 0x11d4972849d2e6e5b0c243801f0102491cba38d3b13255d1e0468cb29a7708dc1ce83a51a755cde49b94a0a50f5abc2148637213a4a1ab91c6c706f61012b90c3b5080d562e1bd910184ea1a6c3604e358c0e1b0270bc27f04ea101434d83b9048130a6344928d09121b1cb918c28997f50ccac58cbf1c2e058cbc28821284e3d9c8804cbf82c65e1465f837b1c6a207c2044e3582c65e1465f837b0b9e51dcac581632f0a32fc1bd971f1c6a1d6c0bb8b469c6b562ca0e85c901c2058cbc28cbf06f65c7c71a86a70b9e110c13f815d032600f4965571f9042102265fd58b1c2e058cbc280e109125d44b9b86c72e425c7c40f8403076a0ebc65f97470eb633e45a386af065248f2ba3c4890d8e490494983290d5e2ad2b8fc0e12b165d440b197851c2e5cdcb9085cf28ee39862e4971f0eb633e473097471df15c8624486c70b920ddcb90971b126a5c7c465881f27924a4c3578cf8aea3562c70b81632f0a173c410955f289e50747b39081014e02c486f4e17ab161d8a65fccbf0f42385ab93c5570ab20c5ab8fc5c90bba127c71a86af1a1233340a097509c6b127cb508ef91cc20e744c94cbf9c6a32fc35796a0a183058c055923d21821abc64d56a78d5e5a9a999c5ff2665562e0b19785046a2084a1955558b9e2c8e1bd9476962343d498c474b8e961ebc2ff94d489331264bbd8b1116465c7a87ec04900e12c8e591815693271e7c4c94b238d52173c14d8b2309120dec36390fd002255341fe858725261a243ad958b251143f635490fd103e48f487f929302421d6c57050fda1fa1d6c6fd8ca91b565c9caaa50fd8d52177487e9752ae3f2c44bbd84992eda173c591978702b616e4008831f05360d04b8f93d1903e0ed49e8571f96465c6cb9b97590b925c7c24f96ff0eda3822bc3c0110b9e12241bd954d07fa5c6c363858725261a243578c2925195db658884992eda055aba8c39d1a125d4467c576d96460dec24486c72e362b94b8f90fda1fa048491d57378ae215fc5a355a98ede5cda7c3c12102463e1aa70c177156948b69168167217951f68a8936783d647fa0dfc21d038606fc1ed5239aeda2b8a647d1d1246a1c4491c4c7f86f6559ca3e4c5385c64822588c7630933174cacb8581093255340ab4aa182ee2c4224cc49902ad127e3d0879f1ce11266591837b09321aa4b8f449986f616042e993250a7a19040ac87610e92185c304823506d612245918525243e104c3aa86cb09b6207c2e481630f7a24d449888b50932166c23b849f298a323c2ef92cb08524bccb61843908ba116c2b4821f022e015c44d8c7f18a64d9c5504c8faa4256a224fc5c90d96136c209836b0f7a24d445a849908ee127c11a837b103e16042e98489191e10a4b61808d19e1323e2e995ef00765484340821f191d53663bc87ea98ab2c241948e1495ef1e84a6c94e09327264ca2145538aa616ea551cc5515ee0c9c551572985b6347ab8ec74d2e5543d6300860f0d813156194832f18a93b3e87a811f1f79323e1b585c92e4224c44758c8f2e522d6a647c57f2e3a24b42a48ecf0cda323abbcc3fd02ad4ec6a9787ec9647055c0b19785104208d43b194270b9e557c14d85f709b63d9c1bd8b23220300449088077019e3faa7b3c75b27612c8e3b1938f0b923d9c880924102425de44958935116a232c591847729b25b6c55554d98bba5362591cb39277e2c8a761c5710af63b0abc2d77b2eaa2eb2bc1d6270fa15e0634d823aaeff137cafe4481903a1202bbec63f25e55dd61bb9774aef705fcacb56ffadfe1e52bbccad72e862a9abbbc81d080d5dd640e8678a647052499157738c864c12bb8c1410f425d42736ce6d1cbe510cbb7d371279134f6bb7839d074a34f2bb7ce6d073235fabb6c32f188d5dae1da8d98ae2b0ee420252ed8ba64bb4b8a57698c761d7a240c6eb090146be8d7919d04b2447a446c5c906fe05043d0976519560ee4ba1888d1a3d5d9e2e985baaecb17246d68e0319565d1e1ce9746aec70ed440e8404abab174c975d5d525d55d863ad80fcaebf01fc1644679875e1012240c19d2bae16d4240867928c55d761d792b4aeb7088c8ce54a1a942087abacc37b02ad5d5e0bf9755830a29f2ba9cad715c22bac0a087a1073a5d46245893d28855d3e3ad8daaa9832074a60574d85aa4842ba5c75b1b2d2236111888cae930e6c48b57438f425d0aa50d4a100e54fc69f8873cae8f510c3cf93572e852236446834eae8b0e749f153cf876a4f3aa7dc2c929f60b1aba1c36f0f095d063ad94c6ae7f0ebca3f56db8d5e023424e55958a1a5b6aa52c81d075e1002721d595294a370408496b1271a390c6fe876f285e0dfc2e08e0909f215dc48b87a31b5d390e084938d2d624e7ca17837f1c72385c72185c10aee5cf63b6973b8f465ce627c8916ae6f1db472154a59bfa06145724a03a73e366a500ca0114060092236c46f294a11b2b98c79f122d56566e08e072e625652b9ac3b507fd5cc6b988dfcae675c5caa557318aee5cc4b90893511ce5ccab98c5770b92055c07080f32e625cce27c95fcae63238496293c91be95cbe026807489174d8496285c90ae21d6c298848b27bd4b1e2788415258e17aaacad595175d5cb62e99708ae57190c3b05595ab2a37f2b94c3772e422c2cb93c92b073a4daca2157258bc61ea45b48366ae47) (ReplayFast.packedGroup 6 0x4f7c46285852d9219041b5837b0ec24ccca6a87490d921f9ca6083b92ed60fdc860888d064e317aa91c1bf01e6527cb8c837b2ec952be079858528ca5484b6688c50b0a5b2432080f30ba65a749e2c7610c2e4f12a32c0f3118a5bd4b8c803b07fa04ca9efc0f3118a0cec099806f00765bd29bfc011081111d620a84f30cce15c42ee81410f46537449e893f1282250c9ef93fd121e214c23a844b08a210bc2a6937f02d1501622e845b043e4f2602094aea78f109c01f8156a723048409196dca6cf109c21292f1007618dc10f52878e5a1f92939c3291b3d49be3b687a3073a24e2923c03d260948fe2328688a4730acc4555237807a5df2919c5ff0c021eba87ec0d905e9436e12d905e99031c14244837b07fa0fdc63f8d030d5a49cc905839505be32020dfc1bf0f2d31763338c5ca1a75abc3a487610bfa1df23a7c74f0ef9015e0e581cd00ae4d02551caa325e25282846c0932dad10a622e8ed508513e1e3568f6785c602348214ecf810a0902736c4392625385e97285ba9c2749bc0b390d69a771a6c11f4cbf8326065c13a4c819c7a0cd46434c7f86f61b1a0e7cf871d9d06fe0e781bf1ecd317616d891c98ab0e741d18e12985316e40ae4b45a80a24ca24cc40907fe0ebc41141bf839e12642e995972ab6122407b86cb0eaa5abc5518235103e174c65f86a9037e23bc6148b4522a2310c9b3923507f647fc93681ed02ce3f7c87e90d2988705dc54c4b458cd22a84b618b44985323bc24487050d8e18f4ac54b45989e08dc6214aa18e0a19a462041bf891203dc36587552d5e2a8c11a881f0b02487c07785d3197e1aa4382816300da06fc550878b23fe2d140678fde968b2a8cb1c845d29412a8e22d9390954312240b18cbf0e0a174c07b80ef0d96160490f8235103e01b40df86a9077b414406491d0837f1b1c1bd81be838f071c18e434980da10220e7c4990692073c1de89258b9e556a1dec7631546173c65f86a90e0a12241de881f27e617d49498557185259341bd919f0c7e385a1dec5c901c232fc35483bd063e24942ee876d0f3e24144c9839d2dfe15fc5834925954232fa1dec7631546173c65f86a90e0a03842e48489124a0ef4949923b103e51dc35485c90bba2d121dec4890b9232fc38286a90ec624942e780e10d8e423440f94770d5217241ff837f13260ef25a2c3bd120a264c1ce8b07065e3172551c4890b9232fc38286a900221d8c49285cf08120ffc40f94770b921aa41bf8993154303841dec6a907792496070836b06ee0dec3de944f0d8e24d483d88cb24121234654825b0492455c49291bc891b15c49e443bd95421e84b509582839f0d2424c8cbf0d521c1407085c9091a31545518b450f3a1e846408149039e0ddc949882307f649c4a91836702ce036486d80f9289e573401e8779077a09fca3294d0839f172424c80e1197e0d2424686a9168a1e8464081490f3a2a8c18f870509121b1c1bd8c7f075e484c1b3952304de1a6c06c86c101f250742fe8633006e073c44d963c9903210472f8b0918be4f249e394ec968b5a843dd8b45190224c447594ec98ff1c14363837b104631fcb91837f0752264cabc954b1de931fe3828823108210141bf89931cda3bd43d096a0954731542468499197e1aa4551923924752a8e62a848d093232fc38284890d8e31fc69d83b5154649043ef923f23aa1c4491b8f638c6638d4b354d3b893232fc38284890d8e0dec1ff4c7f90464232246c349093232fc354870501c21724244801118aa31fc4118d3b0d8e48ec7b18fab076a0ebc2464fab80220ffa7b1c84106d61ef449a88cb279237ca69dc70510460044420837b07fe0ed41d787df091a475491f87110a92246c962936127921eec3d08e5e98ff004463f840898ab0d243b1448d98aa12343d096a11c65123662a83290f425a845a24349893232fc35485d301ee565c2c08235091a55341fd8d3b1ec60d24904927102ce436c87e80cf1fcd0d2607b85d328ee5dcc13f8fab2ee64ccc354815d028e08fc1a44f6380da1232262c4c50b7534ee2e985812a9a1c1424486c716225abc31e86c10d3609d403688ee891b08d440f80f7197e1aa42e4848d1ec634ecb57923b11de455c880927102ce436c87e8fe7024607c454c510186fe264c90482e7189d34ee7b185250ba603dc2ef8235103e1b2c26d848d1a7632fc35494772ee609fcbb993330b925cdc4c9839d02ba051c11f96a7193d3d8e29285d301ee177c11a881f0d96136c2468d3b197e1c1424486c716224c1cb57863d220134ee65f86a90e0a12241b5837706f6054c3de86c7126a22d469d874b248d34ee35485c90b7611d424e974713260e740468c9e891b174c69d94771a7608d440f8581243e1b2c07780f70ba632fc35487050b92058c244848d2d5e06fc7b183ff06fe264c9438aa12d86582457b41bf8c7a467c360842907fe184c22d845d037e0092246c81f197e1aa438285c909124b44588933307fe0dfc4c99737233e123413d824107623d6e57583291b41123665f86a90b923d6c9198aa115ee12348285737a66656ec0ae8147047e5a9c6594349ad4e0d2464f4d3b846a207c65f86a90e0a12241bb837b07f21b1c69d9247a412032483d4d3b8d520dac3de8935116a1c1424481530d96136c2c0921f0bbe03dc2e985250b924ccc3a595bb0b76))))) (q (q (q (ReplayFast.packedGroup 6 0x136c410881f0bba31cc07084852d86280463a87530cd215c462a86a92a965a84482876f0f423862500d5a91bea552c70344858bba12146378a010ae23154b8289051bad31cea73977903913156707926f1b6528066fd8dcd1b5615ec93747ad8c261b0413b4485ab5237442bd8df52d7e381a0e4c5cf2ab607221dec6010ef9086e0e9843b0cb613620e4c91d0b9e16242f994e71042207c2ef821b090a03b407980f103925b0c1de812700ce11943d68f1d02c60ffc1ed919f004a029c62a49e1a68207423d6c0e10bba12241bd8c7f1cc231d4af186690f5911d6301860b0d050ef6a73881f1042247410d848501e6173c2c485f309b603c40e496c302760ef424496f10b1204ec08585cf29ce2084221919f28550ef63b180e10bba12241bd8c7f034e398463a95e30ea611d4a988327077911d67f3915703e248ea0e4c5dd29ce207c24280f301c2086c410891d039203c44f085cf0b1217cc5008c6f0bbe049c344876309120ffc1bf8c752cb2013c026851b08ea17243548c73260e440491a83272e9531ce6398e131b5e15a223ace0f1bf236cc23a8dd49c27454491a81d9230936be87a8c3d0ef931ce7ac8f4d03d63caa61ec5fd1c69280607980e129290726a73881f1042086c24280f301e22784344891d01da03842e785890276042c8cf8a01187a17740b183ff07b6072444d8c74987b064c98286032855280607880f301da038450094af074638224f0c489084e1a2407085dd06f631fc0d38e6118de31d4af18c72890b086c48e85cf0b1217cc26d94e7026e04cc08584852d861174232806b118a055c410881f0bba12241bd83f918fe27847308c752bc619a487d49e182c636bc3b1848913c2578c61e87529b5f02ac05396b50042511a61ece13245a19a4aff878b24e230f24f0c9e121a912160ab94e71042086c344848928ca162409b810b0266207c1bd83f918fe01d401d84850912578c55087ac890b381c6fa8daf1c1232b46e8839d24cd086e48e85cf0b12539c410881f0bbe48c4242821b00de049c78e806501e24f149cd4f1d8c1618543be96f68437121448e923101e212242e7858929ce208440f81630276042c10d96c3233e029c1ff83db18aa110ca154c55832a46d2527c6150c221044527421b8b1204ec08580f129ce20842e7821b0cfa4e6c302860d0d0119f6301860b0d01086e2c4813b0216159407894e71042207c2e785f30436467ca1583ff043a10441ed851b05720aec26c4485a462038424493df29ce208440f85cf0b1217cc2ef85dd06f631fc0a98485024e01bc032851b278a398424195e3213a1eb433e85bb1e9e032478e47ada0e603248ff44838822120c9b2467d8b62562a33bc6550d01121691881530912539c41083f906f6247499480f101da03849ef87630b9e16242f984db103e177c0b1813b0abe159c08592792d865014ae2867d0cee4bcc3d68215032a074c730947d090a1e74af187532d42383c6d98def073a42323a9cdfb1bce31548464485804216ec3a9848529e551f6053966f058d49e6078851b278a49e49798215043e195c34052798216157c301923326ca120c2dd5231a9ce162409994c900d201bc41093c521a9384e709852f24f143562219446923b173caad947d0b12539c2e785f3103e2084a789231021a0cdc09d805d01c24f3426d85dd02c60ffc1bf83b102ba051ca578c750cd22474b61806708ca53041b196d521aa5b6248ec6690ec61a24b8182d7123a480c70796098eb637eaa57ce071bea38242e494aeabbb051c2d9810d2dd65bdc49d9364a92b37d462494951ba151f62c494e70b9e17cc40f882129e248c4078810d066e04ec0b184892a4a019428d83ff278a0ec4a3e815cab1719549198680a8fb051c96580a524db182c207861108225a5a918c0f101da038419b93cd021a04ec2ee848906f60fe463f90c1009a49b40d38e612cb2117423295e318ea19a4639d47d18e531d66268c45120a313a639d235209e125c9184c6f8cce19a46378c73120a31d2936c10d027601742ee84892a4a06f41058e612bc65c0c84e926d07320e946da509d8cce42746e689051ba939867308e06aa4719b46e7549580c613d4336935e8a6f17f429b53c58c0a18340ca81930d02085a640c3271b312236700888d278a32040df85c92ace548c0708409063e0cdc6cc8df30ede15c4a4a5583864e0b548ea557589b21ccc26a53c5a78a3802aa6c08d20f54f1644681bf278a0cdc18f85c91902055c0708df31b3215c43b79574891717740a087a109154f1664093c509320f749e28e430d5222346408df31b5a1e84b8b96a0a4e30e5493853c5911a559c2e48c81037e20749e283ff06fe0ea47018df31b32510c2b8893d127e4b14475848d0a6250240708415188e04cc0378dceaa4732040ab54c1809202929e2c81d111a17749e2837f1c0637ccbb88daca95f510c2b8976ea78b0ffc640cc81111a1d8c7009567210203249084c819c0222343b1837b06ee0f7424495671902390c63f86a92bba4822860c31b06261dd417a4c81903a5d92446c1bf2e3212240df888d295e0f7472188c50b0a5b2432080f3293e1d84a6a874921820fdc6d687e72a463202860c8c50b0a5b2432085d32d3a03cc09981370076042c2e993c498bf0ff4b8c488d9c0206fcb8c81bf01e6527c24494af2a46) (ReplayFast.packedGroup 6 0x536ea6d8534a95703cc09948e591ca17aa9c4d38926f14fe62ab94aaa72319a49fc4921a7222482a01d4030fcd5c0e9e0834e885b18f4216432f95b20cbc61f56ff80ba113ab7cc835274914e601f8538ade3002455756dd843a085433d92f2adb33794a248dfaadab224c4344c77801231dab66c8ef04fd24e63b68938920300f40d348ed91da2402b65c32b065a2a62021c58b01ea010ab34c3912cd15b260f09646ad7f00f4bb956bb80123a3ab5ac43109ba1132b53c05303a14f66082839f27b15a8631e863b270122fe36988be908b049442293eead2f31bc319963cacd700246dc564d8cce19b4633563d8c0e1b0aac4c1492b1157763b79732ab670cdc1ff55a9927e23ac3c8558b8d360d5aac4c3772aa55606a219371091950962ea85b7284a4b2aaadc81d2e4154c62db815caa4f1a9cb43825704c6463aa8cc36f0f81542e1bf836b07fd541e49a88e709f953ce3b6879f27ae27cc24796fea9bf15c4a8c54c58eb606faa5dc57b2d7d2d165a287bca56315ec958402b8056067aa5bc43d25b152bea5b84aaa92b169495b54658eb64deaa26c603004950e62819400a847173428a85f2846308c4a604af781c2552a20fc41515ee48c2021c41f1daa57bc02154059ca21bac992c50f0b4a169c26985630fc94c5658284dd160148c626e94baa36b0384246c5c709193aee20d88c49c3f14544124e1ba9ce0cfa468c57b0cce10c429188d09c2320d42a44d458b8e4dea636cc6d1d7619b463c4c6d8cd2199c6364c638b9a141cb5d9436985b22744804a218a0e17ca0e4d52103925c0250fc37d14331af425749f58b8627ce2bb9580917f1c9445f84bc9223114c2cfd44702164b722a1c81b2435071e3bc81c6898f178c3bc810d29a2131c2b444f3921e24ca0dfc4f31a89040e192832d15a9002691881030b1200240798489118a173c2f993250c8210a409a810d02660c7c3aa841302fa136ca7381bf12225b2c0ab813f02920dac2a18dc11b4636dca6289310d3a37122a1c5dd1036143cb7c8dc50b922da43df892b126223ac3ca85430af6167c23b8e7a922316240798489118a173c2f993250c8210a420695210b1204d40858910801306fc0be80091b790e261c283891b1924463b08617288d122e1958c44885f0e8c7084009885e48c408194e7037e20940df817d085e2444b7c852d2462040c2c485cf0be6046428b850f2b623714616848b127a4ef44f989f51c3e002470d448b837e040c91885890b9e17cc0be852d2b62371426d94650916368a488d231020610bca7381bf104a48c4081810d0b124c5418f813b00ba04dc070817d085e17142b8852d0b9e17cc26d81bf0a2e143cad88535118623249ad88b725c224c4616891100ca286420a844d08623a6450f8a2118c528662e2857101c214d49ad89311d06286450d8c63a6924d941b5919e922336dc8da891118c54c5698a876d246205f421781030b12173c2f994e7037e20942b8852d0a2e56c43ca891b258a501420a8db6a62b05f421781bf1b8d30b628b850f1d0a3a6c20a91b515ef2414a02482d882a5012217c52d037e05f4ad8817d020648c4a73881b0b8a148c2c485cf0be6136c0df8dc51b821aa46a2842f1b4636dc57b96c308ee36ea217d231020616242e785f309b606fca73881b02fa30b46e08d451b8a1aa42e285710a461774a32891b1b1e1dbc08293150f2236dc4168c3f0cc65b0c217806f08de36ec2098477289a50126a2c5c5082a199c91a4c6188ee48b2616c17d020648c4a73881b0b8a15c429685890b9e177c0df810d0ef256c4616831f026e04ec07095dd0a6a4d6c4988dc51b821aa4a1187bc985b06fc2968103246205f4ad8810d0b8a148c2c485cf0be6136c6e2949528721aa46168da309161e8457b891b2d4211dc2a480e10cd204dc19c8c60985b50e43bc87a9078251943f6891b12161b342a4943f0f8a19a416d8ca124263514a928c2ca92b06fc918810329ce206ca3ec17d1b8151960a48571258a5d04ad98ca101c249e2630cc612d86318a081c17d020550162b885c50a614e6e19c8c46a66f01bca9353158ede0b9c33483270f314bbe3348e42a4f30de40af52778ef20f04a6852358af648d224dc58b01e65484b6688c5081a126a938cdf30eb6380244ac89507e922c63b795428f0b1054927449ba5964f92081c1bf1b7d04062e483710f09022e2e4937a8113174c2c2970c801317142b8852309c611dc2ee8431082a46d445c88bb11624b14469849b2b120404081808b01120022918c1bf2461499e2c3850b0be148d629888c9258a4b8448d92eea46305f488044878d4a121a916c4e3097146d627a847729bd44060bb8ad8a1f71d6c68e50d5878a541a84ec58126494236b8d8e06a0e7103c98a4fe78652363a7acc14929153d3e28584350b0e542c93b4f2b8ef20f2c3f64e6d8ef20f2ca8f4e619036547a728c81b2abd38d635487ba9c331de43f248d591aa2132709c81b275d36be122914c96d31e7c3d08e50827b2da409e4009801220f40714c75864a552a639c76f064a1e52637c6330d01317e2e4974298ab1d6c3df4a018eee1fb248ec6ff1d9e051c2dd4905917a2322446c5ff0d76090413c4753a51e0562242c5fd266d07260888e6c837f06fc44694e70b9e07241fe947729ce072462f833b063e24742e785890be6)) (q (ReplayFast.packedGroup 6 0x2882c18c90d0d8d60be19b93a2b05b20842eb582b86524e92c14c55727e5609e410921a91170e6c8f9888b2a1d5c461db83fe89e315d42788c5f25834b04afe51f38f420dbcb8851c9a39247cc1fb91d6a3e747cc8e4c3fd07f24722c12c6d708ee589cb1a53e7a67616e447d534589b617da2ccc5dd1176230446988550b3116862c481150bbe1de41e688fb0b425e9c9a285b30be615a426493e6a86b1624a1a5823af82237a1dfc3bf285d608608a92a0b03f042c03392c8b03b513ca0e80a8b0371ae430d57f18f3e1fcc3e548d78816235abf7c23d075608fab28c63708553aa62c485f88fff1ffcbf797f110221fe47544c2d985a105a98ece0d2ca2371a86ed0dd144a29944048a629a9f353c98e8d7b1012352298ec80f100e35326a7cd871afa20546a7419fa63a067ac0cc80713e9605e00a800d00e96056137966cb0270d04b48c12d02ad58565aa8b530fe22d428bdc015001a01c213ecc2704fa5a44b0a826b04aa400a8a1d1db2286075c8bd44678262119c03b446188c21a22434c62f0062067a312c625033d089e4348871000b06e40028226b0230454bd685b902e9603e37593b329f160362c59073004a019c235580b86f64dcac04c8212abd15161db8544b00f580c48284b8b00b4eacb1a58038b161754c00d3652f715ffe19b9666affb4b14be757fba6ca0562a69c13729a604cabfcd713118a190407985d30b0a04cc21486ca9277178c3bc893aada703cc9fa549f81e6527a417c4e12da51d761fb833e81cf035c297874701ce20bc3ae57f79942060c55356b983065ae2071c0d701c507b60ed81ed22e55fd6b718ba302fe36fabf9c7110e2e4a423ffc7ff2fe6200440b8f06afe73bfc4018f0cafe35fbc75787fb1d455fbe3fe8813102a3c0a3ffc7ff1d495fb6bf28c65190a204c6414b6f801a2dbab6bc4e12dad38f66268c4b1892313cb598c4481b70bc499480db0269215e23788ef113514de0e8853710ad38e671c8e3cafd730f499c57b187565ec2bf4c6cf2f815f9e0789758afcb5f9440888071919215e42b81d10cae11ba5b7c07f2f2d2dae5b98b6f0d522daabf2cc8b10163242bf1cc230fea3082bf0c8ef260a18e423757df80fe090271cc807100a38e2beec21f042e01340e957db900e1fc44028f02afb34c1c13d81a6aa8b15c42bb8df2a2cf1db4aa242d785ae459a27ec5770cce13f49a78790afaf04249c6544d8326513498257d5807206b2be8d7d1285d5f4e03f8238afa30eec62083bb2f6e380a620c7fb100e383a550caa1188219b46e84f899a3a344c3d18f88ae1748143c5921081eb161407a970aaf9f5084b0157cd9c16203cb0583bb1b855f2e9d584bca9fb0504082839502d128662ea847b0a122862370c5d50dc1372627c84ff1b9109f688b827d184d45260248073001a02a2133c267229149f693e94fcaebf08ecbaf823eaf93173caa057c78d4608fabe2c17f17895f0e2f281432a115f0645b936b09755efe40f8234af7b0cdc9e657bb8b9e5562bdcd42f2a820fdc9a942ab83660aaabdbc7fb0fe2380226bc4d309ae10f405257a384da5e8abcac26d034d5896891913b03c6441286dc14302e1099e133962504b2436ab12c26720860994b12426784ce09a412e9038a2934524bca900504d65892bcac2612f294526897901304be4522a72d34129c95ed61ee8103253d0c163b88304af671a8c11d57b186ea0ffa3b3c5250a521d9abd7c76f064e4f62abfd57f067d55660a19558af5b1de43f644bb897a12ec2a59474af574cf43bc82410d461f922ccc59902d15ea63e893ab097d5e9e0848172af4b1ea43f257a386a208e2007c00f001a0d54136823f0c1e0bd21adc35b0dfd5e86137977caf3f014402a8569025e0cfabcec2351042060c65057998d4a08f2201c81f08055e3e6a7880b1a955d96bc7880f2f3159a62e1880b2a315736ae6833ea6c713849b14bb7acd22eda267c5b7099d54761dc951c9de715b477956b78ada5d92761c5771d85580e2b796b69d9f1a9476754cf8af6533aa2ac5db28a952ce27794b2a8cf103cb0154598ade516229fc4e90a7d43de3b890f6a29f043c8a752ab8bb64aaa493c56f28cd228e3bc88a2914f1374453418f831e249aa4ed49d0fd55e6e35e84b08a271af428984aeaf333ac44018f10af2f09ec9838274af2b098c80557938c7221e2854c79f0f813fce7f980c5215153be3e8854b29dd5e46758880b1d551ffe75987ff1d555e3e75987f51d615e36bc68e0f10163822bc6c7ff0fea381aa8ec81d2a395e2e00d8021081e029426a413980de04e27f3cfe715b15bfe33396fe8273162cae28138af130e94a2157878eaa5c4cad855098a4e5422bbdc0e124f1196632c86fcaef312c4256847b0a3d4a1e39c9286aee3170c9a4576f927601d2bb6d2a315b149e60a49278aed75d2c6cf489f907a227abb2c5bf0a6154663d086ab2a315d4e23d8509095d5d4617082e5184d5d1e33f8468ae8711ecaca550d88f65432154c2db01220e9436882a8a72f01849cb57418d560b8c39357378baa1afc13f864509614e763ad87908f5711ec28294cc8dcf20b475046e18a1211ec37385e1086a1b843d586b9083a20c23d5c61b0f564e72b99c779076a1faab91c2230551540e23d85092a055c6e4e289c92595223613c873f056e2232b82d7031279) (q (ReplayFast.packedGroup 6 0x16cca1a94e7103648fc40f87ef0b12179c2f187c7009201f40528075096a132c28384c9050200e419587dd05660ae42b4812b0852122c82091cf22da48048cb81d90c9e1a4c12786dd1126089a245c68b08a6002462581dd03e6458a229cc6d18963b7c3358ebc885344b489191030d16079c625800918d90cae070952f1e561fb419e941281cf039c19580db8b9e50d42c480f32e26575476a96f5090a1d2428380da865710a4014845329ce207c3b1862501ca10a40148127025a4b5c3a6875109160cac3ad8c4c8ea302c481b474d903e2f2a317c66b1ba518960738429005250d4a73881b247e16242f18f53240643c4078812725ae1a2c0b391f10fba15a4027807481cf10a4014943529ce207c2c4845708ba23143b180e7054e167e0589046854f03942298127025a054c153445381623fea073c589286a11744628457085200a4a73881b247e207c2e781590ec6049c09684530b3e039a153c5e3243a1f742b48f4707d23d22073c5e31ea647543ea85690b6a1f743bc87db23e2039c906816707c60a9c5c9459f8bc6039426185690fba02c481b83e32075130e0588f1a885350d4a73881b247e207c2c485cf009210a422b845d0a16231403e876302b2049c0968453014e02043ea8f4d1e8e3d4c3c58b9101c9114e09681270bc64f7447d92a126520f3c3ee96550ad23d147968f4d1e8e0bf4aff44298092596403a90ef1daa05643b1814321e21a2c0be80e480fb01f40a180a6878b46548e191e9098e45a21e0c25722210e0e0589042825317f4b1e40e78fda0b2432e88488053178ca73881f01ce00a485786f50dee1f6c3ef90a501ea3c84a1a858901c615a409590a107c6049c06d876321620396ad88dc281c7115c027843e81b7173c2c488c5243e575476a84530c2e167a015c10b288d00a6073828129ce207c2c485cf286a1b34261802b216212143b195f90a5a231407995d50c821d243a6909f00523b542148507122100a684180d702323dec9f5813300520754072883b107a218c42e9647211e082410090ab0c4a421a015c0e70d9a130ca73881f10361fbc2c487552e26249c1c18f812f0e0f0401583cb266a49dc85293eb07c203c407690a329f60df2015cf7b0eaa5c4cbc380e32142036c07080f102524b5c01540db81b604d21e0c58901ce1d54b89838329ce207cbc380e321423e04261812d2a5e3cac1e040e3864a0f8cbb583cb214900ae36682812ed60cf43b781d501c6423c162964710ca21640159087041e5e848558707215900ae317802a81c70c7c10490ab0f1205f45d595491765036e366828102320434bb58325214204a4095833d21060f147bd80db03aa00a484f80e3107620f4431885d2c8e21a48478201210d0e0ea73881f070604245e544c3832a065c16243c1867a532403494468707539c40f92d7179503d67bd80c31fd9039e2e780e702920f040ae40e79e42539c40f881b0b12173ca1a85e3098604343bc968b25ae15a41c187df0fb242bc07a87630ea242c443d89270da62f2cbc380e702fa13063ad8baa81cf043479081191bde10f426085bb028e4b2c9b28027210604dc09a8307007600e484f90a7210e18c40734bcb9b862e460be8bb0924f4234702487b832a065c8478299212d1d463b190b10cb3348c1c2d0fb1a490e0e08692d71e42429407a876321620e0c1c295b11a990e1632c90fb1a7e0e145cd46599a820e145ce43838cb20e341c18bd1179e1d6c5e54659ab62196207ac10d2dbe4f3407980f506725dbc09a465997be0e6472744c3a9ce207ca6890a50986428c1f0815701da03cc1788763213e42c41a395b11b61130ea73881f29a23c8440d85890b9e50d42f184c3215e1d44847887b0b72054c32c487b9e42015ca6890a502b203b4079837d05e2427c43d829d212e3b3c13685bb0d46090400a81d32682195c0948127043d21ee3b190b11fda21ec17d90a1025a249a3a8c5890b9e539ca1a881b103e534426190af214a0a8c3a8815901da03cc1788763213e42c4180887baed634ca3a8d4e7103e534485285890b9e50d440d84c3215e0a8cbd385b9028a1fb43b982f7213e0c04695817d1721130e8528f210bc61f5c2618145028e054c37f90970cb2423c26382f1213d19662f195eb2992015a263c34d098d130e79081590d3e16ec994891d0986427c84b86fd069a196c84784c7852a0c0469443c186d63c84a73881b286a173c2c485e30f5205241bc85bb02b204f41e0887b215e1f7c26183690ea24a621e0c5e3021a1de41e09277098e15a434f8658a9a3534496b83d0a9a3043408483d0a4b705f45c743c5878a0b24a689413297a081c19e487ba1460de43d485cf0bc6052479085bb2a12539c40d94350b1204f484b81591fda03c443d8483124f030c7bd448381da03c4096806f00ca4f14012848308fe146a43dcf2100ae069c84790870532093c64b486f8da21b5c67844c582d6131242dd33d2f664ae43f243598012357a114c2290f1a1e1c92c4229a4ca1e2c92d4191900a35f2003c0d925320ea417a4003882a249a000c00310de08a400080070321000e42d887b000504f60a48359027960ee1aa82f48db70a3c36d527b821249eaa48c6d7012a52443e557cb8d9e5f2ca4158398d9e13bc3cf943f121260de45b936b25d2152c3e558358d5e1aa467c58338b9a) (ReplayFast.packedGroup 6 0x294a014c5890051036e3aa971301c9010e086831b027604dc02696588057025445f4029918a03cc06d8421005604d2000d4e7103e00a400089c500850006014800129ce207c40d87ef0bce24340e38dc300fb01f46dc404380520004a1a94e7103e206c021850701ce071ea1783cf1b820b6c68a40e79b822e8c6e180e705b6071c99a8d14838f0b9c61f40e781ce0b8c16d8ca124263452073cd8f1b6e36ec6d1876f020a0e542bd8093028214fc0b440438052539c40f881b0b12173ca1a851b0086370ca738029103e36e42f394e7103e00a43f7807d80122e8a021c5e3028650bc084816d01361f7404f96f72ff500a600082e90002539c40d8029285e0f3c16c8d208053539c40d817d175d000600094e7103e16242e785e30086039c3b18029024e04b403e840f0a4e1854208968b044e5bdc3ea928f23aa1f740a991c52dd247c417d89f680fb539c40d8001008601bc014812d278a049c076858901ce1d8c0348065103e173ca1a85e32596120c03e8f5323aa16ec0e387d9255e47c48e283e305f6363a03ed43529ce206c01480430002120c076806f025a4f140348065004a4b2c09380e10b12039c02e84db103e173c49380e500fa4cd447d81c709863c840be80ab174a141c96f8ba726be2eaa0e3c5e30b761f543ec92af27a501f63f785e300fa1f7c3ec85bb1e8e130c7908f5102fa01fc18e94b52586071c192976a838f37b43698d2280fb4a8420540298b12539c40d80010086039c3b1806f00d2019440f85cf286a178c0ac8157028e05241be81c7288e2fbcb7e86050c1a06540c98613278a09e4215812b06721b04283807d01c65bbc01487dd05820f140fa82a70a5e275a0fad1c5233645c426391f0838f05240a1876300d201942f1968b044e071c8ea812b2dee1f748f8971b071225da0e3c9bd13ce0c94b8d40e780de036a021c00129ce207c40d85890b9e071c073921f01e65c4caea94c902b2055c9998b110c2e051c0a492cb06fa57bc0218279126e090410c82ad05621152073c0e729ce207c21e81f501ca05f4245c4c117651156a5e93b0887b539c40f80e7179510e682180c31f5d10b682280c31f61089e7c089e681cf071ca73881f103616242e794350bc6050ca17810902da056447d83cf0fba1f6409d82270a16039cbcf85bb0853020405442278212050c0b6942f01ce131428d41c78002539c40f881b0b12173ca1a85e30a2257cc0e38143285e04240b6815911f61f743ec813b01e203b4b7b80e72f3e3f0a0e3d4350a22539c40d8227038e24dcb8941c7838e07d63b181f4838f50d428380010b12173c0e394350a0e0004a73881f0fde03840728225005202ac99a840b82fa0c765cf95f117662ec463a8baa844f539c40d94350a22207c11380f30ec609f40fa80e502fa4b7a113c001286a141c2c485cf038f53240ac807d0639019e0be898480b359e450d400180ce539c40f881b0002162419e813b0212042c2b293eb01e61d8c07894e703ea0394113890d2fc214dc02c8f8b1f263e940be81d916c9016609d85650212089cbf081c71ec6030c02c900503e240da0e3c13b0aca0424b498857085a01660be80c316d6410a000c58929ce207c03393eb01e61d8c0fa94e7103e162403393eb038e03b4000819301e25f84839814711f650d42858059079602ac18ec029044b02dc0588f6c80b31624a73881f00ce4fac07980e5038e05f40788001035a069c07681932fc241cc13e881b124e4c1430085cf233e0de417a810d02765e540a388fb0ab6243430e8243260e23bc3bc85e3063a016414082250162030c0148faf057a1c1c7d84225a07a410c81290352076102c5b58747069a199411241c7a9ce207c2c4806727d603c4000810d01da173c214919f289a467c98286010bfe0574bec8149251e09041e581c68853539c40f858900ce4fac0788001260a17f4079876301da206ca1a81532f2a23ec073832b085210fc02a80290872167a214c4c92dda10f4a2640018b12539c40f806727d603cc40d8763000210a40a988fb03ea10e607282278d12089a214d4e710360004344858900ce207c9f580f30ec6173c0ae814303ea0394113c22704fb41040618fac844f05f434540018b12539c40f806727d603c440d85cf286a2434000968b0ef204342f180e702ba0cac22a8147087250ac3028195032e184c44d82750d8209f2000c58929ce207c03393eb01e61d8c00081f5a08e030c7d94001a9ce207c2c4806727d603cc0729435021a1de42f180e708aa054c47d80ed02fa000482090051eda07d45b240018b120cac21c9435021a1de42f1845511f6142c17c85cf29ce030c0588fad1f1600a431080a7015601fc04083cb1f3616ec7d4824f0fae4abc7d88fa30d260d3400040e79e36030c78a40678b9e039c07081590b12039c0709435044e01ac033845729ce207c2d9814306565b94b8d817d12ea25dc015432b8bc65a02113c0e701c2173c0ac85b329ce207c2c4822700ea534c49d833c844f089c01494e71036039c07085cf02b2050c195868b103e1fbc2c485e71daa00ec245842908a5122e00480b102fa40f474e84151d0110a6a7385cf1036039c070815902860cac34582270052207ca1a850702fa024c74b964d1cf50cae1138029286a539c40d923f01624102113c0e701c2173c0ac8143028e)))) (q (q (ReplayFast.packedGroup 6 0x13fc26d88970f2a042496b808f285e0dfc9aa893f128223ac43988db0aaa162c6e48665286e22fc65148db8f2a1db406f87c702124b5c04d84210bca3c749b297b926a6175418f94df1bc5225e06f879502124b5c051808f285e0dfc4d289bb03122714b5889bf26aa25044a1887311ce0c1c4eb961109fe13e406989cb139e1eac33286cd2e462662183c5d301e61614bdc40df9076225c06f818913b9037e44b87951076200c46d93590f2a042496b809b084220eca17837f028627b44ef8dad26ca1e8c9a981351bfe0c7c183939b2da6037caa28025127201aca9149ed8312225a46dc8970f2a042496b809b084220ec40188db26ca24ee0c489de9007200c3fe8dfe91b7225c41d88db031237fa46dc58b112e20ec46d81891b9d236e44b93590f2a20ec46d87a3031236b246dc795285e0dfca6e8941121e21cc2c28555112e4d64a1783b30f2a042496b80a31076023c1bf81891a3e36b46f982d911b627b46ee893b1bfa199ca8949ed90764d646d696c51c0124ee50c837d2ba5236e26d850109ea37f46ee8a19286e32ac45fc6cd2e45225e9ac942f07661e5441d837f1b7e368c3d18dc30ff653744a188e7112e16142c58dbd1b6e13fcb0848978f2a50bc1d9883b1b7e042496b809b084227244e293651b861fec2bb93591b461e8c1bf814326a604d418f8339060e24e461f80df0cda00940358db68f2b236c3ca8dc7282a22fa3cac7950b16042496b889701361084051883b285e4e344f68d2726ca4d4cbdc83fb00da383c2e98e0d189e58243b197d12e9922fe46d879502124b5c44b809b0842271445f48db8f2a042496b88970136108441d83dd031227747019365282a5b923cac897107650bc3ca89ed13ba0eec0c489c4912f20eca1789ef13be0eec424c18913911e5608492d7013610849b2884911b650549ee942f0776042496b809b08424d9444b8795282a50bc1dd883b1276170c41481891b6e363c6e180db0aea13fc3b789f5063e4d4c2aa85851b7a540c9638db892770eec488489791b650549ee942f0776042496b809b08424d943ca8897122306246e24897a85e0eec9ee94150f2a225c482c1891b85225ea1783bb27ba50543ca85c3028606246d197871b6e363c3d084ff0ede58ac4fa84fd11c20c7c6e0936128261bac3df87e506d6507a3cac10925ae028c41d942f06fe373c68f8dbf1b5a36646ff8e010af60b641b6876f064a0fd444b88eb0f2a1d54b89956691b750bc1dd883b10ae37fc70088091b7d215ebe688071b8a205470548499076380c6eb8e0f1092201c70648499076380c08492d70146383c2e185751a4e06246e3884905b60b3c16a8e091966313c50c93df10ad2126a17810925ae20ec70180a31c1e170c0c48dc72d6215d404d814310924da4ae988579bf6379496396091c1921266da8d2706f60fe411c975b196520ee00087df1c1e162441d942310ad20ee41d88490fbe173c2c481092e1a37e241dc8491076539c3f794350b9e042496b808f285e0dfca13890d2d865b7c6fa8ddb2dae379a424c849284e215a04cc10925ae0f2404c809d117f4d94b7248a9a5ae179400d80211e3a0f240544849a86a2124287885690931f7c2c4810925ae023c42b8dd51bde508c21888491bc521ee3d18db29077382c3efd43509b6173ca73858902124b5c047942f06fe215ca11850f0a2e2084b8687df115221ec18f935301c2560441d8de0915350d426d85cf10ae1624a11850f0a2e539c41081092e1a1f7c00092d7011e37c46f28dd70862212623b8849120a48b23efcdbd1bee1f7c6ed487ba86a215c28b94e70fde50bc1bf887b1ba615c4434487b8b1204242e78857284650d428b970d0a1e136ca7387ef25ae023ca17837f028615bc4348de1284220ea434c75b0eda506242ecf471e8a0bf47964857a7761b72424c5cf02865f3a41ec535105a1e540708dcf063e16249a947df907a20242e48de71b9a10c423b857b0fbe37ec3cf876d291e1b5c68e88492696245c1b680091be636ac5d583c3268d21261bf8391285e2eaa3efc809091200046f995fd11be238447188b726c223ac97487df18e61b346d592771b2d20f62e4875b1bce373423b8431101205f4260942f02124b5c1bf808f097222dc45e88df128258b4a2195670002582241dcdf71bda374c2188477300d1f7e0458d451bb51f6eb1686d711be22dc9b5947525491f56a94949c8f13173428384aa8ea300e4099474d84c63f2a3a4c4152d691b76a73800110491a2e2e084df304900a601497128ccb1754c054625a94e04ea30bc7ef29cd18361cd86d70f461f4a2cfc4cb06c515962ea97088a6f1754a9884b088b315a422c813a898f5b1cb9f40058c9e1a4c14c8004888b06e446d866e871f0e3c36b87fd0eda11120e6c1cd2cc22802261c5d1083612a20bac3cf01461fb42da85b909b215940ba44bf8b8e1d6c9e1448390a222f442785dd0862025cafa84be88ab01bc96442ab85aa0aaa0e5c053055e072a21ed791100e2044756442182165232205d2e50d364cbc11f43e38a3a14ec28f43c589de4d7200fc019003e02a2014d4350a2216243b195f901e600a430b95d486d32ecc1b68ba0833306640cb836887131dbc57b431da58a1232160c6ab11510a9e5d28415175507d60048bae838f17142b886a90eb6552caa180e781c2) (ReplayFast.packedGroup 6 0x277c4ee8de9296a347c0168dbf273e5ac49c68d991b5a380c3b887a30dae1f4c4a088bd10e60aac623806d08aa373c06ac43109d212f2016c01f107600b470088091bfd00b600f883b0132277c4ee810925ae03b407894b51a3e03cc6f980d31bd250bc1bf814301b6373c01684db09c637742ea887b083a035470186d7071e0054494815d1c021a9c1b585c70f3e1f049ab87ce871f162c68f8de913ba02a48398049303e11c418f86631bfe55141c740d5813220ec00f80f301c21672016c01f1076380441d80d3003e37a41e984330a96151c06d809913be277408492d701da03c4a5a8d1f05b203cc6f989db01c2023c2e387951c061b5c3cf97c1292220e4461847708f214cc29a862d0eb2235c017802d01a91e5641d809901e6007c6f9854b01b6373c08480e1282a36643ca954b1bfd1e5618f8321259201bc62343d3803e20ec04c810925ae03cc6f980d31bd203840478795097a22e496283d31c011e5641d801f02124b5c0698de913be026407680f113ba52d468f80f301c21b5c701859da82a36642ce8e0081b7007c41d809913be277408492d701da03c4a5a8d1f01e6034c6f480e1011e50bc1bf843109d2036c6d68e010f42037c70194151b3216762ce891b112d16766f992c507a712346ff40df8dae512a06dd3dd26b2380c6cc86d70ee2526425e401f803e0264079883b107a007c06f83d309da58440c4809901c2238496280db1de5007e00f83d3013203cc0708109271a13b43ca8e0c81bf0424a1780df271a16722cdc4772db5037e42b942e803f0f4c04c80f301da03c4069810925ae023ca17818909da007c2cd89c91b7a52d468a86d701be608cb08459b8b361fd43fd8e0a8b3750bc1db96b1273e0f4c276809901e60dfc2cd8df71b6236742b685bf0f4656722cdc4ed0f8e15dc8b388db1f12164627686d729221f442c89626803f27141db801e87a7034c1e9859b01a622246f8809901e6379c2df856d285e0dfc9cf96b11b2a36a43b887a31116245a2cdc0d3111237c404c89d513a603cc6f385bf0ada166c6e580e109b613e46ec887b082614cc461936b031236ec9cf96b11b2a36a49aa888b8fea37ba444c0d3111250ba43dc0ed01e2517cc06459b81a650bc2cd887b1be222261dd83d290f7034c2cd809909fe03cc6f385bf0aea50bc1bf87c71bde21ec3cf89170ee236540c483b31b75166ea17859b10f60eec42b487ba85e167662097cc8b370264079842101c2042496b808f285e0dfcb1688df111222dc9b596330b3a166c43d96b1271a0edc4458e0f2c6a3492445d39f11165b646da8d270cca47cc659487b90f62412445d4b12c6a344243dc09901e61394070810925ae023ca17837f134a1e541dd8911013203cc070883b280220f6b738dbc8f2b37eca008e0e8133034c41d810901325ac49c68307117e1e546eb8e031be238346da8dfb1c1e15d421084e52fa258243d09611258e23846f293612a02574a3cac0d3013222fc084942f076e4e34b58939f10764b5c047837f133237a46ff8d1f1b9e36b441e87951c0221ec21895790dae1994bd48cab0b3a222a4ccc10901320c1ca1783b7271a5ac49cf80d310764b5c047837f084226642ba89a71bda36a4be891670f4613fc48b49a786fe269469197cd1b3a1dc43ed499981320c1c21080d3117e50bc1db96b1273e345c6c88da51baa374c3b88dcb0fea50bc1bf86d709da183446d9626917f50bc2c5935307ee055a210c5bf117d0266069883b02124b5c047942f06fe050c2108dbb1b7e370c4e289c913321db43fd89a51b6e026468a815909da1b5c2de88db2f0526963fd857709ca236cb1988b7117a237c4a085eb0b2253724ccc83b084236fca17885702124b5c047842101a636ec41d8dbf1b8e5054b728db7133222dc46f84e52c5637124ccd18d122636e246dc5770eda166c2c78916907b20ecb698df28f2b14b46f48dff1a3e37749388dcf0dae107a210c83b084250bc1bf81572da60dacb7381891bfe12fc7004421831220ec08481431c0637fca0a96e51b32373c3b7832502b215ec2de85d50ba637747008df3082a20249eb43d3831236ea06fc7f51b89034e41d942f06fe042496b81430146108404d87950f8e037c06989df13ba36649b287711c021e7c43d9441127a24fc9b088eb107a0f4c6df89131bba0404655837926d2225e6ff95452ace31ca41ec10910761e5406992d7013610844ef89dd26ca50bc06f887b06fe36643b88e01288224fc475893d26c24b141838df30b8e37fcaa2956729be4d24a04831f06d6311c09995d300de20f46ee487baf6e37fa069c79501a61fecbe6942e81a75b4c0c4889701be1e5408492d701361084a17837f01a6363c4e48dc31b7a1dc49b285770b7e5b946db8dc509fe5cc2069c89701be1e5408492d701361084a17837f10f6034c4f38d9d1bee4d943b8856d0b7e245c27f84f91ba6236c6f040d3912e2664069810925ae026c21089d909fe13e49b28dcd11b6376a4ccc795285e0dfc43d94dd1286239c2bb96110bd622fe2e18df890f75ac43ca879f10f5034e44b810925ae026c21080a309fe13e406988bf134e345cc018d1891b7162c4cc48bf912e13fc27c89a50f2a1db406f950f117e24fc6c888eb0b16236a4d2d6b102124b5c04d84211b4a2704c018da693331754bdc48bf89f2)) (q (ReplayFast.packedGroup 6 0x15ec04b829111764ff4227844d0f1a1e0c3bf866709060e3443d88550a463284469939f01fe366a1c6c8d70fde08d4142857b012e0e3420a8cff0fe233f21c6c8d70fde486c1428097071a33b4a288cea8907235c3f7823508822e1463a841524362e02148c431050a025c42887ef11ae173c9f98559012e4a8496b808f097212f423b838d0906325c1db8290890712d443786d31a110e36142809711ae0e343f7921b19da1ff436b8ca11402325a148c86119410a1604b8897012e343414888d70fde175c66e88d70fde0e342418ca11402325cc138ce9012e343427a82850ab24e5466787a30b9e4e7caaf8cc121ee33ca29fc05f1f49120e2cc88d6852334143f98d0a812f235c3f780971942539c0c1809719422adc4048ab8812f1774148809711ae4c2c30b84830f0215ec29f86ed192e02ac3c9878f0c2e120c148853f0dda235c98580970fde175c3c085dd0af6325c055879319361b341c684e9217605dc28a872d046a2acc68c90bc8f271b3446b838d170629e421884e9012a018425e90bb1176145439693fd170242f47f784972d6914fe30b84830f02177414888d726161fbcb99853f17162e0c5bd8a790bb210c43b780ff0af6235c3f78235304e2e145c085230eb6233c461882c8a7f1fbcb99975d0bba185c24187810af6235c985878f012605dc5548aab0fa61dbc29f94fc8f1f05dc558448389060a423c0c8d726161fbc14886170bae2dfc0bb8aac8bbb235c3f794e711ae4c2c64c8b8889071bac241429191ae4c2c148859997121fbc0bb888a8523235c98582910c2e05dc44f441f884e516c0994285a9d2235a04bccaf0fde0e346808285107a185c3c787810fde5cccbae88d72616175c67c85dd0906166420f81050652025c5568aab29fa10c442788d30a4608d455945999a3a2aa2241c8d70fde4c94728441f99760ca455842858d9a0a1469f86eb11ae1bb464b88cd0f1e1e1c3c0878d26160e343f78235080e175cc13837f075e0ed420f8cd719c633bc65d841506520c9c5588c271d524d9c39891f4883f107c66a8b811972332404b8105090653f220fc41f0b322e2c5c28b7f0b921e4a2ccc4770bb2025c082859919be336466385c90a461e840a088d529f9166621885992461107e65b841f1979233646b930b071a1fbc5c48cf3012e101c2eb982706fe0ebc1da8cdd19d2333c660843109ba050408288cc9a7f20f4657488ba9ce2ada41ec83d100a235c1c687ef080e0ed4445832929ce2ae241ec38d0fde185c69f4285850a20f269fcab506525c846cd483d871a1fbc41e8d3f1a0920f61c687ef107a34fe16d8d01ad4a325a41ec8d726160a44a7086178c2e235a148cb8b100a2e1a142c8d70fde539c37688d726161bac055838d0fde0a142968407076a33e464d85cf0bee1d8c3988c990f1a1e1c86b428591ae0a14bdf8ab2850b235c985883d0fde235c3768c9726161bac055878d1a3a1de49e883b510b6169c6808731050a0a1c14891b2850b433c142909a9a3b05dc67c4d1995722adc5568aaf15621ec420f4d03abde56e2680c8d70fde17da67ccb892a3629e264cc177156d31d65c38b890cce2dfa61fd2ff29c92fbe1f891c68f2715bc20a84dd08621e4a4edc5c713b52f2e085813a97270ec4b2b4b6b96d647348ba81d722712dae5b5912b03be44225b5c1d903d645aa57bd66d1ee9294e7d28f9503ae3e32500c3b7080d27de1d083971931235e46b8cb093db45dc0f7916293b715bc29a49d7812a2e0a4e9d16521460a5c8c849cf882a229a4e5c3092cc126fe01b80f8884f00fc21349a78bae34224d2c5d71a0d2666661839719a125161bb967c92530edc9cc49118776547403c85b929112416441885329f90e36658838d11af32bc4038caa917f1434a6647d39552041453c438d8fde0e343e988b9a9ce0d0244fcab5100a2ae2445ccc1198620146cd487b99fe1fe467c438d871a328419b887b154d222667b87f119e921ee1c68ca1273e05dc5bc4851971a1fc45c5483d82ee2e222d0c185156d0e3642887ef112e0e341e694e72d710e363e98c270fde222444b8e6d192e0b4ca6c86eb0b42222c1c680ab193642922d0ce6d07ba16841a147d38fa620f419a8ca110f66084445486190c2215244bc8970fee1ff4685487b907a0cd419c8ca110f6060c55b487b901205e455c483d90f6185c41e48979a1a2024687488b971220245c548899112341c4098d0a911320244068d0490f720f43f782352b99218640988011a19215668287fd1a1120f641e8d011a06202442a483d90c220f4650833b030a2ae2430c80f10ab01b465047d380da21543f78e1b19420ce43e988090ffa2ae465081791a1e0f345c548578b9e17da3e9cca1156e1f4c68687f71a151f4e1e687d290ab3284428c83d101e2024680483d9a0620546854839846a00423e9c17917111e5631987290d85135e26b80aa8eb3135438140d78a5e035a095c04b025601c20e7c1cf02662b823a9d4e70a411d1e326844481d743f43a940e9a6661b2206bc89f01d500ce297803301ae1d1c074459d828620da2a3c82529c512ee42a894510a222f404986cf097514ce430818a886751b40ac441d83060f4e0168ae2871f23ec2dc948481b751142b440d3a6a21a1a04cc3b92eed00b6a17810925ae0dfc047883b01a6026407880ed003e) (q (ReplayFast.packedGroup 6 0x161c2f281092952115c22e90d3262522965628237158d06c6a21893f10fe23ac28580ff0afe0ca495193f727220c143aa866303625abc22e821d18621274617445191120edc69042918fbe22241d983b707760dfc1488d9b1b0a35c43f8857110d20ca42284291914a1e8422588af0fbe0ecc1db83bb100a0a4469b8d771ace1dbc2b885c70eb61aa4a4987bb01c224d449888cb11d614c4a6f93910f224a8c209831f1872198c09c8ad285231f7c40288a50f42112c45783b706fe510c49e92c526c20a4424685c70eb603843df836b2f910a464028d5d0b9e0a44b618d688897112c1db8d16915f112c1db890d1ab20dfc452844b07760edc4868d5b0fbe22246aa87f927c624f49b088cd1aa6171ca8c88ae919b0dfc452844b07760edc4868d5b0fbe22246aa87f927c6250448786cb09b6141c6a886cf0f8a22be3328c968fbf112c1db81430b9e355c9dc85f488970edc1dd844b1b120edc1dd88890896361445787df1ace362c445c80529891f7e1db83bb08961f7c9dd8ad28fbf17341d983b70776112c69b876f111236143338501115e15bc29180ff00c20ca42a78d6f0a0e17dc2f987ef07f215549fb92d9106605ac9d6444b91120edc22587df1b021fc46c147df88960edc3f987f91b0d112e457888907660edc1bf844b1b3634d469994430eda4ed4461444b91120edc2258d83076e222422588a526aa24fc47588af1b021d6c9518451a7762b32225c8a526aa24fc4758771089660ac228444b914a4d5449f93fd11d624f49628771115e15bc22583b3076e0eec1bf87df1b0e199c9d2831f204e04242c495ed2952038402e85012c06222c9f785cd144235b23efc8a526aa24fc4758771115e230c1db87df159d230e2b78667273922c6a5993ee915f112c452888907660edc1dd8d711a6235dc45888af27762b22458c7f31ae922be3b89355127e23acc158d72889722241d983b707761b2c11a85cb09b61fbc1fc844b1a6e36246c28667060e2b4c030832927ee20cc070954088970edc69288a50f4608d41fd888907660edc1bf845108963482228c3b71a45112e11a87ef0d96136c2c08441288615ec3b68667127e24e447593fd0f221d54b57909d082600fc225845108620174a5488af00c22afa457c32706522a5c5638507154522961d683b71a25227e05e8f7c9113218441094e71111225e81b9009048a40a2445cd671ac63574ac08d64911321844108235076e050c2e794e33012156496b981d02b121ee1bd971e884f109c0ac486f8862105423b96b5114a12e2430c02d076e214442ac185157921461db8d1e909f213c3fd88071b15213e6c487f51b0d20f63f888689077050caa9482f876e34923e9c56d122d1e4e969823d0c1e0bca3c7c3772b9d1e0604792d68bbb0854a8b821e803f007c55345d78862139c36795e92c6115360ec91ce897734140048ce6889b206ca0243d9866e532a1dfc5891042538a1c5d36b116e1b3c27794ee850b175c4868285012e12ec2a68ca102fa00042e794272d860efc174838b19da33dc5c6927b0bba023c64b93ed1a1d0e2e486854d194205f4a1385cf2d860efc1c5935907b10e2e650817d077e0ba400083d90bba0e2c661844d19710f660be878117010e2e650838b286a0004a738c972c8621bc8f7883b07b10efea1a84db0002025c5c38d0919ce33c4a1783bf24f617746cd837f011e325c3b8886f2da11dfec1b892a8a9b153448680010b9e0a6ca4f96c301c21e3c6758ced19d25acc672454d921a153225dc5d7121a0a143bf84bb0a9b179c04b94271a0a339c00493bb170d12ee48685cf2d8650d426d8001012e1e3c6648ceb19da338c67493bb1702024c1ce814109765f2c2a681688f1f179c04b878f0f26127468593bb00122e2a3c9c0010bce025c68693bb00122e3224ec79f09391e3e2f3809719e64eec0048b82893b172435484fb08ee1b3cc1c9837019222bc24e4781812e0ba40be8b8b30722e0a3bfc5d7050a185ea1386dc8bbb042495445d799ba0a142f3809729ce00042e7943519c2136c2eb8ca12776208466f8b7f19b6002466a85070052335c66c84bb01265acc07094f1053632dca7e8cc68baf3374142800119c21db4a1a84db0b9e16242f380970bae336ca11850f19aa337c66b80090f3e11dc5bf94910212325cb8692a919b25b1466345d787ba0a1438286dc8b330c94241c5710eb622c2142c2852fed113604b8cbb30723312142cca3121a0a14652438da90611dc3678961307225040599472850b0a149858587012e173ca13939f2d8617cc26d838d1a1e342c6838cf50eda5eec23b8cd113321e8cb6b9491011e325c1db90da871b32b42e4939f2616025c354838d1a1a3304679879f30725eec3b88ccf12c20e5c059882e871b4c2c65985cf012e329c148c79f0d521724a41893d26c23f5a142c587121a025c1428b8b1702173ca1394e30b925b0c5c48b872d82207c5c18b8d046e520c3cf8b85127a1d6c4c74285921a05dc2f38097155e002455b409785220a1404b88d70fde0e346878ce1100a269a1c6c2850522235c3f787f10ff2269466f4291812e32cc14888d70fde173c1428097071a557c444438d850a1fc43fc8d0685230a1404b88d70fde539c1c6829115761fc455c438d91ae173c3f79344852305dc46b87ef046a018421885d9050a) (ReplayFast.packedGroup 6 0x39049cf81430bca0d142938a4f154616f42e985d51082164443083ff080a0c7c3f7851f0eda137c5028a6514960e5cb2444df89be27fc52b839710d1137e26f839713fa234c4fd44df8eda21a448b84df1485147e28f8a748b232a8c2c8859914ce201c28f45998eda1fc4306839b127e250c47588e70b3227fc34589fa8b3321044e8977f12ca4c2452b4591954628145328a4b14ea0e5c3fd868a8a3f281c533896d149a297c3b7832909be1d6c4fa449d80ce050c2f283450a4e173c11bd30b149d01c603383450a4e01c42ef85cf046e4c2c458423780ce01c4b5689d50c2218543058603130625fc4c4875f100a1d6c11b897b0cfa199c946881f0df2262c367928a846f260c4c488050b9e17d4486881f12fa12744c5407192ee019c9cf89850b3208dc1dd921f00e200441ff84b986d6089c4de89df12a627ac3b783292bed01c6033823707764e7c0388341080d01c6301860b0d06019c11b84b907764e342cc8345004618549cf82f707ba1034009801b0fde01c4ae2851f134a3adc2c8926b2502485c1a389a106f649422c8cc6d25de519a25cc6110c061b0433286c2846f019c30582370c0617942cc86110df20d1430a81430a4e293c90f875f0baa12e211bc599243e019c9cf83450046185417b882300224e7c4ea840706fe08dc42484ed0f021fec2c8484993fe2ae45334781830a25b22c8c76d11b616422ccc0670042006c2ac92d7115e4a8225cc023002603e4301860b0d064e7c308975910461b044d095cd044e48ec7bc970e80cf272425c884902fa060c033898112ca28042c5878080cf12e42e785f51276209425c85cf0bea1fbc48689c90306019c49d817d000225244b5895f12ce5ab4500836d0b921aa44b1859912a926160168976927727240c4893b09722724a13817d1402260249dc4b91392212449d858b284e32643c0c02100361794084942f25ae1e0478e493b88d6235e0c1896489cb1394a3248a98b06579a3c0c3cf015113ae1b685c70ae21e8440484e78eb630ba235c40d0026103c00d858716f6145c23544e5862a537a195c58b0655019e4e480670312298a033c9c909ca25a400088a900cd13960c189c88973279c30a86190c06139c308860b13aa272425c88290f021394b3f875f0cfa13acb078a652d56295a275c6150c32180c27386110c1627544e484b910521e04272967f0ebe19f42758a3b0cce089c94644eb93aa272425c84e70f0213942758ec30c2a186430186110c1659fc2e185eb11c24d84113937a89cb28dc5348a6114d6296427288152c221d6c46b88e08f03174c3c0969d12a51e060c389de89cf177c1a285270b9e1e0427388b18286293a454c5891151139e25c89c909ce05f44c144e78f0227244ea88b1147229cc4c2843109ce200451086cf128222f404984bc91631e044e489d5102624ec4bd898b2c6e1b3c49f894127fa22f448788b0927705f44e44781897227243c08a39146e204c000895d147215fcb568a3b146605e43ad8d4512f624c4a0a88eb18e627e23c0c4b9139200042e7802100361e0450097c32d5a24ec05483cf25421564a7187ef030625ac4b4896712c625541b682e92d061d6c19283811c2124ee96b90db0ab21f64a7147818002004c00d80730cfa275430a80210c06029cb56875f0f0205e44c28989130625fc03086670eb63f8a3c0c6150c061d7c33e896b12d225244b3896301265a0c3ad90d6897327244ea8021003624ec65284b90f02029c000881b0c2a180cb56875f030625ac4b48963129220243ad809321bd1e0640d80210036538c2ab855900f2269a25cc5cf068a184430a84b90fde5ab43d797c30f02019c2e78615068a18443d797c30bce004c0118021003632dc5258009130d32de2e78615068a18443d797c302fa25f44c596c512fd1e062e78615068a18443d797c30a2a50d40c1817d129112e690d89d50306539c21885e712be25a44b684e908ee1ff4b1b80091282252445e94e3097215643c04ca5927627240be818312f6257464dc589000222a608488a8927724ec4e44c9982fa2602235c07108d531d63ad8a228a7b14f4add96ae98630f34c084c2f8f7e4d849ff48b189de15ec333843111612e2e2ea840d08225e6a5bdc40d081e161c28b974692b706144ad4ac78ada4b1a55cc9d50c220084305801b05220edc04a86d70e0602a40e98ab8958b06144b54ab9a16e42fc17e909295670ee420048a5914a449c88c824920192336084802100362332551c7a30f4229d254bc6110c2a1ebc2e797c294430e1c3e74a01822a008400d83c9134f02a496b47cf8f461b3c3e749a5881a10442ea84a893331ea44c7c5df0b9e0524a8448d7a6c2351246ac5e5029e5422469c75b0b86201c2bb94f2919f0844bea48cda85e4b5c457c3b701512296452825b049e464a452d03b048a40b2444c69b2c75215682a878d20e9214697b9382905f0834bb947df81924072148c3b708960a42228c60f21ea5a32225c02d10a90a461db81b11a3d08de0d8885108a206c41dd8889105e5f6c1d683b3076e0dfc2bb85c3046e34a46a185030ee25cc211bc82f08a222240d883bb2fb60edc3d08d270b8615dc1bf876d0a06245a0d8c3b71a4a112c45787df07660edc1dd837f052208d41fd8451119a349c11a87ef0d96142c45281b11a5a08dc69748cd8d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77e0f681df019640120efc1df227a098c80441ed83da077c064900883db448c8719005225e04840cfc493155d05b6013854d03aa076c0eb81d914a6474481b803b00ee18ac13491cb0882119498d96f32ac505362a681d5080e0a441db868b2f025f4c11c814d02da21a4084819f22f6025c0f68f830fb60a347da485d84d2025a380c03103aa0dec19841e783ce217438081f903ee3e6242ec1e71f2a458c0fd917683cf079c42e81e103c63eea42ec1e71f4a07a48e741e783be079c0f28fac8a9b21742a6962503be079c896485d90ba27b40f581f322d92176882910303f2442a2a6c1d703ba153204ec19702961094b37823900360274239477d8bca16ec2af816e8b7b098c04b4425832e0034010807f08e50cc60d481a70bfe003411f41cfafa608e40a68170806316f4018814b066201fc1bd97d3013a59bc03681cf042e00e410e41cf86f600c4198807f029608fc307983b06f64b94018833100fe5f1c2de877d00da0c4c0cb92e52fa6028c03f97c702960274b37823f0bfe1a6c331806d080e1fbc03385e5266600b40a192a1125222c42af951d0cfe1cec2dd85d5084a23940e788b910ba22ea45cd54f119a22e427c88d51b31073e01c81ce91cb364c56e8de51b4e32546f041cf839e13e442e8d991bfe23567018df32aa238020e7c66315ee073c7bf88cd0d5e2ba40308dd4919b32cc64f8c9d192a2a9a0e7d0f9039d22ee55388b9811a0eca42ec4f909ea2c9a3bec5e502864a842e7855f0b7516f61bd833100fe08fc307803102965f1c972877d11720ff44108c270bca0bd42de8c491876050c2e782e310ba16ea45cc407273e22e22cdc4e30b3522c695088230ace38c23bec37b066201fc11f869b0c0e17fc018814b2fa60274b3780a32a664b940cb877d11620ff445d8109285a221c099806b0b521cfc01d84b10a3122ee9938a989163028c03384070e7a221c9cf89292b99221e084806b0d0d1df61bd833100fe08fc34d85ff00625f4c05197c725ca221a09ac1370ad20ff419b93b70ef901ae2c5806b0269221e61385e502864a842af81a90b76175428e888718fa311a443c3b3019244ac13491fa876740fc807825d20e10cc686d803186f60f7414883b707660fdc1fc978104765f4c11c92b90bfe183c006801d05ee00c49798868806300c40cfc19f04ba09a480d9045054a3fb20cfc19f22de481c15290ac833f096c810828f20f100c604b87db0062482c1479290806318ac19890f3241e42cc018819e86630a3c198486990d222c44438097221e0a3c8ad48b1a20644c41529086910f098c800828f202921a6897910d051a422a3edd023016242523c0c2b72c811a2e32886a1032e0ad41dd86ff0e064cfc0068021029a026c398914f02d916f608a90c08663075c31580c91ffa414c825803105fa048494b8887066112f65f08bdb0eb62f7a235c601282d05d637b817487870f0c40387fb14e90f0e53287f114cd08de3458a6480cf0f0c25e806708d608dc2de8a6c8e67002452245bd82fe299452280090fde1fc4ab58a66897b5624033446b924a019a1e1c067046e058c53689d50c2a0084301801b078612f45158a25131e5ab43d4875f144628b43ad87f10012029c50e809321be209428a943521a211ac2748a1a897b05f411b43c382fe08da033c067138108de53684bd00ce16f44ab857f078628444bb81430b9e5f0c3ce823714120cb439988fb142e5ab44f88809141e1dbcaa485c70eb6537c070952a8e67019c2de897707862a5c50845278a4e293a11bc97700ce0f0c2de8a110b9e050c2f28527046d16f62de83c313bd1cbe50396b313f916f625e89772d5a053c00980230b9e4b6a2b0c7f1145912f64bb85e5021215842de872f0b1212f2397c5bd12ee1584b588109078617945368a2514ce1ff49ac93db13fe3c741bf83250ad6161452b886914c916f64bb93dd0ac325dc1e1806719362842234c8bb127e175a1e1c977078623340338469030a255a234d3950ab2487c1d693592b9a4e821e1c97700ce0f0c504898511610f0e2b08a6d13aa11a41e18189145a1db451585c3243e15642c18a1b0fb64aa44d444bda6b23c721e1c18914da16f430a86030ebe179c23488270ac2288c515875b097a26a41e1942f12b516f623489ee897b2754308860b05021b5c3819294897312e45194469829e15842f3840d081e0f1c3d488d50b7a4e9c0b885590ace023ca40938510521b34399872f08d21e045368577097a28c447248db91b64e1225ec9d5146254f425e8431145d158653680670fde20542b08a092d1224eea4088db8ace4e9a2b0ca6d100e019c50b8a6d0ff6201c53a87ef0ac1234e04690709163061c4ab48af935a10544d5474980c21d22430c6cf0ee21f2a424c5cd09551e063d485e30822149c0a494ea80cf019c536468b8eb6295a332c76d0aee1e8c3fd97488b330cdcaad40718fe22932033c07100ce05dc4a945918772398228fc9630eb625aa26fca590eb629aa25cc75b1475019e25c840d118a01c403389d50c221854305860309be1be4221817f14c2299c52b8a650ebe208cb3d86cf0eb64a5226fc0012d3d12e603383bf13be05fc038449d830a2602038c97700e2019c4ea8985093a4e7c0a185e5068a149c26f851f149e174c25c451fa73e4e341dd881d0ab2101c90f95cc89bf) (ReplayFast.packedGroup 6 0x1a72478c3b511e1249619a94f4924349d491783fd249518deb50873d0c6b18dc31a9380885f199c21748f1866e101a472c61f0d1e19bc45cc8f10db1224e13a95c1012d1116023864d051a11120d6c03d03590a5e14b829f230121c68b282a523c5200e7d381e923bd200615997d28e1730e41d18b628d633abc75687f11d5516be22e945a8b471ff4400452f8e161a3c24b86b08577080415d426d856a09b41a892b88a57085c2a68c2685730c2415c965e85431a4c15087110c9621c444986d885430a24b27419b83363c9c40188cf03363c9c40180390b5e14942d182a11e763c5c45c8f4111ca14ac1068f25260e14bc79f84b1092e376a472c8e503363c9c45c8f411e7a3cdc3c58f3103f23c5c1508f3b0b5e168c31f8f3f0962098c24b8c7b034a33a2472c19b1e4e247440188b91e823cf479b878b1e2e0a8479d80390b5e168c97982731e7e12c424b8de0917314a429295a6854314940cd8f27107e200c22e93c9123a16bc2d184af04e64b3a0cdc19b1e6e200c29582a090073c4c0678f308ecf0a3cb64452b8a4a14ac09689be8c8322e440197651d490c5e657875b19510bd613a8c268337066c48e42a18b66168c0ac419b9e2e14940cd8f4105420dec79883ed01c90a8615082f50c820fb479842f586ee0bd2150cf430542025a17ac5290a560bd479a831f0aba157c1fc8f311e720c5c12d82fb193919067a0852501c9007e0c38181003e2de20cdcf170336239479f826904f2239479f8f170b5e168c3b386411e7612c497a491d8b66168c0ae42a184b63cc20c6c047054206322a9c5510aa5244e123905e84af244c12b902504aa40e212bc26b04ae4642489d0432332094c8f04911aa4e5a1c12491a29207549c8e848ff91fe096c1318249223523fe47f9013048a40ba47fc24b04ba400a472c63b0ecd23562fe85ff0df5233629297669177006c01080a491734c7440187fb0fe23a9a458c56f277d22be4008f0d101a3c42400c7f710023c2a450ced1101e3b2244bc5d5295d13362f0855b099a16ea401c80326390f5e1e88e1907ad221e9388dfe905b20b47028e0b101a370a416c82d1b8a20146e0482d90262024703435f86be5a3a3ddc8970f76448c12491148f77096c127918e836306c444345a98b8615dc9b687de8a631d6c41641b180ce103c20881b10a1e134c366844d1372180c36589b5136e26bc3b687f10f3e1f7c2b8875b0b8e24f449f92c526c223ac29887bb0f221a9c331868b1e9e22ba0d8c067110e06c42d489ad0a0e17342fb85f3103e16244d48183129d16a644389b300ce26dc4da85cf2d5a5b0c4d7888b135506c60338887081e1044308860b0df6134c28589ab0362253c28389ad137226cc4da87f90eda2484b5689ae8363221c00d80210fb6029445089a90362019c20784110c22182c37d84d30a1626ac28389ad136650b44db85a92d3a26d444589ae9143019c443840f0822184430586fb09a6142c4d58507135a006c01087db014a26e44d9840d1002060c4a785cf0286231445089af2ffa24f2450c0670bc204242c496f70ed6173ca1797c306fe1e743e648879362221c0c2817f129e25cc448c291285d221e4d88189135121a64348a2705b626a2434c2e905b226ca42fc7f3307113f640884fc874f0b6c1d3459b8b92166a316c7f928f100ce316803290bb2074488485b8ef2216a422c71f2fe518c62e08ac685ef14ac17b418f84ae063a01ac631006920be137929a85770aec4e547958d2a1e52233c21308cd1f7e3f8947086b70ad41ad41ed882207b23edd26d00cd133e2d784ce8f9300e4417448784e2562a042c085090d1c0604297988d235a14033468b9482019a341c2d9059e3282315c7f128a917e62bd93968b7b31ccbb6442f8afa211220cc6a112390ece2b894da874f02549f6432f900a51620a8c1512e490c063f8899285ef157c922418f8d22063a0f6d78b00cd07ae3fa977083bf5b2c19741dd872210ba01ac0350831076e0bf8185175e00b457241b58f96067e9d580d482db195c1058b932cc905360048bb4826b0af497d4131a28244ec3c1913e80d75e34acc8dfe80772bac5748ae715b62b7c21897ca806300c41bd81d506620dec0a683f7084a08e411f86a10592028c34d868d0c1e181c2ff8281013a5f1c1fe8031032e01ac098803b03be04d40b691892042096c04b416d826a097404b80c9204500ee1fe801307ee4edc01381d502da076c0eb819f0c56077482490f31f6a09a401d8077036a47e4220885f092e22820eec19f012e09a47b6903b208a01dc23387c90e1211943a085f9076617a4781419f9f5e410c03b8465019647ea0b6c2810296058c1ee816d033e032480c419f85ba025a0b6d127226244bc89a864f0e121f2436c890311220e9c17c830105ee4482098c02703aa226c01d8077088205b40cf8131224e44b48029131225e44a489a88ff0c3e125c616419f83ba075c8ff904110ba48120b6c1df026a07bc8c2918704ba025a09ad17322de217480d413183c6455480885bd22a101ae009800b07ee07542f28109285a221c03585b3113610fc0988134829b1c04018854d122607541bd814d07f2109404e823f0bfe181c34d888703da2dac0b681df03d6458c872916f20360484134819e83d707ac3ef41dfa2060324800416d82da077a0f6c73b0d05)) (q (ReplayFast.packedGroup 6 0x325635780fc98fb4c1413f43cd8d9e0f32483c93f10fe241a2edc3750bb531ee63d8d210d9e346a63dc6d10dae37aa527c79f0f4239d22edc3a907fd11a636b84e3012a5b42227c6670af614043b68a4f08d210c42eb93fd0172113a186c76d0d9e176c218830c8bb71db42ed866708d210c4a674c79904208d2639c3b70a8a028caf04c61984a307c5fe888b17e5317675586a91d19316ec02936298a341348e3825b226d09a6134920a98935d3c6d946938d2601143278299037306e4b6a86d8906b1d6c41a41ff8cda018c0ff4c3f902620247804c398d12477a2ebc6670bad30b62b8875b14bd30a631f962e97271dbc2724835864a20d46394b4589de199c01544a98eb6199c2809235082612a43538b448e4b1dbc19284e48baf1b3c3928909116e4dac2eb44e58b8e139236dc64f0db52dee2458bb0882f187c20b45a9900e16a25b1c5c716c520f62b8883c8b5720047184479881e11e2017c497005d133e2d584ce8c371b9436f86eb00ce186a0e3c805038d11662c58458878b1fe41e245f98a0217e2272c80909c9120e2e3848296d7082c91f413d86f204f2262c5e10989230e40288c296c72024a3240e98c7603a25a4c32d14f92c461928b9e95ef18d433b4ac7a59e14f255cc3cf0f492a96af7827888f3180c30a847895474ecc9434791881e10443c847a58f4a4eda34fc2b10e05037606e869e953b1494b5092f89537588c13b486f90de205c4078ee090df3b5c4068eda8dc74bdc36144dd8ade137443745fb8dde29b22eec58b266d11e637184112a22019a1c5c4e90862517406a8c6108f217ea01bc0370bb90a9e1538ba686cf13bc367838b06cd2a5ea4a926694db141ca1b40a1814252da533d3712c05297eac385348d6f1afc35b4a558d5a1aac7714a53847a00340d54175809225f20b9c3cf02e6052c033847282e70f3c0ba80a30ace05ca138c2712f0121c685193872321144643890a289c34c5458144d18dae138cb6787de879b1384a9e438f8a0211a49fe857f00c24f52015c431005504561e681150ef2178c28888fb071e05cc2d985b909a24cec2f785688c1b075c8a2438d8eda13ec354879f0fe617241c6419f8c1a1b5c04a819e92af255ca014a4f8d9e06d2015c2db0055290e2808c5c8dab1e8c3d08efc8bf71b542fd49898d66606a3c8c4d900cd165e39387b90f2116563d48594861b165c1864595829e17941e3948113124ad2080c59b281e0402188c08506bd0c3e1878311187d0c362ca948e86170c341858c3e930b172c2c089370c6a26123e7c39d0f9d156e2ad8ef10da6362a2adc6d12cc514ce30295fb130913362c08b112d422612214c0550ab616ec2668428806b14cc01a4a4180725f6217ad5c105e9079e2a681e7146700e4983470f80ce1784a8442598e1e28cc12c825b20c528ceb0d91e48e1f452c899825f202d194e6238c4b0ff6313a310c70f0ca509367d3824d1f3511163108783088928c68d582932131091e8d782471b5e479a123d5a3048e44d2269c40f0822134c0334a21944228c481b826120a128c6135825f23a128868e3904d04c6489250bc20d0811135626995330dde1c0426a48b18b8a22c2508c7410ca21d12502ca052c3a096412f9018940b41948a6825b23cd1b8e37780670dc5244e5028d3d17320e6c60c4257ab7a095c83182492359095e12f82472061092e12b824b142209244894a11849646a412f902e84970984131824b20552826146916092ef25dc5c74a0780725df2502cd3d179911cea5a847281b3043495681bd21820c6c06c941291ff23fc08f81211f3923fe7c2812321d1094647f825094031e8c111839b2e0a543a4ffc39707462e824d3c0390406069a488d19b2062098c8de41af847608e42ff81ae9207244448143c19a064e02122c24504b640ca127d135233a093c8244251934e094413483c084a34014128902493fb405c124911c93f7406489a8249223d27e62ff8601286208fa4fac7a302820e74ba2906b127a0884b8149f1840a21b24f7c039034d27b6036821e84bb27b412e82631ed527b67c8825b1eed277e06880b91fe527568ac825d04b641f24e5c2e3196111de23b9490939350a428d48dd96ca05dc0bf8a9929ce311a391c23529ce03e21b3c9090e450d861b088dd06cd270628184f918f126fe01e90fd0c024c124dec50314a926e62d38c28936f4f84a1f49b5936a5f9464249b5afca321c4028c82936704641a0470b98b61c2c61549b18b6a1f8c26c40df812a037a313c8250bed17ee31385fa935f1744a6b49ad8eb618c24d5c33b23fa04ca4d4c5070b9a17da4d3c8ff225e466412790429327171c3cf87f7065a263e3b6875b280e537a4c5c3571c2d054611d8151047926262ae927c930b5abc973909c93070adc02484cb12f9105e383965c805f18a4017841692fb01fc054432386462a7454d8aa486470c8c628832918d10c8e1918a9b18ad25ee265851a92d725ac6a48d79101a35f21adc19706b659ca4bbc17b157925ceb5f815692db13e46b0496baf1e203c40b8d8292cf019c37e95d90df109ce31f827310f1258e2b592eb10832d24420856d0ae62d424a7c80b129d09de13b9117012d1e963d287a726fa248a4a9d32112a62e7a17ec2fd15a9257e40288071bf9255e3d287a726f2248a4a9c395073234424a7c4f72582) (q (ReplayFast.packedGroup 6 0x47841088fa70cfe4bc48ed91c70326190486e96fb0fca155c2b3813b2072048c1f88497162906e632781b8835b29b42aa949a8083338c690822f00820f440d692b3046a20fc29b41ad882e07e468785f10ece055c0d681ca882f07e42ea8d0f107217c4b4d8201041a20ac44f807f082e0ee443b80c908d90fbe1dc887680a3029c028930083f3146ca7392b31a1e0fbc0fc80770969105e0c992b50fd258140d297c683f30804106851b29ce1a2c9598d0f07de17540c985a327e61ac41f986431cfe2c6c756806103f10fbe1078689256621d21e8c409008208bc67183d107de343c2d185d530521f921f7c5b92aa50f461178ce3008212241e88d0f0ffe1f1c51883ef1442488c9139225082e187c347864b11f223f446c88f50db20b4c337852f902a30fa1e8cd2119c601042f88d0f1916338c31c8193042214ba0e2c55d0b621f920e0c7a90f4e4e2c49181c503820f422c3c2e1144d11f61708a308083348439e86390082083c314404199c617c43a0822f0a12019c28a873d1a42102406982110081034e477853680b7034c32040418c7217540c98ce3040a1b6c32085e32df61f9470c85670aba158c9d9847d096216ec1af804102864b2c02d83d087cf1fec612422f99c6348411783e70b0e539c3a98d268b0f1d4c39e8d0f10de343c2c388758ffe319c51882d312d60f2c19e486f88121d9e415973330251d4e01c873d0ece21bc00d806709a6142c3a9486f8e7a1d9c41c85cf1a1e168c106819318ba24bc2c08ac72c724e040d2933329aa518a3b3c20d0e7a102410685879a1e28c43b383ef10de58e486c451b9a1e22ba1f3c3e7045e1cf467185f11a42146ca7385cf02ae08d40ae803d1a59146e28d8ce31a1e072e4159733113e072c0fd853dafca320a28dcce3096b343c64594e718ce0d0c0fb446da0c20a3c80f43e787ce20e4117873d19c617c46878d21032620ac44f807f191a0874008851b0b065484236864510ea4b44077907308e2147425a85870a7a3f2c5f68fc88a37146c25a8c86991b080420448af87e628c21e5c3cb29b11ac62aa85570d071984a7c43e7845e1cf46718d0f1a420f9c35881a50c8a190c04b88a9124e1a0a358cce30be20f9c69081931a1e08bc39e94290a5d168e35885a3115e2024787452f8ffe28c486e889f05b225ac15987a487cf338c117873d1a42146c25a92f10e7a17c4687852f07cd146e75b851b20b603147ba452f8e7a343c64682010a5d0f9e2908a31113e0f9c43782d924860acc4b548ed82561022117cd21119e08ba3a6c1ad02ad0a4e1499181051a432a36dcd1319c508be6908639045e18a692381568a5f161c7b88fcb1f9a1d347e28f970d1e18a436d88ed0a5d321e29085870ceb3dc40668f748b0f0314830905f1a22407a117cd21041e338c687822f0cea10242c346759a42083c20486748be309ec12580968b0f083c67187670b9e17c44978587279251a4643476794620fbc437904d244a124c910467599c63484117820f040a343c33a8ce31a1e50a43b34c87ad5e249c83180c51f9d1d9e28d8985126e12d4493853c8ceb1484518845b07de4364437422f841e081431c867f0cea1024117474d8e9a3dc2351c0c51f9914f692f92630d1e3f3c9318767230513666438b5c845f4bc43a08193045e068c04b824b14420fbc26c853d0ec60394341422f832608ba341d06304c6497a26ccd0b21ba190428c86a30d4a255c3f286830ac6353c15984d8845f1d04b6e827b045e34be2e794e702ae057411a8d2d828a03e2117cd0b21ba19043519333046608bc35285e312ae0f5c0a188cd07e6039406490629a53539c693d42900ed323611a8c5d924e1d8c92c925f24521e341f78c5d1e15322ebf682e51461319e6468c671012322a43bc8771b0528c621e8ea283f707ec7e481e31f2d07ee0fd81e122fd014602880a690ef35e44038d80909f213c6bf965b1af921d697684b32ba920aeb3a97db2c8a3c3a259d4d50ee61f92175ca31190a203c64840059f3e3f347cb828305d621dc43a882b09660012643d57b16a100ce86490c3210a433485a87b1006507e67e587b11f9d07de0fc8fc903ee488a0fcc1fb03f23eda44fc0cf113d28c64048815190d0a265188289050e432a690cd1719c5347615684049a37081c2044293851e0a4c84847538ea601ca68ccbed23c902e606880b92189345e133827f012d344e4ab86409a231a3c3b34d0f8e361c4c92e4d0b8a32190486e980e9a0f090c0d34d01809201d2342c4650d0933f622d92f08d0b1cc434247678ece5b5436d4cf984864b3a67ac03d02ad33ce121977c8d0b1944108868499e3090c3634cef8c721a1a5a4cb49176120e641c840899d724040ab4ce98996530a673c6a32fbd339676e80091e0d338e8f380c920c931de63b8c4a99c300246ee4cdf962a002458e4cdd8d363b3c997824099b7467c1204cd997e210546074cd78eb65c1a66ac177162931866308c1099a317248544aff873a2bfa1c8cde507222f241c38bd6997b32f4772439187220e747244ccf82ee2fea661cb33150e5d145814cbd9cb60e745fd4c6198c2308a65dc6012659139e3b6879f09cd32e62128d3a931f1e7c726898f1c9d32deb5086e2994b27bc0d3803d026503a682a80e920a1326e1d094b0993332645ac86af1661326635586ad1669) (ReplayFast.packedGroup 6 0xfc42f88d1704021c6c39082f920be494c34280c31f9508062f181bb10ee08043f183af1d9e1e0437f889f0106080c466828d124e1d8c8664201880208341008011113e0a2c2e982bb03f10b96a73835b05f2064c63382e505aa289c58d8d4b06862ae45ee434385f2191432196af0686317221ec817087911b64e4885688c7201475344198a3a02e220bc2770d4219e454d43f1802e00bc67183118be2345c188835b05f2168c4158319835a0c62188c31105f2168c41c882a86231a843288639267e1a0437c82b5056e2a5c18843bd8e361c84929435b8c72219a188c4050ffd0be638d871f24a90afe9678536845f0d7c20c40dba0b202cc86140458bca036a00ed44525ad005e0178ce3002e007468b85f1057e011436f86ed0baa10141d78cda808b1454376822f008a025a15fc1930baa1d1425684af0c7216d42db847f02be4c4415f422f83261bac03386e50dda178c2ea85150082069430d938b0a52159420c4045859e353a00ec017005e338c02285f1035a0072022c5d52ea617c402286a1003a609c381884f14220b4c14680c91fe102160d68276803b486c3204017810a00bc00b86ed1a42338c00e85f1063208bc31c86450c861d149f888a905a61024bb181572b9a04b444f42d3a6ea1e3c3c0422f8dda1bac03386df03264eccb9f86ff001a4c1200ec6df0dda17c41178601034a08f442d823b003a0bcc51f422f8dd6019c37286df0dda064c9d988a3045e5cfc2e986ff003a1d8c1789388857f1bac03386e50dbe4ecc1ad8956810b338c0178d21002e021437680410b9e539c70981b900ee1d142f8889f05774dd42ca8780808301046a740858dbe1bac3768193010a1d142f880e3057600e4106963904060afc2e794e7275e08bc03981a5002a08f215fcd4f05b20a3486390c91fe242e4861878d1d810aee37686eb0dbe17c4071889e845f1bac03386e50dda178c30d938b12ae14a4188841881c7019c0c995332a6e00ca042c6eb00ce1b7c37681930e6218e410893b30be202e4019c0ab29021e0200bc2d3002e3484382802f19c608bc37786e9057e0be43a2889f007234a4b1c88ed01c61464231802f19c6102420287c905760ec41eb8c89010a00cc2b483bd248d0f5e05e90c703c64242019cce31912021405e85690e9e00ca1e8c1ad0be10be615f802f1a421cc446780b8857f338c0178d21002e0b4c15f822f85f21d1411785f10632213c16a889f007223b420492d702ae04b453b43198bbe173ca71855128ee05742dc841885f3194439881b92852213c17c80b92cae0a347f880cd21890a1e14390990506424217cc7310be207e43c0807f0f1e530433a42eb841a1002169c02f1a42005c17582d3057f0afc202428d81660a3480f42eb99c600bc69082eb002d0a1e1438a0885d7016c3a2822f05a7285c44f422fa6ea1e3c3c085f083f30344062905a8373194467740179a42338c01785f10c82173c9d794e703721e0444f803900e6005c391815683971e043508ecf0eb106e67ac8640835b0ad420240b981723f1c0608f7c81a7441c8449147088a452a042cf5d1e5e3c8c2228f5e808b1a8432d869e8083010416982ea80830b54117402f81a602146718d21008200bc95991e1035a20e402241ad863230e2022d1e123c61c242d187c729ce06b495981d5008a477c5f691e50c8606e43c691c7067e535470c41b98c9623947668eed16ae0a0404a8061214645247d3404583aa1f1c8f091e30d1e1c2431c8211040a1a047d391650eee4d4402297a5037217c414082a505f10216017804119c634848f080850e9a07e48ef4085a3c2478c384882b010a083c0e591de864700e4b3842f999ce428a0f2d1db092e40e2069c02f0082338c69080d323be079417c431997da4794a7185810ec50be68f081f997da25cc8f241e5a3be47840f2883923c61c240e585a283cb47848f187091056072e5f691e50c8612ccb9541bb946214bc77f880f1e15034e01781bb01a650a434440d38376539c017804123c2338c8f187091a42083c41c91c72072034c76f8b31065a3a2a0ddc02f0082478467191e30e12348481c80d31dbe3b5c4038ee08223044418c40d3892e124c8ed8cfd23b9021620491c723c21c241f88a30805f00bc690873d0e9a016e1078408805f1cf43a0804123c2478c3478ce30e12348401785150a12034c03385d50c72478c7a4819303aa08441028fa722ca190402287c712ae5bec0dc86930fca0a0415291910aae159c2b193b321461a9405581430fc100be690873d0082338c017820f00b6539c1a1405b8c72083c9238ce30c82437402d8639041e064c339938b1c320cf202dd53900b500be39e86390e8247848e381cb0a2e539c97891db010a1a1c03b86490cae3e9c8b281e506460be40dd8865113a40e424b802f00c22a7a042c7410396145c97891db0a1e019c2e794e7238e1cf431c91e123c61a3c3848f491e96064c0ea8211040a3e9c8b28045207217c424b808507a207e46f281b912ae5bec14083110b76050c1eb43d19d1e3b8c1968b3483f31fdc3f88e8100c22c720e5d1c703961cf431c874123c2190486e81f90d0e195c8b288cf1f4e0794190c2eb045f31941758c6b100e31a20fcc639032619cc22d938b0fca38643b981f923ca5afc9a1875e83f31e1c3d88eb119220c8472241cb8e7a)))) (q (q (ReplayFast.packedGroup 6 0x6a410881fb054a04ac06282011f3e01ec7e441a9a2ca46448f18fa723be06a4386869284231c4c38f9256800b0014035420f87720642017c893005e083c20481ab800a06ea095c6a320c100be0028017112618fc0c9847500d658140dd97eb077200bc0c840758796224a002c0171126095c13b80050256285c03a407b80f6092415040758e8600e431f819303561af435a80751a020a3caeb806680eb1e444ab93b3082e1f9422b8074825700e40e285e30c7e064c39b82112cda134c35a93b30fca4e2c0958408800b095c13b87c707ba1c142008311054a0a740628f9f04920012200c01707e31cdc0f743cb802e0b1631f862884ef095c44982c5142e0b1412b81cb07e2213c13b80c504010b1644982c50ca62904188c1a928223e5c0629164858b005c4498737119e07be0f78fa72072031c8ee42a5a0c2407c81586931ee10a76200916484af0b1421a86410f8e005c44990dd06221d0c12b828f8c7e064c35e86b52766105c3f284c9271610dc28c4257802e224c32087c7086a0b1418890dd03aa178c382863f0326025c1478d4f15720a7401c80492596554c04b828f0d921a3434c8697119a1d9412b82a505c20d0c04696070b190a968b291e323be193c45c930e853b005c4498641086a025c1478d4f21ba18fc0c987c706221ac410e829d0d664ecc3f292372a710a761e58097002e18fc364860f0d2e4b3c43c93332baa57343f28257254e0394170829d054a3e9a188c1d50e0a084439b81ef08020c4221ac641002e224c31f819321ba10d44498365002d10d635a8299a76626e43f2428f853209dc124828e8833033c7b8428fa2c20a3c8d542c5850e0b146a74417a7661a0a200d19123c61a4c7d343bda7660ef21f8c2c3076e102419d955685cb0b9461a4299a2ca464414c91e285134774306917c834b06948b2961323bd07f6144887083ef07dc8ef91c703fa3e9a104c20908110a968ed844923bd02e605c82a51f4d0aee15d82ee87df0fbc03543d7a24a00d48ed4213842610221e8cdff06522b8a1ded6fb0fc9072e0e58fa6863319043768d4e854b0c648ee4297854a1d1a095c46702561952143c28713a50a4e14985108397030c81c41a99006078c0f08fc8816f0a5c7f880b71ee106460c88876805f18e44338689039600bc3d583bb0155069e0d481a70bfe55a21adc5a7290d0d0e7478e89100e3a32188d01f1f2e031c8be42f9a8ee467c37f42e59866202c61b4191832235ec4058d86832320440c841bb837610f41728ea5101a3c12172c81308c50116022932a85a708a494f42019f3e08047e6429d914220544048eca852f02c40618f7c84ef418480f8299205508c63f297a52f65086e95a97b30fd1081610d81d30b6a19743f240758a3201d402789b084030a647cb41cb8402072c8c08295235508068d29249053245e20fcc1c50bc653643f5855700ad072e151829d22c106e621d851881c70b9427f80859dba080476c402f805e46048b0829f212100be01782970532432a017d1ab054a426200bc01719c600bc04281b90396038c8f081f9040a1bd41dc86f70de2259c31c86431a32477a102c1cb01c64784415871507ae477a0dcc1cb01c647840dc820506b6477c5f691e52e3a28fc11886ff0be108c60069772840b47840e581b901c617c47a586a100b6477c5f691e52e3a190c51f82411d9e020c3b181e9a9aa23320dcc84f11aa06e441587150e32477c8ee88670b3e08144e941cb81c609dc0d6827701c6478420b81b9a67e20ac328871523bd038e8f081bb0e2a1c648ef91dd0ca2345c3428fa70be233a481c80af21450216671802f010a0f440714085805e338c00b80e305a6338c017801701c6345c31c87310ca207e404286df0d224ecc9c592690dd602ac85191dd016a40e2042c017005e1cc4671808501c6345c0dc86390ca217c48ee86a114a61c0c81c8435018e02d40e58fa721461e3c11840e399c600bc1888085002e00bc6718d1701c6477c3a286410dd617c41908d4f207207a48518095015e0be47d3878d0f06471c3e491e483d304d44c1916503d23e9a071c5f10e62477468b863903f21a8481c864121ba1bac9d980b50066428a042c017005e338c07185f10622021415a82b70802428c1068fa7015e40e218cc0bb21450c46376864081c7005c0178ce301c60c44169c7450be20b4c175431180b6345a100c7f11db5038e00b8ce3005e080468b80e30be10be67778e97101e3baa071c6eb0dbe038c175d0390162428a172ceb91d7a201c75f42018c82338a0fcc193032e09da0f7c1f90ce906960d281d703c6451a0d2d10703de45fa00bc02f19c6005c10081a50be20c6441641a5862217540d286f70dea1bc468b85f103260ad44b386390c8a190c17c9779115206ecb0f82ea834b345c2f882e5034a0baa172c2f9077a194431c92d50a0a1a020d2c5f10d42345c0c985d52d360b941888343012e06949d9973f19b50f5e31c8409041e219a1a1c2cf10ed0b960dd82db12d50a0e8d3828322f908061f88017005e338c68b85f104020d6c17c82eb06320b92175c35b0a7a0b5443b82b1056e0f5a100cce3002e080441c882c85774cf43c0428b880a0ebc3c04201805e338c00b83f10be21a8468b819304020ad415b86f70dea259c0d28639012e0be423e82eb083108060178ce3002e) (ReplayFast.packedGroup 6 0xd61bf84be806739f47428e811d0600be2e3875b0ae224b200bcce3000b00140178017006600d402d8a33008206ea01ac005005e00cc09a8053006a3d5cb2f807500f607e418481f7064101ee03a8640806b00140178033002e0abc01a4075800a00bc019805b88120ae42024033800a00bc00b807b0406081c20480330083224c44486bb0c820aec0dc402f816e00bc00280412cae595432d865f00b6353c32081fd038a5eac8bd832b302d016e00280b7005e0104b2b865b2caa5ccc427865305aa0baa020c0b7005e001400b820b0082021c3c8874300b6353c32081fd014e216c6188074814f005c10587430e0a081c10181d5009a5f7410286490cba08c412186bd0a32110422e82eb0172036c311867111e62164053818b0189021e0698041816e0014019c207006500be0028195008200bc14080b7009a43740dd86410632178c73681c503a217f432e89570fca0ab42da85b91126021c1918039004a5cbc083858b13c1010600280b7005e0102062c0b3211102e682e80b3218d0106062804080eb1aec35a8074805f001401781bd00b60a040dd83190c8202dc10382030e8643740ca801711261a6c15689230faa18ec35d86b90a32025c03782d318a101d60ca81c11545016e0028d1b016d011e2ab8636805f005c0238633000a195c0178686808f001400b820b008e1cdc05c40478376082400240419a3a224a01ac2c5112500ce20481ba800b011c00280350dd61bb402d8033112605d40714033806a011c00b80050e5a1a4437586ed032618fc4ab80e301560eec01980412072032c8ee4033808e064c01a8017000a1cb4348863f12ae038c37686eb015605ac34a81d7002e001401a80470dd61bb40c9872d0d2218fc4ab80e300b608340d48695276602ac1dd80330d7a0c641a1807509c613e474a40e3800a00d4069c0d3002d016e02d8034818b28cc00b402f805e119405b4035806a06ea03ac28323b900d60028017006a01d407195db018a072a071c3cb00eb00d40238005005e01d4145889280eb285c0f7403581c6011c00b8005006a01d420284a3094e04b41dd9375029e069417a82e5035a14f416d8f48806b005c002804701c604b434a81d50256122425284a709461024008852d0a4a057c10c8893130606440d6815104860f5c06d828d006a42220d6c5e30fc608ba0afc20d00f5053e4178287032104ae00b800501c604b4290953f081200442c1812b0432117487a93192bcd04ae10680b680eb005c00280e30d2a04ac00b8005008e038c09686f3029e07ec00b800501c604b40a784cb0c7e1b14143807505c9053e614806d042d04b634a865118de1bf426592bb263d04ae61e86fc81c75c5402340c5818a1c8438e91de818b477438f9250808f011c03540a7a016062c82c4047802e001432080a70e5a07bc50b80e3002e00143968641008e07bc0248275056e1e0403f80c481c7005c00280d38e5a00be01780e301a503163c780a4814f005c02386bb000a1ca432980758c520692023c01700b6281c32080a7002e0014394821700220cec04b95c12a66016c39687050d2a011c2e880750e0208f4255841b035501d60028097035a5702023c0970d9218f431d8047115201d2053c017000a1ca4062405b802e001439681ee808f06940539618805f04b47f84005802e001434d805b008e5d74095826f029e00bc45583b915661fac3f485570eee169c0fd8011243e5a840af41fb936a4ce40d2402f829e001400b805b008e065c3c8829303f600bc43b83ef059107ee319820f2c09072e0d2853c829f001400b869b00b6011cbae812b04de1aec0a7815f1156019c26983b929fe1cdc2ab81a50396487cb0f41cb9322265c4038994829f005c002869b00b6011cbae812b0d76065c3c8829882575d7c1dc823a808f001400b8047105e001400b804704de016c0a78085801a5e82023c1bb00b6001400b804700fe06e435d814e808f04ac00b8005032e1a6c02d8791039608643a180470d761af49d987e5010a4e2a023c1970d361e440e581d5012e053c041961903ae18ec023878304b1075eaa986c8839718cc1de412b802e04ac35d805b000a06e43c881970d360a620dcd0dd02bf1a6c0cb93b32c0a5e9491c412b802e001402d814f00fe04aa0a7d36f21aa34ea095c097002e0c840d282dd02561cdc069d0a3016a4772023d619005e187431d82590372034c8b291e32146011c14b40d384b6034a096d0390182416a053c1b904b1016e035805b0e86001400b812d04de18fc34d86c90a12129c137863f2f4221e4005800d26de34ec0e580a7029e057a0e5c2c906ba057a03dc1cb00f610620d5c0152a2904b60d5812c837340e480f84451fe106ae02d821700da1902096c05b018b069432940858cc2115c0dc405b800a005c04280c50ffe016cb1040c5802e60541f8408580d619040628213010901d603a80e3819a02cc862407580ea038c8ee4085802e1cdc062812d0d7a117c329812b0512450c24885e9010904b632080c50426005c0d58641018a00142ea937303ae055c096840883af1a6c8bd80772fde4dbc3d5963f059106ae00b86331f4200120d4c3f317dd04ae81c901f03ae402a062c40100d501ee06481ca805f08440174075a3b612448ee4005912600140d58a1700e900be8f1870d23bd001601780050f8e)) (q (ReplayFast.packedGroup 6 0x2b1c11d909d01ee02743dd8cac842b1fbc01983f907fa207c056821528dd095e7028e091c0e00bc6fa423ba1b6050cafd874b27ea5c04040877c815b08ec10a837b06ee02b412b939f0512459c9fa8ac701c203dc04e87bb050a087c553425784ae111a056c37b158e1b2c2c0852506ee173c2ef89ed015a18d4b57876126661d2c49b8cbb13161104481828484af095c0bb8b7916ca0b8c29f425795ae29f41ce82568433086454842839f7e033c8ea427782ee2d7211dc21506f60ddc1b58283273e0a248b3828704ee272c6d98d9f0476383a143cdfb1b560a1c6cb42899c1a36746d88287872e095a141d58f2b2256bc017844684ef15c42e3875b005e550c3558cb2842b0ddc1b58589285e0f6409980f30ec608546cd892712422ebc1ca83a31ce108561bd8215121a0a1a10ac58907b20ddca17827722ce04ec07d813301e60384a1a84db06f60a0c10a9833050f31fcaf181988507375c6e696b31ba90856140954b042a37ba140cdfb061a379a13bcd9d2a0a095a137cdb915b224340308db6843f1404333806110664e9210ac5d911a102b610f821508b6195c056425d968a2b0a12bd1c9019e3ee211dc397239108c65c48c931a1908be1718ab6845b2f1c5dc421996be0e7458642138b8e12a20fec75b1bb507a60bc8ba68397072c1ee80330dba20943f7836b03d205ac0a188fb2f6a07f4486818315ce2b5c56a8adb05d20e043b796f883fb0f740fe80330dba0dac0e581e902d6050c41288fb2f6a1fbc0c18add15ae2b5417482118d3a0e0444a41e987ba00cc36e8825029207a447d97b5021d07a61ee80330dba05aa0e5c3dd00661b7410040458d96050c2e78159121a177cafd8539008a1afc25181e8808b050c2e7815901ee05cc2c085250bbe26bc1ad9445003a10a495087dd008906667de80c320a1043e0a188fb067e173c1bc87a903ee236c9d383c70e1e06643be890d0396044c08795c708fe0bbc0128159007a0854344852a83f707ec5ab420f89762e1a104c47b0a0e60cc63186270fae154a103c6cf09de1f1202ac055085210fc30386090f5d08160c18abc8403060c57241fd81a60f7401986dc83f72a3c0048b3083f313ec35688d283ef050c3d483c711b61df426790da83df30740048ee083971ea40a485cd078e505405c90db0efa236c19f84a32a66240a0d2c033104901f603e8e84829f145436540ef8a2a1a2c06fc72b09a502267468e811d3a04ac05884dc806702244108dc30112206c41080331b8d01f63ad8531258a4d6c48d89312546029c712935916d100ce04488210fde00cca1a8515005a179c03e4075ad762f82019c76d0b9e022440d88210e0a1fbc2ef836b0396509c0a1807515b200cc12183790a4e37143cf813d0d9614cc26d850f0e7203bc06f8db7029e0694a21950f26aa0dfcc108d2a834b172449e894126c222f466893491a2a270c4e38dbb0eae02541c5414f9c9611dc69c40df9c9239e47438d4708620e6c06f40ef8286173c0ac80f701de16041e494b5003a08b413c92f12702368c6c787552a6904f609680e506fe60846c783292a6a263c72485c51c9900ce3f788210112072c40d807515b215fc0a194270b9e177c650814f034a143c39c8067006614941be8ac70a66056412880ef01ee04f41a88472826b503c2cd403386d60df4072876326b20cfc6c78329026a00ca0d2c36b01721b2c1bf812c829f02244108ca11d063a3c03084f5011a3dd428787391d3204ac74f8ac704ba3db2095c5c5139d01d60a194270b9e0dac28a807501721b2c1bf812b034a145405c837f0d96509c0a741cb811220843f785e7039607bc5d141cb811220840e58ba283df002466a41cb83961454044881b10421fbc1b586cb02ee075e56183a50255072e28a80891042072c541942728462f542aa80610bf63dd42748bd883970224410910083772bfc0954089811206ec0168b908377022406dc18315cd0226044802d01b6206c0d6c18315d5036e0698089284e20843f7836b01b61454287873b0bde06b41bc93592f6a0cfc0e581830375072e563821f2ea207067d280c3206d06ee3b68add03732b84a5d8ada835b060c2ef81a90a4a06b418f81df2f6a08741879820835b2b742e481a90f3e1db456b8adf15b60e1c234857b12724d2c55e866d0eaa0f2454c95e7067e3e3a0d4cadd15c25b1456b40db8d9602e41bf84bf01b506961bc8a1f0d7a02042568159007e20fc2159651111906460c18a948113206c3f785e7011205aca1a8515029b05346f24089a84e173c40d88210fde0dac3b6816b286a162428a850f0e72062c3cf817d020202249f297132dea043409f81490eaa2edc1be944326962a9449e85c904424f041a78bc8820305f43b184c102020c7c1f6841f054e47da080c76d02020de45d084e5175504063cf8b79174e04045d4418b82fa2eca0bac5c91bb505ae0be815f830629f20a8c5710eb6171c52f40cd818203347b440c7818e3fb20a7c36b06fa03943b19359067e04b49398e83026b01847df412da8861e7c49e9361014e36f2095cb21163e2c643cf944326ae029a083cbe300123a42071ccdf1505036e0c18ae081a7060c57440c583065af205cc5cf254215642f940a78b8e3152043cbdf02ee2c7203dcb2102ee2f8a03ac5cf287a17ca02dc18302fa2a42020c99317d1) (q (ReplayFast.packedGroup 6 0x207c1fe80330bbe044c10c81cb00860dec1bb8821103e00cc02e87ef06d658243b181f50d56089463f8c52844b582435587bd126223ac49a88ad121a2bac2fc8dd683eb0a1428081f484330ff403a943509b6072c021837b06ee208440f803300ba1fbc1b596090ec607d435587bd043201bc48689ef18fe455c904825b20f50866499890f04323b1c3339740843324c41978dd683eb0a146698cff065e1e8449880a68397010c40f8e0c82271604563825d306207d203ac0292ff1010e1bd882107fa0fe401980430226382c03a8c7f2b1e4e7c0e54207a4e62ba20e5d5e315d2272c93991d080eb243403a958e8227044ca1a84db07f250bc02187ef0bce08642c4890d306637bc1868dd48227382c021c37b06ee173c410881f07fa0fe401987ef06d6010c112811303962434b618c7f04ba376c1c68de68397173c2ef8075040e56ba089c79f0a5a00bc05387631256072c9b586c70fbe243408986cd00ea318c15742258fde0fe41fe881f1042010c1bd8033044a08c212ec5cf0bbe14942c086cb158e07d4220845d050a5abc999874b13160942118c5cf2b2201d4b618caf05c6378442f8dec844b243403a9590840f160456381f480eb173c0a192a1009610ca021c37b06ee179c1b5942f008601d463f97f90ec6072c6ed983500122dec6298b8483971e7c2b885c70eb6029c273892b0cce4dac14287df0d561c449044075a86a136ca178589121a60cc01481cb05023732021c37b06ee0dac0218c7f2ff232bca1783770d5601d4103839d1ece3962103c76316f6314a03ac2e323d9010ea1a84db285e1624c1980430052398c7738cfb181a0b8c355839d06cd010e2c49833121a171c65786ab008642a45e78e5d1256024cbf44043aa3224ac499936b121e01d49aa947b073a1f3ca208d6b1c5e1dac06c804283eb3b54292807700e652840258af68397171c3cf8571014e139c495866726d618b45f397451ca501d61038c02808b01142778dba80a301d475840458f3e1aac07a87c51212242c45b936b26c21f2c854854b0b1e171c25b8e928067014402281cb00661b74412810f282a0a6206eca7d00122b7204ecddb00122eaa028c37b103e0ddc1fc8045063e00cc3f785e700a231fc04e80dd03ea608407d946e83eb5c3ca1781f51bbd037606e95e3051632ca09dca9500122cda06ec0dd0652578c09d98210516030c64f839d16f104ee1458c9c81bb0374220828502760892117ca9300122cd2112cae9285e0a2c06186ad197904ee22082850d560a2a06ec31f0bce04ec06e8ae9285e08666f18009176504ee2f3982101f604ec64c828a82775bc453c40dd8b9e0dac06e827d0275037618f836b295604cc07081511bb60864654409d80a20dec40f8377008a0c7c01987ef0bce02746828f0b1e1a39bc76f8c5f12564dac9aa8a031b36306c07d817703f50276019805118fe0dec04e8441050a2954145409d903e38340198045063e0fe41bb881f06f6014463f809d02320a2412e409d81ba027210cc6a905150376c1080fb16662d7411782190d5247b204ecae7285e03747718cb10d5a027206ed42f01860274355823080a30dec40f837707f2173c022831f00661fbc4868051044a09bcc1080dd051a51bc3b482af854a37bc1c78dd4854b1e7c0bb8ba5089e2ea214ec17718450a361fc8377103e0dec0198045063e01441378289b0425642137c7ef006601141fc8377103e0dec112831f00a22434137970f065249cc64e8d9105c61aac03086671f5e5a5c7d6426f806601141fc8377103e0dec18f8051121a3834702825d9b6232bc6ce8f7f072e0b8c7d44225863e0144486836b02261604c198199304208241128b5916c22cb4587828d16810896a3781dd04132d5c5af8ab716ba2cfc10c822f044906660cc970f15d2077656d8aeb15be1e7c227419996ae2d7c5868ab716ba2be459f822f072e0892089c90d027660845738ae928de044c57040dd8bbe60cc63185510aaa155c2ac972725b20c6c06e865b057a1bea09dcae72e1e2b8457481138226140456d411395b62bac553866703b9014648685cf0bbe1624a1794ab02664fe409d983302a603c42af811308fe014406741138b7648cc21586e30961043e7f3929e81f71624a65409d85120a2c1184045813a072c0198dc1013a072c6e2829d022650540a18001013a173c0e580330bbe0cfc1508581008a2a740cc86a91b71011614e81cb013a044c0009415067e00cc087837d05421b2c26d8581243e050c2e787ef0bbe1224022890d04124274b5780e1094223343ec92a101f609746e1826f1b6e10bc6dd425d963a256458b8b1327320972150c0e50ec60a0a13ec6cb019e13344c2897b04f90a760e5809d0226000414ccad9052f05dc5d1429399ae029a112c6ab06cd03d63678dba819f033c11280f4819f033c05e80c91ed109f61498439085a1c1c13e4293819e03247f087171eed041e0838eb2851f4b9411f84b10bfe52e2146c7a3089d0a2e17184388187030c06480cf1ee5030e81d80c31f510a267e980c320cd0a1e0bb8b2084772a0c1d18aec845b070406480cf1edd08563d19704815b02b4b298e2483bb1aac2e3974109e642a20d2c525196d044e04e81a4815b0774116409d8b9e00cc3f785df06d60fe41bb83fd103e0dec056821502864a84293811304ae) (ReplayFast.packedGroup 6 0x404040c081184104064028100822b2ec408082a5176904066028c25071e2fc206ac03b003a00ccc1385cd0bee141c11a876329c615649cf8143040205bc3ae8291076e0b6c1b180a901aa04043f98e0c820354b42ad8fb081ab201493981ca81533ed409191d6807700ccc138177175e00ccc13801d046a249c3b194e30ab24e7c0a1820102de1d74141970f1c0900d660d8c1d0fe2307a019c03315b200d4019803b01aa016c00e92b3006600d401d80d50152049433381012d7a05f406a8125150204540278a8a822b1e841b58b490525040600e933d009e1d8cbda833f0226490206ac125003a4acc42b94e30286045449d85070ab215ac2c0816f25ae04041bf83cf011e0352092c813101a2d7206ac2e906d603545798b3f168220d459c40d585d20dac0928acf0da6035446088992f6a0fd2092c667168a2b045688ac9157e1dbc2754101965a2cac5778b010e4a2c9201dc03505d200cc00e92b306d6042401d8101015205f42e68a9115262a24283847b125e084c545410182120ba400e92b309de02a40be8a950bae2a42054c17d150900ee01a8033003a4acc42b94e30a0e156496b808f09b600ea01ac0350066007490d8b5910122d5a01ac035006600741b5810102fa0074054410190ae538c08a893b0a2a16046cd8b5916ae2c2c5a3876f064a040201ac033006a04260848b5f10122d82084c7fd0fee2d72054d21b151d00d6019817d06d6007401a8a9115262a545478515125e2a2c5a4802e806b215ca7181430a2a15642c0816f16b22d6c5a3803516ad00ce0c18297024a0184084801d29c616042b588570a0e136c0c180a9256600cc08a812d100a370a096ceb11d323a7c71186670a4603fc3b7854e80671c1401992e30fe63aca092c109003a060c05492b31d0220147414109803a538c2c0820103060424030876301ca3faa019c0331d69042600e8183256636da080c75b0b8e537c18a95de815b2edc05640e39d063b4c3fe8ed08153007442b851503063702040cc230fe6306a02ac05516c21fe45ac40558fe220145ad405196c22c3c5ac8b2d16821e8c022404f803a08d2024c7f1185901163fc844e80871db40cf4033963e3ac47568e99071e3a0a00ec125008a00742e7804300661fbc2f380491036000458d8b1f01c6256458a814300325b0c58b83a71586525c0b94049809e0404040804f286a1624092801d0b9e010c01987ef0bbe179c1b586dd0c2e143c39c837d01ca0124028810702ea4d24495893526d6232c096805500120e44a2140559d1a3a044588e9c8093039402e94ad285e023c1bf818f02ea2da43df892b126a4dac46581bb0092015475986e71d090156a2194b11c410126a17837f295a01240848143079202a44be8055302e09e40ac83390406038417b85690ed65104759848d1d4106ee7488e8d27c639220c7ce9f1d063a6426e8e8e810300740218379194200cc0279435024a16bc2e787ef0bbe179c1b586dd0c2e03943b187050a1e1ce40408051020e1e7c0ba87bf126a22d4465812d2cd63a342cd8e96825b08445eb408182920d14a56942f02124aa4024835306a202a448880810b763c7c7b2818f1ec1013e0928045003a010c01987ef0bce038c0c5804e824b0114021801d024a000456c4125809e011400e804300661fbc1b5881b0a2a50d458e8b1f16420804092814f025a06ec0eb8b1906fe06f411d412584022a0a07ac0091b8501160bb81df003a010c02280f51b822e8c2e7858100663b5410c81df03ea046400e804300ba1fbc2ef8143282a00643658a9d021e0cfcb61859d08ba119407096af0eaa57ec999848502e61bf409286a9191d049608c810f1d1a049470e40f583be013a022c21903be07d400e8043008a37045d18119282a043c6e18dbd1b72363c3b781c6808b07d410c817503be046400e85cf008600cc3f7836b174636e400c86272d86136c6e086a9008a32841bc8b691b8e36ec3e080f50efd01160228dc682eb171c0ba421982ee00cc08c8201003a010c5d141df806604640c5801d00860a5a0dec79f06d600bc053831f03be24ac0de92ad26d60d549fd87de842312f45ed88b117a908062e7890d003107d6021801d1b890446b75964b0221049607f81190afe049442385bc839747548e983850da637ba0c8c22f16b9007600e819101a700040b5401d8066173c0c880010032243400e94152f6a07dc3f7836b05d2034c0c18add15aa084456b401d803a06440d5c00104010646027801d803a206c0be8bb5005a06420c5c5cf031506460d5881b003a05f40c841ab8b9e00cc0c5d4270031013e0218824803b013c00e8b90822705f45bd404f805a013a00ec7c7009e0074080d4350b12173c02180332e26231476a845d1c3e50ea00ec04f286a162400e87c700861fbc41286172846143c080818a80eb303c5f88bfb180a15c4046812a809f00740b5404b8096013c96e401d805a1f1c2e7804300660064a1388248033050c00c801b086500660a184330356002c00c80490039010e41080431c0e01d4021881f10420ddc1bd83fd00661fbc1b581cb03ea173c2ef811283eb51bc9cf970f04ad072e4108e0480eb010c40f882106ee127c1fe83f90fde0daca1780751c1238146fa8151014e038449594f126d6366c4ff94dc8087207c0218e0f04320dec1bb85cf1042))))) (q (q (q (ReplayFast.packedGroup 6 0x43e4ea915904d24122084c24f048a27ea083c1cf2341040e09090e721c2096c7fc4101aa0e59a207ec75b09f9013e0a0804e81d31aac1684079879e522403c405b9016016a044c3950282024404491f2810f24d427f956c80b7170c4de966880a3088c1659113231e07648af404f873247ca023c81d0dda54741dc951f0f4a169c02340338d2a5eb2018c8e9006100be357907a803b00bc019801d0bce013c1bd97bf26161d8c02d86c700a232c404b8317041e578c9494051809e0dec019805b0d8e007442b84db005e5efc985942929ce014404680870d5e03a406dc17701b503a63b18b7b20f5021e028808d003a013c017805b2852215c26d97bf2616539c3cb8b7b181e2fc460e86ad01f9014600e804f06f600bc02d80330d8e5efc3b1930b29ce014404380e302ee326459996a91661038e6ed875b1bc1021e019804f005e4c2c5d3405b809e00bcbdf8763003a538c2ab930b06f611342c880ab00b632c404b8c97062e437c04889d680b700bc027801d10ae136cbdf942929ce021c046805b15d21abc06dcae715b65d84570405b810e00bc226804f26160074bdf9429006605dc046805a810f00bc027930b003a539c01995ac80b72ec45d58ba9174a0a9c2bf85c500c2229a027c04f003a539c08080db010e040406d801d29ce016a06dc10101b60074a7380330bce20b4071800901d1040606d85cf003a539c01793e72852006419f8101253e20b47bf8fc08203173c019802f03ee0074a1494e700324f9c081810681b7007401794e70066179c080833f01b60a64ac895ad2b1e5ed4404876300122dec92040db803a539c019802f0202173c0fb818b020e040c06d4107867e043c15041038206060c5748ad515ae2e4c5704101a9ce179c9f3829917220404574880901b904060bb80e982d62e8a071cdb901ab07a456e4089a81653f203ed2b9043501d603184dc80a3333c59a402f803a08d4017403b81aa2d5a017c01d29ce00bc01d803306f63784657808d15ce564400e94e30ab250a42e7939f00324a84ae68291059e07040918f6c805f0074a738089007600741b5802f00a201d477e85cf06ee0dec2e49609100a399467f8ef90daa1abcaaf87c3026a3ba203ac051005e022401d801d00ea1d6c2e7942906f617dc04b84db011a1abc07e8dd680eb00bc7074051805e022400e85e700a22d3477e85cf28520024b048ec70ec6304403080191fd5014601780890076383c3ad837b00a232ca017c03b0066007401787f10ff201f45a58ef70b9e50a41bd98091d8a025c03080e302ee01d203ec02f0fe21e5c01d87f90fe203a4549807d00a903a6044803b06f6025c046801d2852173c2b880e3006a2fc4c04806102563012071d39f00325734103822c805f022401d801d0bce0dac01794e306f600242ac80e301d224ac9b5944306fe4a845d540e98b921e7c85487bf0d5e0c5a071c01d29c615641bd8cb101c65572017c0890bce002404485c5007600741b580e90f3e00bc3ad80490f7e24ac49a936b1196510c298837f2852538c2ac812125422a12074c01d29c60dec2ac8cb11766038e9cf92a1040e0dfc14882cf23910146019801d011a0142044c0330112038c0bb8b3681c70224019803b06d60ddc07487f101c503a60b18ddb01c61e7c0ba875b0f7e24ac0bb936b1985038e0bb8b34811300cc6f280331bb600741b580e30112173ca7185f70aa215640808ba725424b5c1bf84c50f3a03a2080c7f10ff23b82074d4dd127a4d840538de281cb143c42b40e38066007423680898066376c01d95ad00fb0074a7185590b9e4e7c0a1818b254257341bf8159045a0384ac0820680a31abc840907d0eca4cc201dc01d29ce007411a80e9006600ec7468e9d003a50a47408415163a15cc03085cf02ee2f7c0a18019084e02247ed8e9700a2557c755403b81d22b6403e80e9003a08d401980e5003a173c01d85a3275e15fc07187f11d423a142988061082a232497096b52abe3a6a071c03301ca00742e7803b0b464ebc2bf80e300c20404058955f031d040674f801d0b9e04acaaf8e9881cb37943f88e8e80fb007411a80e9020200cc00e85e706d650a407281071d6a01f475040e581ca03a40bb803306d6371409e8ba2820300cc6dc40e981b603940c18aeb003a08d401981a915d10396019801d020208d40728e8d06f2215ca148eb11942136c74086af011a0422072c01d046a0404019837910ae50a465080e509b603a458a8b1f16322c4c08ac08d192903a600e85cf020208d4072876306f232840a480332852109c0bb81151b7202343578ba326b23f9c19f80e8822b3a3c74f8e8317c2018420a80191fb1042607280fd1d3904060c18ae702122ba4575801d046a00cca14876d02d64d6456e97b5037100ce00e85cd27d200ca028ceb30fe63ac201dc8050ff23ad2019c5cd003a00cc2fb850706f6609c959803b00a22b945748ae7003a08d43b18805154e2b84171875b24210146985801d06f6014408081772b22538c2b58805174a2ea496f8b7900c20b8c1604101a616563a028d30b108500ee2e6801d006617dc28394e30ab20dec1bb9827256600ec57280d5020208240ee8050820303541bd8377273e050c0b7819906fe0a4416d91c881ab01545ae87f316bd00ee2e6801d006617dc2839827256605dc01d80d5022a) (ReplayFast.packedGroup 6 0x563419b8ae880bf083c2e78209066a030c0e587ef100a08d49f985f7285234a4493876308c20a4c02f8c70852707a47f141cb8186083c1048335063e072cbdf86cb0526136c2bf8177175e2ed433482e70eda0f143cc8ba90d52141c5d341cb8186082419a81cb052705dc5b241cb8186210c1bd8177091653b448d92c51756171cb8b81ca8187082419b80c3100a2b92061c209066e29f41078209066a0cdc04082932f7e08d41fd8ad70bce0374575890d073a01dc0614293841e082419b808115ae2b9419a83371532179c19b837b063e19a457080dd0ae2554c93785b927a22baa10cc219030a558210cc21916a5083e1049571066e083c19b8ae2851305dc5e7420980da08241a042838b9e2434a1496c317f2207c601885f18450846070831c84130decb8c8211041208ee3f794e7045738044af8dfe8413084419d8081063e08246cc8d8d2bfe2e7c6ce8d97000215c49378da0841308443b1833b06f6020418f823b1b62312c6ff8bb11c0a382ca8282e70b9e50d400094e7020a0a2426d8e0d07f608ac9aa820923b224fc4a0834b0f7221fc487919323da0c14393882f2c0108ee108837b01020c7c141876306760c7c11d85cf0002539c14483fb0526122c5b28baf05ce08aa149c39500120a4c7038df5107a3822149c763052631346fc8e0f0cd215c493742938526311441e8c4e85270b9c334822b23d6038c486868884770cec6238dfd175a49c4173839504750a0e6d58283174236cc0008db5074620f2108c33b0382108418f82931b3630ec1088d9c85270a040e0831f04fb1dbc0bf8421091609f45d7428d82fe2e82144d32911660bc2141ce6b1cce39a470a8e5f100a5772108c50304210a060bf8bb084fb140c4f9426f9bfe1fc4701425d9cee39a2127c2d522e623dcb30965f233a483c14f90b2845747c48f283472389079e16a82e71af1032e06580bf1fed07363b687f12a9504ee09d8b5e81035554040412f9bae38246f2888b1c1902965b780a48103079c0408375045604ba0e5c5730a6904be0e683fb07520ebc59185d5039602041ba812f02ad080e60a8c19182e20f460441ff99ca080c0ff41cda97e073419b8b230baa072c3f78213aade08065a88a8d00122cba0e6cb230baa072c0408375039a561412b41cd83962c8c1ba93cb05da073420285d3063e1fbc1008b991832093c60b42018baa174c13c8ce5074a097410481ff9c7620f471941cd964617542e985a7039602040e681ff04260d020ffc31f0fde207410081ff1732305c5df8bf51812304c16a876f0ae219a435484fb0f3107fe00481c71abe07fc76b412f848a26cc09742458ca6095a097c12f151a2e6460a8c19182e2efca4f87f1048904be070831f04f209f4070831f0682527c0978763002e380413c826f0f661fc416a8e3b1eaa3d4c0d9805780ae45c2137c20304de38ea13ecf0916aa38fc783949f0ede4f6477a831d10f909e66bd884f06b1071e71d8e29038e0022137d5790012552c6ed4269982e097676d80091e09095e63b8b6c849f09145df41cb86ea02040e5822b84560eacab292792f2e00f413a41cb8396079e9cf96b103cd072e0c281cb066e083e0bf8a7c8397072c08c81e781020d020e5c20f01020c7c0e58c5915f61594a4f8e2b1c8a38dcbb581e71c8e564c070975883cf1704a4f8375063e0ebc20287ef103a366c27b82108397083c0f3824f02fe072a127c1e7063e05fc5498c25293e1dc46108565181e2dec5fd85bf044b13e44f941e7829202041ba8a3f2aa65d64bba92990c02491c0f3421982fe2a4a109c375147e131c0768156841f083c3e38081063e0d04a4f856504261c2c10c824f18ad08663fa94b1127e23ac112817f16e1084e18f82130432093e3fa85c30eda5d2c4f984f902fe2eea109c7f5063e08cc10982458ec60c7c10183a105aa2dec11dd1f107f64842119c7710fea170c2bb8233070a53dc4f9891909f24dac9de8b948467080c1d0883d175508c60bf8a94841f02041ba831f0682527c2b2820f046205fc5ba42318b860ebc62584050aee201c40e89c10bd6238c475822502fe2d9a112c76f29be3112107c565041e5f1410d817f1845086eb04876f303213e40bf8bfc841f15942e18375075e1ea40e684050fde20741078d9b0a06084410cc17f178108462bb976b0cd217ac9a78548841f0844107821382fe2e6a108c76f041e0e14c0c850312d9083e3b181b305aa05fc5bd9170841304141d183032779080e0828907277908066428eff182a38ec0ff8d7a838f071c71c41ff873e06cc16b41f78ba65562040d72d002100d601a8081100a1fe461241f591761f6a0f4caa1189618bc70241e784ea09fc11986c083bf1dbc46141dd864e0b540d981fe83b3201c5d841d7864e537a0e7c6d72b6d072ebf1880707cd071e6cd880b102239120b0c68908d6058422c41c18382382c4088e068383202c4038e04837b3104b0541bb8bce56d426c41b98f260d820d4d0570f1642020cfc229245501566658cc90f56331a01dc0550075000e2e2800282a31fc40a84199803a100a0c7c01d02ad062e30c847882e720142cb40d986720362015c5010055025604a84d082df07540f3413dab7e27f2051c0a300ce52d209accdd04e9001600291e6825b1fbc002412b8dde31ca092c4f90cc9048e12181092f02)) (q (ReplayFast.packedGroup 6 0x65c3d6410580ae00dc43d81ff020a049e3f794e70075041601b81ff01e62b9c02b887b121a15941bd815715d60384aa9813f07fe0dfca589581127e25044a188eb121e214c0938581306629f4082816901262b7a093c771271e2a2c5838b47164a53f43338501017a02c40b9903881e70dec01b890d0b9e467c02b887b0bbe5f9c2c4983300ce01360ab80f32aa603842db85b32e6e32fc2158625259614dc0938065009a4c1c0b0854d1c7908062c4983300ce0decaa9815701e65f9c2db85b3121a173c8cf805710f6177cb9b8cbf085618949658537024e0194026930702c2153462741dd80ae07720ffc37b103e03e602b8408806f00dc2e9837b26e603e20f3c05703c31fbc20441c780ae0ffa07cc0f9175a078407c9596838309bc70041a39c162ec46ce93bd1c1900de01b81e106f6015c1ff840906fe1fbc41181a303820eb40e38dff24e236b46cc8ae32a6a380a0e3d59f1082071c02fc18500bd071e05b9167038e3d6c0c2879f2b96245a0e3d5a1030a20f457041c186f6078401b80570812208c0d187ef07fe0dfc109821903ce55ca0d1d5530d7a2e2c0ab8cbf0a6e507401f92ca81f30784bab40c382fe2dea040c1c1045500de0f0837b00ae0f741ff840904120ee41dd87ef103a0204061955302ae0514a0e80f9034600da061c0c30402071c6ff876324e20ca412e91d481870a04061821b040e09f2040c37b00ae0ffc20487d9077208242f1891d010217541128157007a04d413f41c7838e2efa0f0d7e706f6015c20487ef040607fc4118211046637fc01681e0846708cc01682808467015c1bd97e70406084420487ef07fe0dfc0168233005a079e05b81e68423554c35e8b8b197e4b2c29b827f303e20fa101c37b2e3107fe0ff82031bfe3804beb805706f60ffc1dc837f1b5a2eb468f8d991be60504082809102d22134108815684075f5c1018280843705fc5e140c38aee030c05b85030bd623849b0828d0f4205fc5bd8e35174d080ebeb805706f6102440e815701c208cc0bf8bab28722eba0f3c17f04362ed2040c76308121fbc1ff83bb103a020412b82a103ce221c8ea408181020ffc1dd8280810310241ff83bb103a1d8c1208d9b2ed602048ea817f04062d9a120c3ff07761d8c0bf8b7b16ca560c5c742258baa554c8cf97970b6e090434d973718f907fe1bd80570aca527cb5881ff26fe0ffc10487ef06fe0894122c1e11bfd0896112823382fe2eca112c0b702fe2ed43cf821b17822fe4606877109f21f4a10dc79f0aee1db448b84f9174d080e5cf8327176107fe02b96b1293e15941bd840904121fbc0ff8269016e080c0bf8b73178630845fd8b7b064e1dc4112420382fe30920ffc05706f610243f783ff06fe0824bd896b1293e15940ff8233043507fe12282a1040607fc13c42a1990237fa119c0572f6215940bf8b9f16ca2ec41938232843706ec0bf8c23178a2dd4193821a853f00742044293974e0e345d4406580ca2f2a144c40f0822019c45d957484bb5ca46fe424f8da2544c9f097f08413015c1ba94a50931077600e83ff0812207c1ed41c58eda1d6cad494428377339460c40b78b8216fc6ed408185ce0b6c615405786f6015c04090690021017e5b08b5d161e2d4c59a876d0ff615dc02f40818412015a02fc7a30101015e02b805f066a2d9402b805f066a0cdc621405f80da015c02f8341077e01d65b2817f188d015e02b805f00ea308413b83bf02fe3c1203ac05700ea2eca040c5c12e7101d6040805700be02dc3f78177038a06ecb0a85cf301260b4c13823516822cb459a8b4b012601d20e2c3bf036705fc70040b780ae075402f837b03660cdc14980b68367015c0e240b782fe05dc117408180ae2ecc040805f06f6207420283b90f8e015c0ea870504860f7405b817f1032251c44783728103017c1bd881d080a0ee4bb1805703aa020412781dd1c8a06cc6c3424f83aa2e740d98bc283bb017c02b837b2ec607160ea817f0682017c1bd83bf0526072a0d9c1b3049d015e02b81d500be0dec040829303ba07143f7840504ba0d04bb184470fe2564205bc7ef025a173cc048d29015602da12ec37f066e0efc09687b70f661ed46cc8dff175a0c0470183b91a3e5ebc0488904838b077412e83372b220a245d68821080a08d41d881c485130024ad6425d83ba07541a083bf1bfe0efc0f0cce1175907760ee8807050107760ee83372ead07760ea83410502170c3d0857702fe07745da876d173e2e9c4ff973883bb207420283b92e3207163b1848b24220b545c74077961a2a045848009304e2c0a02bc1d500ae04641a0805f06f60204149976300ee0a243f8817717a501de0ea81190682061414f982d104201dc11a84050ec60a24ba7830924223fac0f0918a80af017c04080570b9e6024c1683bf1042609c5828b0109c22c3411a8b03086219b43cd8b0680af0dec02f82a1025a1ecc3f781d5010210141bf82a51cd22b8c5e6825d066e178c1dc8e151a3e04140d997af01220b54441888110a621ac439816903ba0aac09f8e550d9a4da42c581c50ec6015a152c807200d0a860ea837b01020a4c146829f9cd22f340048e5685271af4b66853680bf0dec02f802d273e41a4ae64209a73e00b41a0405f80be082419b9590841f390c77041cb982e002476d40c39c86377a02fc20900be) (q (ReplayFast.packedGroup 6 0xdec02b80372cce21ec2f3939f0bb60ffc1bf83b5007e01dc00381fb009604ea003c057006e21ec012837b2cce4e7c1ff83b503ea173c8cf94f1000e4f140264007804a5ef401b943509b653c407680e100ae03ec08697e710f60decb33939f07fe0ed40fa837f0bb6179c003876b012a293c70687cd1282243c6d88d231c0a544c02e8452812b05d40048c6d01c60ecc6ed407780ae0dec012939f006e21ecb3385db07fe0dfc1da803f03ea173c2f396c3008602740fd804b81ba2b3c586805d1665010e1bd85cf233e015c43d97e729e25494c0f80ed26ca5134302813e807f07d42e7919f007e32fc0ab804d15ce554c2db973702ae03842e7919f007e32fc02685b3121a2bacac0804b16162d1c5668b290b02010cc198b3c8097510c4a0887301c2560465f85df01661604b808117038619dc10e804b0ef61dd435b827b04420aa455e405f8b9e467c01f8cbf009b16240329364806f013401b8025273e2ec2003c02506f6015cc0b8111000e26fc228405da8f61b4416d89b6809b05fc01b8dfe807f1754aa98157044a16cc2d685b9007e00f409a8536806f00dc1bd81e6806f00949cf837b00ae0f740508037009a072c107976307fe4e8c1bf805f06f6015c1ee80a1006e013410783ff06fe00949d19763273e072c2bb97bd016e05fc5fd8c252e7a2f42026c037004a4e7c0268213004a4e7c026837b00ae599c1ee80a1006e01dc9d19763122606eca21893d258a0174bde809517d62fd42988c08812b013401b8ce080ef390c76b404d80ba00dc012837b00ae599c9cf85c3009a071c1bf83a900ee4f3404a40778b8615dc0bf80770f3e1db448b84f909fe2f9203bcc1117e626b45fe404d806e0284012939f06f6015c1ee93cf1c86013202ec037004a0dec02b939f00ee071c1bf805d0376084c08697bd0b1604dc07095811be50176012939f006e01dc1bd81c70752015cb3385c300ba02560bf8185150e2a5453d8125150101761ee8025273e028401b807706f6017402b966708120a2408697bd2a4a162cc0f8137014a1d8c07080c302fe03cc8cf80cb0b4a5004a308ddb18222e5c04a8bfe81e725d49b24077806e0284012837b00ae4e7c1ee93cf00bb390c76b804d82fe2fda01bc025273e00dc10c837b004a4e7c02b80a1006e5f9cbde82111e0205fc60e403786f6554c2db85d50aca028401280572cce4e7c01b81c706fe0134079805d0d7a286425784db01ee01dc0bb8c1917d62e645e68043180101de5938b5500ee2cec0218aca81ef15dcb1488df26d6510c118817b176903ce1bd815701c2554c2db80572fce5ef444b84db042203dc6fe404d86f600dc0e3837f2aa616dc2d685d5233e028401280572cce4e7c07c851302ae03840fa804d01e62d6cac08b4681f30dec2b2802500ae599cbf39525044903dea008df481e706145a7405d86f60172050c37b0e0a017602b803710461022026c1570a76106cafd853703921dd498c403786f6009402b9734804b0dec01b85cf26e601740128177173d009602e8d9f00ae00dc43d805d1b3600943f7880529ce2be2012c05d1b3a00dc02e805710f6366c0ff85e7004a013407997e72ff203dcb5980e10142110c4bc40f79bb600245de40a1abda042c05040f394fe002457840a1906e26ec965404d978a00247164025806e017402b887b1b3607fc1bd856502ae038407996b303ba009407880f715e900961bd8cbf0f3e554c0a2890d00ae21ec6cd85cf233e01344aa8aef004a01140508af2809b0dec0ab80e1121a015c43d8d9b0b9e467c2ef858900521cbc02640f3806e01740ff820115f9017601b85cf06f64dcc02e40b3964a290c564409d966e2d6c56983a71685017602b837b03c2017404e958c80bb02741bd80370b9e467c02b887b016629bc5388f0b16ba5f9c2c48001286a03cc31284db2ff23b8c02e8efb01f2607c08580651da257b4648866b01c24d7a07cd365025d02ce04e803700ae21ec0598c1d152600040798bfb2ff2303c0b08bf116f606fa059c09d006e179c0048de3006e179c00480b30f8e02740798ae88167027401b85e7016606440008ee48167027401b81ff01e62d8204ec05706f6078404e953b016600dc04e837b02ae0ca43b7805710f603840bb8ba5043e2eba059c037013a03e440f80ff00ae21ec2e7837b2d86041414e87710f3e0ffc1bf94b1128222f40bb8bf91836300c2e486a9079a0a0c0598960820b015c01b887b013a03fc2e796c3020a04640bb8127852651ba082c09d006e03e440f80ff0bce053207cc37b01f103fe1bd805703c254ec1bd815701c203fc02b83290afe04141ff822d06fe0174a3594b0820b0dec0ab80e106521dbc48680f9103e015c43d8177183e087c5f9409d80ae00dc43d81ff024e02745738105006e179c06e809d806e04140ff837b0b9e467c02b97e72ff202740b4817301c237840d18df714ce374a0b9d5ed0216279c09741698b9e5b0cc0f8067025e27949b2412f906e2794965409d820a00dc02b97f903fe0dec43d85e702c204bc0b480e1038e0dfcac0809c82d3015c01b887b020a0584bfc95ed021605a44e689d113b2222c4f1412faff2179c6308009025e376a0b0c05706f6173c8cf887b2d86607c033816902c24d920b4c0572fce21ec1bd883725965bf430281930f5905863028193027f) (ReplayFast.packedGroup 6 0x103ca818a74814b019c20684110baa5692050c3ad2ac9027eb4a849d1291027697980968137001c00c80130c064bcc128409784ce006204ac24b04f60062048c067081a10443c4408b80ce142437784d280bb15b402d402b85c6161a00fc3eb23a9006600f8ca1005632cc00c817f030a2de4beb8aa680ab2334a274045828615140338928805700640c2802a808715dcb4c402b954e007c650802b19520064183817f16f1007e00f8018805700640158ca10086061c5534043805a2de40158ca103020062015c08b00564e7c5bc402b8056237c9b58c9d012e011402a802b11c623ac46f936b193a1dc402183770a5a025c65894b106fe3eac61381d71711015665880432d6200ac04b809d00ba2ada022d3bd196100ae00c8185012e0064b0880430056052400c817f0a0613e427680452d6225344a58aad155e2ac43708ab4808b05245c1896f16fe25c45c386e11701010e048802b0032025c64e8771012a3334663817f16fa027c665812b13ee011427c8cc900aa4aec366808f0fa2250443980430135011600c856d012e0114658409f8ee200642b685bf012e13b404f83a1039d027e00c817f16fa224404dc1851555025600c85bf0ada32743b88097072e572404884ed003205fc0c28095170600b45584095803216fc2b68771012e0e5cae484f9030a05fc01580a10baa328c04a92bb133a267c5c38ab5013e026c2c5980081432e040168aae812b00642df856d0ee2025c1cb95c9017e06140bf9355128221cc55387ab0d9a5d0c2ee8043184e0aac5bb4043912217740214091993a32c43cf80910ee200642b685bf012e140c0bf85eb008a2df446f89f702864dac2a28861199502463b880190ada16fc04b83970a06572202ec76d11be2384471936b26c223ac02e831f29bd00ae00c8185012200ac04a80188123024401580190ada16fc296809702864ddc04e8aa909fe17ac46f88e326d623ac9aa92b11556309c1bb83ad1f5502760c28018812b05fc53c40918056168400c402b8056022e0bf801880bb1e7ca21950b014d00ae5bc80190b7e025c2b684ff0bd6237c9b5814326ee5ac4448802b196a1994660402b812e326c658401999560074658802b194232bc00c809101c20174ac081cd06fe0c7c1ff405d995632bc00c8cb10122038424688c925c2022c0158ca1050a01742e780951a120efcc139809157633b43a48cf6812b32ac657801919620244070848d258a246c46492e10eb6022c0158ca1050a017404b850103be17e44618cc51576152c2c496ff07b102460c78caa811732ac142856f0af615f46548057156d00ae0be802b1712012c655402b80ba00ac196808b0122334c0bc81491956006402e85cf1962007404b8b8d26b2056c1c48cc48123022c0158cab003201742e78cb1003a05e45b18b8d126a050c46591b502b5022e015832d195632c400c899307c220f2015c02b195601de2e7801d28ed00ae6558cb100321d6c1ee805d012e0a1403b85890dba508c0158de519a614c4a06808a8057327c0158cb080ef01746558cb115762aac015c38706da00aa02eccab00ba328402580012d71017e00e948a80bb32ac000930b16f205dc553404d873a08549f140458b865cc2021c2ab184d00ae65884bf003332a400e9719050a0064bdf97f68033011400c802b2f3a32b2015ca790b96010a00cc0451962160404b87050cce140400c8a7915761db41278c970a8e25344a589288033018433387050882011465885cb046a209401586c7130a01346768b8d0d5200647ef404d996211042998581243e14043338045012e1db41278c9712522de2015c5813066019c3828235104a199c0228097194e0e3c01589a3171a24a464b40458b0232c42f3809702fa328400497bf050a015c026983300ba05dc55d8ab10f3e011202ec17d1942015c63c94e080af0074b8c404d82ee2aba025c5cf008700749b9403f8762036201dc26b241500ce2f181a52d4216e401986c2806f4b3c1e040358af258a2012cde11ba651246fb400780ae00949cf803710f600fc01a8007004a4e7c5d9803b00ae0dec01b887b004a599c01f8007273e07d42f38057007e012c1bd85cf233e599c43d939f0bb60ffc1bf804314de361c7858e731dc60244a3d87a309f6316c4a08eef121e05dcb61951303223b44a78804d0cd63242021c37b00ae0ffc1bf85e7007e012cb33887b273e07bc0048d6514863afc0bb8043045d012e78880091dc900ee1bd803702ae1594486805710f60094b33803f000e4e7c0fa83ff00be0dfc01d804b02ee2d62025c277009605dc568404b948605dc596403b82ee2d82003c057004a00dc01f887b273e001c01ac7ef006a539c0bb803a800f0254025800700ae009401b803f06f6599c43d85cf273e176c1ff837f00ee2e6c5e7805d184501de08c8bb500ee5b0c0934095800e015c0128037007e0decb33887b273e24341ff837f176201de5da8baf171e290c5d2404b800e012c02b803710f600941bd9667273e00fc0fa85db07fe0dfc04a97bd0086318403b8b9b179e01765fc805d183502565478a95150e2a0402e8a7a80ef4e7ca7897bd01c22dec0ba8c612b020c046ed86a91815012e1bd803702ae1594486805710f60094b33939f007e07d41ff805f06fe2a445478a95150a290c53d403f876a0662003c177004a)))) (q (q (ReplayFast.packedGroup 6 0x6c2e7926700e6180c30580710d02016430a875f081a4a347f5927f08920362038c067005e143c42b802b805e019c01580710a1e037a038c02b005e180c30880910d8100ae01780670c221a2c01580710cfa142c07c81ed09a64bf405c407180b20f740158825005e1a2c00e86150c061d7c0338f4f00e2027451b8a3914761aa425c899924be0db4505409d805e1a2c015805907ba209403887ef1332027402c802f003a1034052836d01661aa49d4924d082a296a059c02f003a1854301875f081a29640768784814b284c50a888b141d01c6301802f00ce3d3c02c801d0c2a1d7c52580fb1492291c517866724b20db44cc8a0c805700ac033802f0a1e134c377801d0b9e0be413d402b805e007430180670822184420780710d9200ac28784d5012900ae02c83dd00e2268430186110d9200643f7802f003a00ac04e837123c1027601785e70026008c010801b14e2292c004804b130d01c601786110c061a2c03886c280b301645158007005e007403384110c22103c301809d0a1e01c426a86c90129027602c8a2b000e006401786110c0629ac361868b1f0e292a02cc059014a02740598007003203b435586110c061b0c017868b01f6001c00c801d01ce02343d9905e816700bc00386110c061b0c34580fb01da006403387ef0166038c0fc850b147102ce01785e70eb60024025897e813b029401788210139029602c8c7514510276017808b81ca019a038c0ef243501660178067081a104402c80710116143c4248067005e143c26986ef003a1854301875f0c22008450e80070032208411e86c924ca470412a92928117016430a86030ebe1844045809d143a1b04523800700320b8c4cd9208813b00bc03386110c06173434585070d86001c313408b805e02440388059005e1854301875f0c2228743608007103e266c949407180b200bc3f78071011629244028a46811702fc017407180ce113404e982700e2292202cc02f003a1854301875f00ce1044308840f09120164045844d0a1e027400380190d92135435780a4813b1584514408b80b2022c5148805144d022e30184890c221b04003802f003a180c009809c80b31224017801d0c2a180c3af861100b21b0405980f90116001c00c899b24be41ec12f920881f3180c30886c1005e007403384110a164adc26982b7012902ce30184890c22016436086150ebe02cc51386a910d24822059c6030c221b04017801d0c2a1d7c01080070032266c11e80a5a4be46f4129907a811728a45118a1b1116289a02cc02f00ce113428784d30d9a022c02c88211452288c5168a1b0fbe4dc429840598116019c017850f09121854301875f081a184493f9285091e4a4c364800700b1022ea13802f80ce104401790dd0166022c0528a2b1452288c50e875b0c62286c07f819d117e209c36680f881ff00bc0528a2b1452288c3ad808b143a437430a86030ebe184436088292726289a07dc1fd149103e604580b3005e437430a86030ebe019c206927f01f24a142d4850d2ced03e6206802f21ba1854301875f24fe124484040a5831202ca045c0a5011606c40338a1900320b3c03380a50a12269411380fa814b18443018a510d86004c20885d5014a52bc26d822713ce1854301875f0c161a04017882921ba4a3405980f90aee17ac47092c526c203fc5138a6b14b228dc5b189db2ef6284a07fc66714360ba490840f98b7e170c52e40b3805e437451280b314c20ba453182370c2a180c3af8829242102ce01780b30baa298c11b8a2500ce103450c808b106200640d882cd01f502ce01790dd14ae298c11b8a250c2a180c3af8067081a10440658a450166062c0d882d901f603e407f8827033a28d420a91f681ff019c206927f091e1054942850d146903ee01790dd0c2a180c3af9211104e1ce434840f98c2a180c3af920881672914531823714ca00bc86e86150c061d7c3088a610d8220a49c9402f805e026c5318237000e1854301875f00ce184430580b301ba1b0c4d28505147902ce017809b14c608dc00380190c2a180c3af8611148a1b24aa6409b94ca001c00c86ab0d5e298406e8a44805f001c3088603005e1b0c4f580b30136208c07c899b01cd03e630886030d862942079c667097103b626f8a688137001c01780210026184430186c30c2a019c011801b013608f4b3786f7147e49dc17940e78c2a180c3af8227252500be4f580b3000e18543018067002618440118619081e008400d802f2a06186c40e80f2805f001c301806708221844010802f2b2a08f406e86c9013500be06e802f000e006430886030d92039c071c40d14b6038c52440e7ad46170c27f85eb11c24d840768ddb149a1d6ca0080e703d503b60038019044e531a017c00700321854301875f0c2228e425c80dd0d9228bc046802e81bb019c20684110a12175425540b3800e006430a86030026184401186190042182c00d87ef2cfe03740768a7114d60f0c3fd80b301ef186c079c6c92eba59bc04d40ed800e0064033840d082218442078603100e1fd452d8a6914e60674a818a3914921b24071c08d20d9037630586190c2a180c308967f00ce10442078a6314ae299411b8a6107860674a818691146a291426d811481b3060c4ae40cb94c61ccc4c040bf9352019a05bc0b707d60fb491240b7a3c20fa48e840b380ce) (ReplayFast.packedGroup 6 0x840038019006a1eec05f83f9114a32ec00785d506ee03ac31082fb0196020400e853b0066367c6c68d910b860402019d7270066208a01cc021000e006401a87bb017e0fe44528cbb001e17541bb80eb0c420bec0658129003a5da4033803900e24e7c492882316f619649a6817b07322b5a038cd9f2e96367201cc3f90186436c9cf8c3b2d4e153201ac0cb000e32ec05f800f0baa0ddc0108081259e5df41b2863f04e601cc059800b0072087436181592a5e1a5434c81430956136c0038cbb001e00643538001084201c404e80d9126a239c01a961115c103661b590a92cd236d2038c42107f2007435397ad0fda258caf5876b00e217ac16388df11c2023c425936101b255f421080dd16f653f462440dd86d61ef427e8dd481b310846ce8d9f1b2203f46cb40cb800e32ec00780d9259e09cc05980ca81b3001c65d80bf001e17541bb80eb00420fe400c801d0f76229431082fb01ae3664b9380330195035e1bb801d1b5a380c1ce8397175a4e7c6cc40cb800e32ecbb480210032035c0338013000e02fc06b801d1046003c2ea83f9010204a402a86a7259e18fc03986c32716210434a86992f5a12ac26d80cb1c01035e00e88868043001c34d86c30c7a515c24380bf001e007441185e306ee175469d92e500fe517c01096a1119a15543eb92bd07c5032e00e836b0f7a24d449888e711d658a46cc8dff25462b8a010c00706ee003c34d86c30c7a34eca2f84db017e121c2ea815901c201fc4fc827107f232e400e882328ae20bc0948019289e4d3406b82170562000401080d90196411c83a871120fd032e00e80ca81b3000400e80d904b602c4065cb7b019605fc93840b1816242c206cc00101b2032489940d996f6032c171974f2ed60e5489340d79a7600540e8854d003a31346228c4b2802311a05fc00719764c641bb8407001e001c2ea80bf010232ec00c810902461a6c97283b9055a4e0c36187af0a9a085c243815901c2154cb508e3c817f0204003800f259e5df44178273004e00e400380190912035c05f91c121da23fc05c91ba817f0924840906f1ffe02fc05c40d7a1e648448fc80a90171032e00e8df71bfe382c02e8db0817f415c0908ffe8173035c48a40b38ba24c642a040a593e20b0a04fc1bd0381018678c8f2904b63cca007c081000e00040308c7f001e56e401c80072bc602ca007cc7f00c2001c00095e307ba003c1fe83f9013e47448f69209014a47fc3c580b3134e27bc8b781d50c9a0bfc199888510c606340db90ad052a0a8c8cc9533240d02ce003828b003102960038019119e0a2a04fc001000e0b8c00c400f800e0064af1920b20fa09248df80070032482c16f809f108a4a2431c88cf13e25e4c43692f31fd2462487f806d001a003c08f923d080e04cc90c97a307620bf204fc0070d4209b4a998357080e05c403688dc813b55dc574409b9c024b340748d1e80c302040008c7f000e0064128810f07f20074018824500c2001c00c8251021e0fe4018837700aa0dac0bf8ba1174e2ecc278894f174a15b424d8baa80c3001c00c8251021e0fe40188f872b5900c61bb80070286436c9cf842500c205540184091803a2b5c0c28dac81030074040408b8ec646e2039c2730ea25df2038c5570ac611bc252847080cf04f4713913280c34b9440097c70ef9015602a89c500c2019c0c0897480cf0184016818712a1018602a89c513ba012c0be897480b300740ae40558c26015403083fd0c0a001c0c9819500b21b0c39a821702de2632030c19313d2015400e89dd000e00640cb8109100e279202cc0070032065c0c9825080ab001c00c819703265702014d2e52f66015411c400180022ebc0ed804b1bf90006a3e9433000238240ed8dfd1c0a1db42c4823b1c0e00243cf8ddf121a60cc0148dd11bd637d42b78093086206d429192ab18f6366ca7883b101c20164ac0400183b637f40308baf000250ca030c1db1bfa4c2c0d58dc080b3076c6fe8e050012377c486876d1c0e00741d18d9b00b237d44938fab0b8e07a41d94059af7a50ca017c365012900ae0a68e0c8047004c00e805f02ae03c49654021805a2ecc00e81b280370c7c5b2866302722e92009c0130056103446296ad0036235c512401b831200ac20688c512b6004e0178007004200ac20680130c22182c301801b118a487cb568023013625942c180cb146a037403986c30d02583c0308fde805f008c015840d118a179c04f40238056487c2ac85d30c2218540fb938d0f5e5f0a010c7ef004208d40154021804200ac2068a65118a2b12010c7ef00ce004c30886150046186420780210c06006c0178807100a01c486e8a610786001c02c4071ad5a00aa017c02b0c22185430c860b0c0600bc53496ad2cfd00be01780070fde019c00986110c2a008c30c840f0042180c00d808b14c61fd45398059aa0603da017c02b2d5a4372015c05900e200ac017880d101229a2017c02b00e20164538881314d500ae033802f0056539c009801b0b9e499c03986030c1601c4340809101da02940598061013a3f940798a70816700ac033802f0b9e499c25c8a38813b0244052807101da1404030809c814b00ac01794e70a3e25a204ec09100ce00bc01594e70026006c2e7926700e601c400e86110c063f747e885070f721b047f4409180ce00bc01594e70026)) (q (ReplayFast.packedGroup 6 0x2e400d883f0149006e05c84ac802b00547ba8021004e3dea00ac01b002900c60658cf3024d009e4ef80cc8043030405a8f6c803702ec05740159fe60344063400f8036007400a8bad001e05f46df4015803a006c007841d1b7d004e0c18ae2801f007400780152f09003e009800f0baa0ddc01f83fd000e008400083f90036015400e81430062052c86d8159004e026c01e80a2802700fc1fc801b003a00545718013000e38041b5881d1bfe380c3cf837701ae53746d6893d26c2317c0538ddd1be617540bb804700624a844528559006d00fe00e8015007e5e149cf957e807f101c00d801d002a2b8c009800706fe0fdc022803f2392048405490f3021e233c06f970b1bfd01161bb837f0036007400a8ae30026001c01f91c9024243cc0768109012e5e1201fc015003a5e1400382cf05210056009801d0036001c700801500021aac171803f008a472418f80212415011601f801b003a00b45d683771b5a0e5406b88f11b3100fe003801d0036005400082e31c021aac0168bad06ee36b41fc83fd004247b41ca839902ce035c6cc8d1f215a1de401f97bd01c637fc00c92710115005600d801d005a2eb41bb8dad0282001c70087a100260dac00a80d71c0601141fc8dff048a4f8c02685d5127a08849b080a71be65c4c2c280fb1149011600e801b002a380c0228407003a006c00a8e0301ae00b45d683771b5a0504009800706d637fc12293e3009a250c966885307623664a7e808f012654346f44045803600740168bad06ee36b4009800706d60fdc4fa8dfe802b006c00e802d175a0ddc6d68013000e380402a8599103a36641ca80891a3e0ee404c906b00da0052009c01b003a004c02383d30102046400980470fde001c00d801d013e0eec1bb8143273e36b403c8d992afe347c96683d10726041a009c7ef003a006c0038e0100aa027c6ff808106ee36b40228d99072a022468f83b9002649c43b191f105ba311c0368406808b058c00e85992f09006e00d83770091006e0248045003600b40484045808a05fc0c28047005a2b9a022c17f008e00b495f8807009201140bf8047077600c4016939f0aee04ac1dd8007030a016c000885d103a528c55e40458092011400dc17f00350116016959f005a0244024939f22ce00b400381bd00aa0dacad080650b26170c2108a0100890196024939f005a15dc095808700ca4d5449e9361072e1e8cae484db06d6061427684ff15d22b7c56d80a7215211ec57086a70985021e2e080868257061456a4087872e5cea032c18515b90126024804700bb0624016818515b101260b18064808b0114692404780362e8c00e96e0803704ac02e8bb51766006c00e8bad06ee2e843d080470b860dacbde8337021a2eac2b68bb1014e012449a80e111ce04dcb14858b09fe2e9202ec01b003a2eb41bb8ba1000e2ecc09597bd0b322eac02e8000808f2ecc00e81d91759006e095801d175a583400e8bad06d601945d985c306ee2e840978bb5008e006cb898ebb0eaa2e94aef8575010d006e0328bb3003a2eb41bb8ba10f42170c5cf836b175615b45d88b7b118e029c07089351262239c46588eb2c225adcaf8891f185e075c27f8413003504be032801d175a0ddc5d98b9f06d61dc44ff9441127a4d840f580678eaa5c4c0614065803a5fd2023c047003a001cbfa4047808e0ddc0334047974e011c5d18b9f003a2eb41b58bb1102a2c445d980650256120c0a493e51755019e5d0801d175a2e9c2e08055001e2ecc5d88577100e13c462f8ba5126a239c2f580672b8504ae00e9784815f277c7f980af207d04a635080b2824f18e439f40598b72169c02c402f848600ba00ac243002900a61218028824b090c98640618486018201bc243006d00661218ca4800f001c00c41078486041a091c2430371047e121828e822f090c0d34115848633aa088c243158d042e121936e820b090c0d741038486102a080c243100103fe1218d3a81fb090c48040fb8486340a07cc2432fdd03de12197b281e7090c38040ef848656e2076c243246d03ae121978081d3090cb3640e7848654ca072c24306c9038e12185aa81bf090cadd40dd848623a206cc24310f1032e12192f2817f090c11c40b98d7a0062059c2430479029613f8018813b09d400c406584860df2011c065004500d61218034812f001c65c83b704e101f60038033005f069c017407386de050402640478d5e2eca009c013008d01c6009898880cf004c240406182ae48dc15f4053800e33aa01cd1ff23be09ac82040158026255c03e85fd0bfe1bb4baf823f002a074201ac331005d00ce0038096804f001c128801880430ddc003802127061a6c34b8795017e0fe465d800f00321754075802704e6054c3dd88a50c420bec019834d00c2066c4284033803a3634bd68822804f001c65d80bf001e1754075802127061a6c34b93170f2a18cc1fc8489003200740ac8143004e00cc1468dac8067001c00c87bb114a188417d8159028e05140a18055069a00cc16182c700a600e408180348073004c0ac813316d6509201aca7d15aa0e74bd68aea8067004c02a895306264c0c10589ab11fe29f41cc8abc804f1e54967977d00e6233c4f880a5004e0c4c019803512a646dc8d890eb11fe02e201ac01d2b3500ce00e92cd253a088c4bb4021800e32ec98c80010072) (q (ReplayFast.packedGroup 6 0xe0c8564047808e098c13080bd1fe1011e06480bd1fe900c600a8007008a0414001800f000e01140188498802b003c010801e8013003c010801f00120054003400980da0022008d323002100260678007008a01240798047001e0ffc03f80e702020eb41d784d701561cec2f0891d001217b44114049801e0ffc0268044808f011c00783ff008a0874024804d8566033a024c007001e00ba023c045001e0ffc067800702020ea406e4045801e0254010c00f004a001c0ab95530baa05242d985ad0b72040c01040418e0e4112006c81f001900de01b826304be003c9304037a0fa09840079064804f0074697401b80061b72006c29f000e006c006801101fa063a00dc01b003a007a00dc0250036001c2e6801d27e615442ab80370c7e009c02c87e6804f001c2f183b90012009a01dc723028a017a01bc1a1024a1e9c3f2401980060002005c00b00320994098803722ba1e348a940378f161e1c8aa40318b9e017ca3b8147017d00a60018007003a33c400f4025800e000c678400981e60d7c0044019803241d4827878720ed00660d4878310a9003608880068017067c11492230f0648a2004c0f301ee4cbc05f40038012001c00580031042003400ac00f02290036007834880170024001982d001620840078409004e007c036800d00fe605c067400d8d3600da005c0090006208400640038006003c04a800f0012001c0018049004d000e004800b00da001c00781150006003c00f40038012002c0368029002a000c03a401580121a6c01b807f0031000e004800b00da001c072803b001e005439a80032d22226a001c009000e000c06e8019801600ec0079691019d0056004800d801e1012005c00b0012001c0228cf900760884014800f118a055c20483ff00c2026400c80e101e21fbc15982b50756011c06780312bca01bc26d80250aee17ac47092c500ce3bcc0bf8baa801700240038045007600a40078041022e0b3c026800b01de032c2ff867b016601fc5108039001a1e2c0338dfe801b02c4823400b8012001c022804d001e0414a528041059e045c01d80290006002c006928300d202cc00a860703a6087439d809f00090136042810a808b003c022801e808f2eb47018dff1c0201cc6d640458076002434d8045006e020c0148009000e003c20493692aa61fbc3b1824501860962022c009001e0ffa01dc0292f090016002803b209100a60048007001e179401680450286011c014800f009a009a027cfd51b590136004800f012a001c024c0ed02ad000e004939f001201241df804900060024c16804f009a31e4410800710ae563c26d86af01b5013e00d95aa809b002400d8007011a56b2024d785009237fc70080030012001c00785992f7a027c7018df3048a1754bff80412f120e9449e958127820384027829b1b5901260bf8002807f1cdc00f4003801201245d6982d00922eb40048821174a08d401f8b6500c62ec43368049175a006c5d384f517562dec00140498012012419b9754809300242f38007007e2d9416e800f009256ccbc2404996ca001c00783a907622e8403e80350082088c075918f222601440f881f3049a05b4b0c403f8012003c03693cf176a01245d6818514fa56ccc1797bd021a11541bf8ba1174a10845d884ff007d0126007800900da5c7a004c009009236e400d800900ad0126024804d0012012c02bc02b1b7d01363f78009174605fc07a4049801200ac6df804b29ce0a62023d547008d00a60148156808f4e7c0a180072ab20eb40508425024501169cf802d001e55fcb88400987ba00ac0044043805a2eca015c5e700ba5fd2004c00900270f7420e97f48013004c00d8009009600ac3f794e70359004e02180450026011401696e2808b012c069404387ba01742f396e2808301040038d1524b601040038d15005a0812020c041001e00840ab4041801e01140218149171e0104a458d1e808b003c0758105003d010e0168abd0896347cbdd81831a290106020817f171e0a44007802d273e55fc1ff40418302345201fc7fb008500de07c8006804f570404e402381fe047a004c17d0012539c025815e803f099c052400980ee012c0b580270fde1f1c1ee801b286a509c39d850f0e72015c0258009003e02b41ea87630226007401b924a803f162419c80550045002600e8057278e002418f83e9016e0fb40f24009803a015c9e387c707ba00241ea833d243900262c481130ec6007400f8763003a177c2f3803724b2497c8f2924f1ebe12541f2830b2306078c62580090eda4d2c66c403782fa0da200fc01f2451009e00d80370096009c0be8bfa804f00746ed9717004e378201bc01b0096015c06a4027ab0205441ef81cc8037012c00d921b0a2a1734a0d872b18c5006e2a18515003a00dca1a8027008a011c0a7942700360b841b891dd007e0124274804117e50126603899317fd00fe01f8a88808f011401b9827004e2f6428a9435304e2a0c2bf854317c61b2ca138bdb097a2f5429185c7086218ac08e811b039901162a180370a2a50d4c138027008a011c3cf876d02fa05dc3659427162e2c64589938f012610c429185c70eb606d431586cd02ca0c04a2981c4808f05f42a18515286a609c143404590121fc403d403f89d22a1201bc515286a0314c139214804f1454a1a95908043025407695c08037) (ReplayFast.packedGroup 4 0x30016000402b80038002006c0018ad900960a5a001c0010036012c0b54001801200040098945000600140008013008a001c03583af28fe4ad499e8a3f0ee6585c0944005800a001c010810e800b0004006800f002600143f78405001e001c1d58011005d0016007800700260524002800f000e009407695d08027003c0038015009e04b4009800f000e00245024013802600d200ac009001e0054003801906de005a00cc17f174200b40c28ad6802b00540bf804315d100560bd800f000e00540048cf50692341a00ac015001e00ca00ac025001e20ec5d9400580120012009c00906910036004800f0811002e1ee802b0025000600e800929ce50a42e78019046a0004006800702ae51dc9b980d9289e56440148023048e1fe42234001801200040c7803d0075000600680550bfa180400f8015004a18ec3198009000e4acc000801d004e002c03681e92c31009e0038e0d1c161fcc502401f8012009c11a85cf003a17dc3b18647007e007a013c2350b9e17d400e93c70846009a00fc009046a17d400e937f0d11001601b8004802b01c401240098012003c0108053003d0026004800f00420054106801e802b003c1ff804500620ad41598009002a001c0748021008e00e402480190e0e478c13580408093)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35958 : (runProg 6 (evenMask 217) (s35958,get4 s35958 0) p35958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h78 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35958 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3273,(R Z6932 u70 70),(R u1 Z4 1)⟩,⟨Z1017,Z4498,(R Z7679 u88 88),Z1017⟩,⟨(R Z1673 u88 88),Z5293,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2508 113),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3577,(R Z7036 u70 70),(R u65 Z233 65)⟩,⟨Z1148,Z4926,Z7833,Z1148⟩,⟨(R u109 Z1930 109),Z5403,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u124 124),(R Z5758 u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u43 Z525 43),Z3820,Z7292,(R u43 Z525 43)⟩,⟨Z1371,Z5003,Z1371,Z1371⟩,⟨(R u8 Z2068 8),(R Z5500 u124 124),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2838,(R Z5864 u126 126),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z787 16),Z4236,Z7536,(R u16 Z787 16)⟩,⟨Z1573,Z5214,Z1573,Z1573⟩,⟨(R u107 Z2269 107),(R Z5581 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3059,Z6746,Z3059,Z3059⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3310,(R Z6955 u70 70),(R u65 Z30 65)⟩,⟨Z1042,Z4564,Z7735,Z1042⟩,⟨Z1775,(R (R Z5310 u124 124) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R Z5669 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z345,Z3639,(R Z7108 u88 88),Z345⟩,⟨Z1165,Z4945,Z1165,Z1165⟩,⟨Z1970,(R (R Z5433 u26 26) u90 90),Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z5778,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3862,(R Z7423 u88 88),(R u16 Z577 16)⟩,⟨Z1418,Z5020,Z1418,Z1418⟩,⟨(R Z2101 u72 72),(R (R Z5517 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2860,(R Z6122 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z908 u26 26),(R Z4364 u126 126),Z7589,(R Z908 u26 26)⟩,⟨Z1590,(R (R Z5236 u26 26) u90 90),Z1590,Z1590⟩,⟨(R u109 Z2313 109),(R (R Z5597 u26 26) u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3115 45),Z6810,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R (R Z6977 u70 70) u88 88),(R u65 Z71 65)⟩,⟨Z1094,Z4626,Z7768,Z1094⟩,⟨Z1837,(R (R Z5343 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z5703 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3688,Z7136,(R u8 Z363 8)⟩,⟨(R Z1195 u88 88),Z4968,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2023,(R Z5451 u124 124),Z2023,Z2023⟩,⟨(R Z2781 u126 126),Z5798,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z3884,Z7452,(R u45 Z634 45)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5040 u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2206,(R Z5540 u126 126),Z2206,Z2206⟩,⟨(R Z2890 u88 88),Z6442,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z969,(R (R Z4428 u26 26) u90 90),Z7632,Z969⟩,⟨Z1611,(R Z5255 u124 124),Z1611,Z1611⟩,⟨(R u45 Z2331 45),(R (R Z5613 u26 26) u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3182,Z6847,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3496,(R Z7006 u70 70),(R u8 Z159 8)⟩,⟨Z1110,Z4696,Z7793,Z1110⟩,⟨Z1880,Z5373,Z1880,Z1880⟩,⟨Z2626,Z5739,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3759,Z7189,Z459⟩,⟨(R u8 Z1215 8),(R (R Z4985 u26 26) u90 90),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2052,Z5480,Z2052,Z2052⟩,⟨Z2816,(R Z5833 u126 126),Z2816,Z2816⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4096,Z7492,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1513,(R Z5056 u126 126),Z1513,Z1513⟩,⟨(R u107 Z2236 107),Z5562,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6646,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z995,(R (R Z4454 u26 26) u90 90),(R Z7656 u88 88),Z995⟩,⟨(R u16 Z1628 16),(R Z5275 u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3250,Z6875,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3277,(R Z6936 u70 70),(R u1 Z18 1)⟩,⟨Z1024,Z4516,(R Z7683 u88 88),Z1024⟩,⟨(R (R Z1677 u80 80) u88 88),Z5298,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z5649 u26 26) u90 90),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3589,Z7073,(R u8 Z251 8)⟩,⟨Z1152,Z4930,Z7845,Z1152⟩,⟨Z1943,Z5411,Z1943,Z1943⟩,⟨(R Z2679 u124 124),Z5763,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z3826,Z7405,(R u107 Z545 107)⟩,⟨Z1391,Z5007,Z1391,Z1391⟩,⟨Z2078,Z5505,Z2078,Z2078⟩,⟨Z2842,(R Z5868 u126 126),Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4248 u126 126),Z7563,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1578,(R Z5219 u124 124),Z1578,Z1578⟩,⟨(R u107 Z2275 107),(R Z5585 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3066,Z6779,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3316 u124 124) u126 126),(R Z6961 u70 70),(R u1 Z37 1)⟩,⟨Z1067,(R Z4580 u124 124),Z7739,Z1067⟩,⟨Z1780,(R Z5324 u124 124),Z1780,Z1780⟩,⟨(R u49 Z2528 49),Z5682,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3654,(R Z7112 u88 88),(R Z349 u72 72)⟩,⟨Z1172,Z4954,Z1172,Z1172⟩,⟨Z1990,(R (R Z5437 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2748,Z5782,Z2748,Z2748⟩⟩,⟨⟨Z594,Z3868,(R Z7427 u88 88),Z594⟩,⟨Z1423,Z5025,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5521,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z6300,Z2867,Z2867⟩⟩,⟨⟨(R Z931 u90 90),Z4384,Z7601,(R Z931 u90 90)⟩,⟨Z1599,(R (R Z5240 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u109 Z2317 109),(R (R Z5601 u26 26) u90 90),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3147 109),(R Z6821 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,(R (R Z6981 u70 70) u88 88),(R u65 Z115 65)⟩,⟨Z1098,(R Z4640 u124 124),Z7773,Z1098⟩,⟨Z1853,(R (R Z5348 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2575,Z5709,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3712,Z7141,(R u16 (R u8 Z367 8) 16)⟩,⟨(R Z1199 u88 88),Z4973,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2029,Z5456,Z2029,Z2029⟩,⟨(R Z2785 u126 126),(R Z5808 u124 124),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4056,Z7457,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1468,(R Z5044 u124 124),Z1468,Z1468⟩,⟨(R u43 Z2213 43),Z5546,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R Z6458 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z981,(R (R Z4432 u26 26) u90 90),(R Z7644 u88 88),Z981⟩,⟨Z1615,Z5260,Z1615,Z1615⟩,⟨(R u45 Z2337 45),(R (R Z5617 u26 26) u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3220,Z6851,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z181,Z3506,(R Z7014 u70 70),Z181⟩,⟨Z1114,(R Z4712 u124 124),Z7801,Z1114⟩,⟨Z1884,(R Z5379 u124 124),Z1884,Z1884⟩,⟨Z2646,(R Z5744 u124 124),Z2646,Z2646⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3763,Z7217,(R (R Z484 u14 14) u26 26)⟩,⟨(R u8 Z1221 8),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2056 8),(R Z5485 u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2820,Z5842,Z2820,Z2820⟩⟩,⟨⟨Z750,(R Z4112 u124 124),(R Z7505 u88 88),Z750⟩,⟨Z1518,Z5199,Z1518,Z1518⟩,⟨(R u107 Z2241 107),Z5566,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6713 u70 70),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z999,(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z7660 u88 88),Z999⟩,⟨(R u16 Z1637 16),Z5279,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u16 Z2455 16),(R (R Z5633 u26 26) u90 90),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3261,Z6880,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3281,(R Z6941 u70 70),(R u65 Z22 65)⟩,⟨Z1031,Z4536,(R Z7687 u88 88),Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5302,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),Z5653,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3610,Z7086,(R u8 Z308 8)⟩,⟨Z1156,(R Z4934 u124 124),Z7850,Z1156⟩,⟨Z1956,(R (R Z5415 u124 124) u126 126),Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z5767,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3830,(R Z7411 u88 88),(R u107 Z554 107)⟩,⟨Z1404,Z5011,Z1404,Z1404⟩,⟨Z2086,(R (R Z5509 u26 26) u90 90),Z2086,Z2086⟩,⟨Z2847,(R (R Z5872 u124 124) u126 126),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4296,(R Z7569 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5223,Z1582,Z1582⟩,⟨(R u45 Z2300 45),(R (R Z5589 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3073,Z6789,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R Z6969 u70 70),(R u1 Z43 1)⟩,⟨Z1076,Z4596,Z7749,Z1076⟩,⟨(R u43 Z1789 43),Z5333,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z5691 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3672,(R Z7116 u88 88),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1187,Z4959,Z1187,Z1187⟩,⟨(R Z1994 u70 70),(R (R (R Z5441 u26 26) u90 90) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2757,(R (R Z5786 u124 124) u126 126),Z2757,Z2757⟩⟩,⟨⟨Z611,Z3876,(R Z7431 u88 88),Z611⟩,⟨(R Z1434 u26 26),Z5032,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2176,Z5526,Z2176,Z2176⟩,⟨Z2872,(R Z6402 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z936,Z4404,Z7605,Z936⟩,⟨Z1603,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1603,Z1603⟩,⟨(R u109 Z2323 109),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3169,(R Z6826 u88 88),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z6997 u70 70),(R u65 Z125 65)⟩,⟨Z1102,Z4660,Z7782,Z1102⟩,⟨Z1863,Z5353,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z5716,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3718,Z7161,(R u8 Z372 8)⟩,⟨Z1205,(R Z4977 u126 126),Z1205,Z1205⟩,⟨Z2041,(R Z5462 u126 126),Z2041,Z2041⟩,⟨Z2796,(R (R Z5814 u124 124) u126 126),Z2796,Z2796⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4070 u26 26) u90 90),Z7479,(R u109 Z664 109)⟩,⟨Z1494,(R Z5048 u124 124),Z1494,Z1494⟩,⟨(R u107 Z2226 107),Z5552,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R Z6482 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z986,(R (R Z4440 u26 26) u90 90),(R Z7648 u88 88),Z986⟩,⟨Z1619,(R Z5266 u126 126),Z1619,Z1619⟩,⟨(R u109 Z2360 109),(R (R Z5621 u26 26) u90 90),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3236,Z6855,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3525,(R Z7023 u70 70),(R Z188 u72 72)⟩,⟨Z1130,(R (R Z4724 u124 124) u126 126),Z7813,Z1130⟩,⟨Z1888,Z5386,Z1888,Z1888⟩,⟨Z2651,Z5749,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z496 78),Z3793,(R Z7236 u88 88),(R u78 Z496 78)⟩,⟨(R Z1301 u90 90),Z4994,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2060,Z5490,Z2060,Z2060⟩,⟨Z2828,(R Z5852 u126 126),Z2828,Z2828⟩⟩,⟨⟨(R Z774 u80 80),Z4196,(R Z7510 u88 88),(R Z774 u80 80)⟩,⟨Z1534,(R Z5205 u124 124),Z1534,Z1534⟩,⟨(R u43 Z2245 43),Z5573,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3018 43),(R Z6722 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1003,Z4472,(R Z7665 u88 88),Z1003⟩,⟨(R u16 Z1644 16),(R Z5283 u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2482,(R (R Z5637 u26 26) u90 90),Z2482,Z2482⟩,⟨Z3265,(R Z6892 u70 70),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3288,(R Z6945 u70 70),(R u65 Z26 65)⟩,⟨(R Z1038 u88 88),Z4554,Z7729,(R Z1038 u88 88)⟩,⟨Z1756,Z5306,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z5662,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z340,Z3619,Z7098,Z340⟩,⟨Z1161,(R (R Z4939 u26 26) u90 90),Z1161,Z1161⟩,⟨Z1964,Z5420,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z5772 u126 126),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z3858,Z7415,Z565⟩,⟨Z1410,Z5015,Z1410,Z1410⟩,⟨(R Z2097 u72 72),(R (R Z5513 u26 26) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2854,(R Z6052 u70 70),Z2854,Z2854⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4318 u26 26) u90 90),(R Z7574 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1586,Z5230,Z1586,Z1586⟩,⟨(R u45 Z2308 45),(R (R Z5593 u26 26) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3077,Z6801,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R (R Z6973 u70 70) u88 88),(R u65 Z64 65)⟩,⟨Z1089,(R Z4612 u124 124),Z7763,Z1089⟩,⟨(R u107 Z1819 107),Z5339,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z5698,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3682,Z7128,(R u8 Z359 8)⟩,⟨Z1191,(R Z4964 u126 126),Z1191,Z1191⟩,⟨Z2018,Z5446,Z2018,Z2018⟩,⟨Z2772,Z5791,Z2772,Z2772⟩⟩,⟨⟨Z615,Z3880,Z7447,Z615⟩,⟨Z1447,Z5036,Z1447,Z1447⟩,⟨Z2201,Z5532,Z2201,Z2201⟩,⟨Z2880,Z6418,Z2880,Z2880⟩⟩,⟨⟨Z959,Z4420,Z7611,Z959⟩,⟨Z1607,Z5248,Z1607,Z1607⟩,⟨(R u109 Z2327 109),(R (R Z5609 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3176,Z6840,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R Z7002 u70 70),(R u65 Z130 65)⟩,⟨Z1106,Z4680,Z7789,Z1106⟩,⟨Z1873,(R Z5361 u126 126),Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R Z5729 u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,Z7167,(R u65 Z440 65)⟩,⟨(R u8 Z1209 8),(R (R Z4981 u26 26) u90 90),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2048,Z5475,Z2048,Z2048⟩,⟨Z2809,(R Z5829 u124 124),Z2809,Z2809⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4082,Z7485,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1501,(R Z5052 u126 126),Z1501,Z1501⟩,⟨(R u107 Z2230 107),(R Z5557 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2952,Z6550,Z2952,Z2952⟩⟩,⟨⟨Z991,(R (R Z4448 u26 26) u90 90),(R Z7652 u88 88),Z991⟩,⟨Z1623,Z5270,Z1623,Z1623⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5625 u26 26) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3241,Z6867,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3553,(R Z7031 u70 70),(R Z193 u72 72)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4922,Z7823,(R (R Z1144 u70 70) u88 88)⟩,⟨(R u45 Z1904 45),Z5393,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2666,Z5753,Z2666,Z2666⟩⟩,⟨⟨(R Z509 u90 90),Z3810,Z7279,(R Z509 u90 90)⟩,⟨Z1360,(R Z4999 u124 124),Z1360,Z1360⟩,⟨(R u8 Z2064 8),Z5495,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2834,Z5859,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z783 16),Z4208,Z7531,(R u16 Z783 16)⟩,⟨(R u78 Z1553 78),(R (R Z5209 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2249 43),Z5577,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3044 107),Z6735,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1007,Z4480,(R Z7672 u88 88),Z1007⟩,⟨Z1655,(R Z5289 u124 124),Z1655,Z1655⟩,⟨(R Z2486 u80 80),(R (R (R Z5641 u26 26) u90 90) u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3269,(R Z6904 u70 70),Z3269,Z3269⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3274,(R Z6933 u70 70),(R u1 Z5 1)⟩,⟨Z1018,Z4500,(R Z7680 u88 88),Z1018⟩,⟨(R Z1674 u80 80),(R Z5295 u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z5646 u26 26) u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3578,(R Z7041 u88 88),(R u65 Z237 65)⟩,⟨Z1149,Z4927,Z7838,Z1149⟩,⟨(R u109 Z1931 109),Z5408,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u124 124),(R Z5759 u126 126),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z3822,(R Z7399 u88 88),(R u43 Z530 43)⟩,⟨Z1383,Z5004,Z1383,Z1383⟩,⟨(R u8 Z2069 8),(R Z5501 u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2839,Z5865,Z2839,Z2839⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4240,Z7537,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1574,Z5215,Z1574,Z1574⟩,⟨(R u107 Z2270 107),(R Z5582 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3063,Z6747,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3311 u124 124) u126 126),(R Z6958 u70 70),(R u65 Z32 65)⟩,⟨Z1044,Z4568,Z7736,Z1044⟩,⟨Z1776,(R Z5311 u124 124),Z1776,Z1776⟩,⟨(R u49 Z2525 49),(R Z5670 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z346,Z3641,(R Z7109 u88 88),Z346⟩,⟨Z1166,Z4947,Z1166,Z1166⟩,⟨Z1972,(R (R Z5434 u26 26) u90 90),Z1972,Z1972⟩,⟨(R u113 Z2725 113),Z5779,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3863,(R Z7424 u88 88),(R u16 Z582 16)⟩,⟨Z1419,Z5022,Z1419,Z1419⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5518 u26 26) u90 90) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2864,Z6134,Z2864,Z2864⟩⟩,⟨⟨Z921,Z4366,Z7593,Z921⟩,⟨Z1591,(R (R Z5237 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2314 109),(R (R Z5598 u26 26) u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3121 45),(R Z6818 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3434,(R (R Z6978 u70 70) u88 88),(R Z87 u70 70)⟩,⟨Z1095,Z4628,Z7769,Z1095⟩,⟨Z1840,(R (R Z5345 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z5704,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3707,Z7138,(R u16 (R u8 Z364 8) 16)⟩,⟨(R Z1196 u88 88),Z4969,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2025,(R Z5452 u126 126),Z2025,Z2025⟩,⟨(R Z2782 u126 126),Z5802,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3885,Z7454,(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5041,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2210 43),Z5541,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2891 u88 88),Z6446,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z970,(R (R Z4429 u26 26) u90 90),(R Z7636 u88 88),Z970⟩,⟨Z1612,(R Z5256 u126 126),Z1612,Z1612⟩,⟨(R u45 Z2332 45),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z6848,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3498,(R Z7007 u70 70),(R u8 Z160 8)⟩,⟨Z1111,(R Z4700 u124 124),Z7794,Z1111⟩,⟨Z1881,Z5375,Z1881,Z1881⟩,⟨Z2628,(R Z5740 u124 124),Z2628,Z2628⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3760,(R Z7190 u88 88),(R (R Z480 u14 14) u26 26)⟩,⟨(R u8 Z1217 8),(R (R Z4986 u26 26) u90 90),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2053 8),Z5481,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2817,(R (R Z5835 u124 124) u126 126),Z2817,Z2817⟩⟩,⟨⟨Z724,Z4100,(R Z7502 u88 88),Z724⟩,⟨Z1514,Z5194,Z1514,Z1514⟩,⟨(R u107 Z2238 107),(R Z5563 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6693,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z996,(R (R Z4456 u26 26) u90 90),(R Z7657 u88 88),Z996⟩,⟨(R u16 Z1631 16),Z5276,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3252,Z6876,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3278,(R Z6937 u70 70),(R u65 Z19 65)⟩,⟨Z1025,Z4520,(R Z7684 u88 88),Z1025⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5299,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3591,Z7078,(R u8 Z260 8)⟩,⟨Z1153,Z4931,Z7846,Z1153⟩,⟨Z1949,(R Z5412 u124 124),Z1949,Z1949⟩,⟨(R Z2680 u124 124),Z5764,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z3827,Z7406,(R u107 Z547 107)⟩,⟨Z1394,Z5008,Z1394,Z1394⟩,⟨Z2080,(R (R Z5506 u124 124) u126 126),Z2080,Z2080⟩,⟨Z2844,(R (R Z5869 u124 124) u126 126),Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,Z7566,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,(R Z5220 u126 126),Z1579,Z1579⟩,⟨(R u107 Z2277 107),(R Z5586 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3067,(R Z6781 u88 88),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,(R Z6962 u70 70),(R u1 Z38 1)⟩,⟨Z1070,(R Z4584 u126 126),Z7740,Z1070⟩,⟨Z1781,Z5328,Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R Z5685 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3656,(R Z7113 u88 88),(R Z350 u72 72)⟩,⟨Z1173,Z4955,Z1173,Z1173⟩,⟨(R Z1991 u70 70),(R (R Z5438 u26 26) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2749,(R Z5783 u124 124),Z2749,Z2749⟩⟩,⟨⟨Z599,Z3873,(R Z7428 u88 88),Z599⟩,⟨Z1431,(R Z5026 u124 124),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5522,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,Z6330,Z2868,Z2868⟩⟩,⟨⟨Z932,Z4388,Z7602,Z932⟩,⟨Z1600,(R (R Z5241 u26 26) u90 90),Z1600,Z1600⟩,⟨(R u109 Z2319 109),(R (R Z5602 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3150 109),(R Z6823 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z6989 u70 70),(R u65 Z116 65)⟩,⟨Z1099,(R Z4644 u126 126),Z7774,Z1099⟩,⟨Z1858,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z5710,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3713,Z7142,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1202,Z4974,Z1202,Z1202⟩,⟨Z2032,Z5457,Z2032,Z2032⟩,⟨(R Z2786 u126 126),(R Z5809 u126 126),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4062,Z7459,(R u109 Z657 109)⟩,⟨Z1471,(R Z5045 u126 126),Z1471,Z1471⟩,⟨(R u43 Z2222 43),Z5547,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z6460 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z983,(R (R Z4434 u26 26) u90 90),(R Z7645 u88 88),Z983⟩,⟨Z1616,Z5262,Z1616,Z1616⟩,⟨(R u109 Z2356 109),(R (R Z5618 u26 26) u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3232,Z6852,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z182,Z3512,(R Z7015 u70 70),Z182⟩,⟨Z1115,(R Z4716 u126 126),Z7803,Z1115⟩,⟨Z1885,(R Z5380 u126 126),Z1885,Z1885⟩,⟨Z2647,(R Z5745 u126 126),Z2647,Z2647⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3765,Z7219,(R (R Z485 u14 14) u26 26)⟩,⟨Z1223,(R (R Z4990 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2057,(R Z5486 u126 126),Z2057,Z2057⟩,⟨Z2821,(R Z5844 u124 124),Z2821,Z2821⟩⟩,⟨⟨Z764,(R Z4116 u126 126),(R Z7506 u88 88),Z764⟩,⟨Z1519,Z5200,Z1519,Z1519⟩,⟨Z2242,(R Z5569 u124 124),Z2242,Z2242⟩,⟨Z2999,(R Z6716 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z1000,(R (R (R Z4464 u26 26) u90 90) u126 126),(R Z7662 u88 88),Z1000⟩,⟨(R u16 Z1639 16),Z5280,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2456,(R (R Z5634 u26 26) u90 90),Z2456,Z2456⟩,⟨Z3262,Z6883,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3282,(R Z6942 u70 70),(R u65 Z23 65)⟩,⟨Z1035,Z4540,Z7701,Z1035⟩,⟨Z1731,Z5303,Z1731,Z1731⟩,⟨(R u113 Z2517 113),Z5657,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3613,Z7092,(R u8 Z309 8)⟩,⟨Z1158,(R Z4935 u126 126),Z7851,Z1158⟩,⟨Z1959,(R Z5416 u124 124),Z1959,Z1959⟩,⟨(R u49 Z2694 49),Z5768,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3831,Z7412,(R u107 Z556 107)⟩,⟨Z1407,Z5012,Z1407,Z1407⟩,⟨Z2087,(R (R Z5510 u26 26) u90 90),Z2087,Z2087⟩,⟨Z2849,Z5978,Z2849,Z2849⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4300,(R Z7570 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1583,Z5225,Z1583,Z1583⟩,⟨(R u45 Z2301 45),(R (R Z5590 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3074,(R Z6794 u88 88),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R Z6970 u70 70),(R u1 Z44 1)⟩,⟨Z1077,Z4600,Z7750,Z1077⟩,⟨(R u43 Z1801 43),Z5335,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),Z5693,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3675,(R Z7117 u88 88),(R u8 Z356 8)⟩,⟨Z1188,Z4960,Z1188,Z1188⟩,⟨(R Z1995 u70 70),(R (R Z5442 u26 26) u90 90),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2763,(R Z5787 u124 124),Z2763,Z2763⟩⟩,⟨⟨(R Z612 u80 80),Z3877,(R Z7432 u88 88),(R Z612 u80 80)⟩,⟨(R Z1435 u26 26),(R Z5033 u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2177,(R Z5529 u124 124),Z2177,Z2177⟩,⟨Z2874,(R Z6404 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z941,Z4408,Z7607,Z941⟩,⟨Z1604,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1604,Z1604⟩,⟨(R u109 Z2324 109),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3171,(R Z6827 u88 88),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z6998 u70 70),(R u65 Z126 65)⟩,⟨Z1103,(R Z4664 u124 124),Z7783,Z1103⟩,⟨Z1867,Z5356,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z5718,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3719,Z7163,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1206,Z4978,Z1206,Z1206⟩,⟨Z2043,Z5463,Z2043,Z2043⟩,⟨Z2797,(R Z5816 u126 126),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4072 u26 26) u90 90),Z7481,(R u78 Z703 78)⟩,⟨Z1496,(R Z5049 u126 126),Z1496,Z1496⟩,⟨(R u107 Z2227 107),Z5553,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z6486 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z988,(R (R Z4442 u26 26) u90 90),(R Z7649 u88 88),Z988⟩,⟨Z1620,Z5267,Z1620,Z1620⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3237,Z6859,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3540,(R Z7027 u70 70),(R Z189 u72 72)⟩,⟨Z1139,(R Z4728 u124 124),Z7814,Z1139⟩,⟨Z1889,(R Z5388 u126 126),Z1889,Z1889⟩,⟨Z2660,(R (R Z5750 u124 124) u126 126),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z498 78),Z3794,(R Z7237 u88 88),(R u78 Z498 78)⟩,⟨(R Z1304 u90 90),Z4995,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2061,(R Z5491 u124 124),Z2061,Z2061⟩,⟨Z2830,(R Z5854 u124 124),Z2830,Z2830⟩⟩,⟨⟨(R Z775 u80 80),Z4200,(R Z7511 u88 88),(R Z775 u80 80)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5206 u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u43 Z2246 43),(R Z5574 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),(R Z6723 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1004,Z4473,(R Z7666 u88 88),Z1004⟩,⟨(R u16 Z1645 16),Z5284,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R Z2483 u80 80),(R (R Z5638 u26 26) u90 90),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3266,(R Z6895 u70 70),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3298,(R (R Z6947 u70 70) u88 88),(R u65 Z27 65)⟩,⟨Z1039,Z4556,Z7732,Z1039⟩,⟨Z1768,(R Z5307 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z5663,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z3620,Z7102,Z341⟩,⟨Z1162,Z4940,Z1162,Z1162⟩,⟨Z1965,Z5424,Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z5773,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3859,Z7419,(R u16 Z566 16)⟩,⟨Z1411,Z5017,Z1411,Z1411⟩,⟨(R Z2098 u72 72),(R (R Z5514 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2855,(R (R Z6054 u70 70) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z883,Z4340,(R Z7576 u88 88),Z883⟩,⟨Z1587,(R Z5232 u124 124),Z1587,Z1587⟩,⟨(R u45 Z2309 45),(R (R Z5594 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3078,(R Z6806 u88 88),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,(R (R Z6974 u70 70) u88 88),(R u65 Z65 65)⟩,⟨Z1090,(R Z4616 u126 126),Z7764,Z1090⟩,⟨(R u107 Z1827 107),(R (R Z5340 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z5699 u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3683,Z7131,(R u8 Z360 8)⟩,⟨Z1192,Z4965,Z1192,Z1192⟩,⟨Z2020,Z5447,Z2020,Z2020⟩,⟨Z2773,Z5792,Z2773,Z2773⟩⟩,⟨⟨(R Z616 u80 80),Z3881,Z7448,(R Z616 u80 80)⟩,⟨Z1456,Z5037,Z1456,Z1456⟩,⟨Z2202,Z5535,Z2202,Z2202⟩,⟨Z2883,Z6422,Z2883,Z2883⟩⟩,⟨⟨Z960,(R (R Z4422 u26 26) u90 90),Z7617,Z960⟩,⟨Z1608,Z5250,Z1608,Z1608⟩,⟨(R u109 Z2328 109),(R (R Z5610 u26 26) u90 90),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3179,Z6843,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z139,Z3491,(R Z7003 u70 70),Z139⟩,⟨Z1107,(R Z4684 u124 124),Z7790,Z1107⟩,⟨Z1875,Z5362,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z5730 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3735,Z7168,(R u65 Z446 65)⟩,⟨(R u8 Z1211 8),(R (R Z4982 u26 26) u90 90),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2049,Z5477,Z2049,Z2049⟩,⟨Z2810,(R Z5830 u126 126),Z2810,Z2810⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4084,Z7487,(R (R u78 Z720 78) u80 80)⟩,⟨Z1503,Z5053,Z1503,Z1503⟩,⟨(R u107 Z2232 107),Z5558,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,Z6553,Z2958,Z2958⟩⟩,⟨⟨Z992,(R (R Z4449 u26 26) u90 90),(R Z7653 u88 88),Z992⟩,⟨Z1624,Z5271,Z1624,Z1624⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5626 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3242,Z6868,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3557,(R Z7032 u70 70),(R u1 Z200 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4923,Z7825,(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1918 109),(R Z5394 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2667,Z5754,Z2667,Z2667⟩⟩,⟨⟨Z512,Z3811,Z7283,Z512⟩,⟨Z1361,(R Z5000 u126 126),Z1361,Z1361⟩,⟨(R u8 Z2065 8),(R Z5496 u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2835,(R (R Z5860 u124 124) u126 126),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z784 16),Z4220,Z7532,(R u16 Z784 16)⟩,⟨(R u78 Z1559 78),Z5210,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2250 43),(R Z5578 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),(R Z6736 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1008,Z4484,(R Z7674 u88 88),Z1008⟩,⟨Z1658,(R Z5290 u126 126),Z1658,Z1658⟩,⟨(R u49 Z2505 49),(R (R Z5642 u26 26) u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3270,(R (R Z6905 u70 70) u88 88),Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3275,(R (R Z6934 u70 70) u88 88),(R u1 Z8 1)⟩,⟨Z1019,(R Z4508 u126 126),(R Z7681 u88 88),Z1019⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5296 u126 126),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3581,Z7044,(R u65 Z239 65)⟩,⟨Z1150,Z4928,Z7842,Z1150⟩,⟨(R u109 Z1936 109),(R Z5409 u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2677,Z5760,Z2677,Z2677⟩⟩,⟨⟨(R u43 Z531 43),Z3823,Z7401,(R u43 Z531 43)⟩,⟨Z1385,Z5005,Z1385,Z1385⟩,⟨Z2076,(R Z5503 u124 124),Z2076,Z2076⟩,⟨Z2840,(R (R Z5866 u124 124) u126 126),Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4244 u124 124),Z7557,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1575,Z5216,Z1575,Z1575⟩,⟨(R u107 Z2272 107),Z5583,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3064,Z6751,Z3064,Z3064⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3312 u124 124) u126 126),(R (R Z6959 u70 70) u88 88),(R u65 Z34 65)⟩,⟨Z1064,Z4572,Z7737,Z1064⟩,⟨Z1778,(R Z5312 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z5671,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3652,(R Z7110 u88 88),(R Z347 u72 72)⟩,⟨Z1167,(R Z4949 u124 124),Z1167,Z1167⟩,⟨Z1981,(R (R Z5435 u26 26) u90 90),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z5780 u124 124),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z589,Z3864,(R Z7425 u88 88),Z589⟩,⟨Z1420,Z5023,Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5519 u26 26) u90 90) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2865,Z6182,Z2865,Z2865⟩⟩,⟨⟨Z922,(R (R Z4370 u26 26) u90 90),Z7597,Z922⟩,⟨Z1592,(R (R Z5238 u26 26) u90 90),Z1592,Z1592⟩,⟨(R u109 Z2315 109),(R (R Z5599 u26 26) u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3143 109),(R Z6819 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3436,(R (R Z6979 u70 70) u88 88),(R u1 Z91 1)⟩,⟨Z1096,Z4632,Z7770,Z1096⟩,⟨Z1841,(R (R Z5346 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R (R Z5705 u124 124) u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3708,Z7139,(R u8 Z365 8)⟩,⟨(R Z1197 u88 88),Z4971,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2026,Z5453,Z2026,Z2026⟩,⟨Z2783,(R Z5805 u126 126),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3886,Z7455,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1466,Z5042,Z1466,Z1466⟩,⟨(R u43 Z2211 43),Z5542,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2892 u88 88),(R Z6450 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z971,(R (R Z4430 u26 26) u90 90),(R Z7641 u88 88),Z971⟩,⟨Z1613,Z5257,Z1613,Z1613⟩,⟨(R u45 Z2334 45),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3184,Z6849,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z175,Z3500,(R Z7008 u70 70),Z175⟩,⟨Z1112,(R Z4704 u126 126),Z7796,Z1112⟩,⟨Z1882,Z5377,Z1882,Z1882⟩,⟨Z2635,Z5742,Z2635,Z2635⟩⟩,⟨⟨(R Z481 u14 14),Z3761,(R Z7203 u88 88),(R Z481 u14 14)⟩,⟨(R u8 Z1218 8),(R (R Z4987 u26 26) u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2054,Z5482,Z2054,Z2054⟩,⟨Z2818,(R Z5837 u126 126),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z730 16),Z4104,(R Z7503 u88 88),(R u16 Z730 16)⟩,⟨Z1515,(R (R Z5195 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u107 Z2239 107),(R Z5564 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6694,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z997,(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z7658 u88 88),Z997⟩,⟨(R u16 Z1633 16),Z5277,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5631 u26 26) u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3258,Z6877,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3279,(R Z6938 u70 70),(R u65 Z20 65)⟩,⟨Z1029,Z4524,(R Z7685 u88 88),Z1029⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5300 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3596,Z7080,(R u8 Z263 8)⟩,⟨Z1154,Z4932,Z7848,Z1154⟩,⟨Z1950,(R Z5413 u126 126),Z1950,Z1950⟩,⟨Z2681,(R Z5765 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z548 107),Z3828,Z7407,(R u107 Z548 107)⟩,⟨Z1395,(R Z5009 u124 124),Z1395,Z1395⟩,⟨Z2081,(R Z5507 u124 124),Z2081,Z2081⟩,⟨Z2845,(R Z5870 u124 124),Z2845,Z2845⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4262 u26 26) u90 90),(R Z7567 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,Z5221,Z1580,Z1580⟩,⟨(R u45 Z2297 45),(R (R Z5587 u26 26) u90 90),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3070,Z6783,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R Z6963 u70 70),(R u1 Z39 1)⟩,⟨Z1071,Z4588,Z7744,Z1071⟩,⟨Z1782,Z5330,Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z5686,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3658,(R Z7114 u88 88),(R Z351 u72 72)⟩,⟨Z1185,Z4957,Z1185,Z1185⟩,⟨(R Z1992 u70 70),(R (R Z5439 u26 26) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2750,(R Z5784 u126 126),Z2750,Z2750⟩⟩,⟨⟨Z605,Z3874,(R Z7429 u88 88),Z605⟩,⟨Z1432,(R Z5027 u126 126),Z1432,Z1432⟩,⟨Z2155,Z5524,Z2155,Z2155⟩,⟨Z2869,(R Z6354 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R Z933 u90 90),Z4392,Z7603,(R Z933 u90 90)⟩,⟨Z1601,(R (R Z5242 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R (R Z5603 u26 26) u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3151 109),(R Z6824 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z6992 u70 70),(R u65 Z117 65)⟩,⟨Z1100,Z4648,Z7778,Z1100⟩,⟨Z1859,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z5711,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3715,Z7143,(R u8 Z369 8)⟩,⟨Z1203,Z4975,Z1203,Z1203⟩,⟨Z2035,Z5460,Z2035,Z2035⟩,⟨Z2787,(R Z5811 u124 124),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z659 109),Z4064,Z7460,(R u109 Z659 109)⟩,⟨Z1477,Z5046,Z1477,Z1477⟩,⟨(R u43 Z2223 43),(R Z5548 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z6474 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z984,(R (R Z4436 u26 26) u90 90),(R Z7646 u88 88),Z984⟩,⟨Z1617,Z5263,Z1617,Z1617⟩,⟨(R u109 Z2357 109),(R (R Z5619 u26 26) u90 90),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3234,Z6853,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z183,Z3517,(R Z7018 u70 70),Z183⟩,⟨Z1126,Z4720,Z7808,Z1126⟩,⟨Z1886,Z5382,Z1886,Z1886⟩,⟨Z2648,Z5746,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z486 78),Z3773,Z7226,(R u78 Z486 78)⟩,⟨Z1254,Z4992,Z1254,Z1254⟩,⟨(R u8 Z2058 8),Z5487,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2822,(R Z5847 u124 124),Z2822,Z2822⟩⟩,⟨⟨(R Z772 u80 80),Z4120,(R Z7507 u88 88),(R Z772 u80 80)⟩,⟨Z1523,Z5203,Z1523,Z1523⟩,⟨(R u43 Z2243 43),(R Z5570 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R (R Z6719 u70 70) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1001,(R (R Z4466 u26 26) u90 90),(R Z7663 u88 88),Z1001⟩,⟨(R u16 Z1642 16),Z5281,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2475,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2475,Z2475⟩,⟨Z3263,(R (R Z6889 u70 70) u88 88),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3283,(R Z6943 u70 70),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),(R Z4544 u124 124),Z7708,(R Z1036 u88 88)⟩,⟨Z1742,(R Z5304 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2518 113),Z5658,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3615,Z7094,(R u8 Z310 8)⟩,⟨Z1159,Z4936,Z7852,Z1159⟩,⟨Z1960,(R Z5417 u126 126),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z5769,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3848,Z7413,(R u107 Z557 107)⟩,⟨Z1408,Z5013,Z1408,Z1408⟩,⟨Z2089,(R (R Z5511 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2851,(R Z5982 u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4304 u124 124),(R Z7571 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5227,Z1584,Z1584⟩,⟨(R u45 Z2306 45),(R (R Z5591 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3075,Z6796,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R (R Z6971 u70 70) u88 88),(R u1 Z45 1)⟩,⟨Z1082,Z4604,Z7759,Z1082⟩,⟨(R u107 Z1815 107),Z5336,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z5694,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3677,Z7119,(R u8 Z357 8)⟩,⟨Z1189,Z4962,Z1189,Z1189⟩,⟨Z1996,Z5443,Z1996,Z1996⟩,⟨Z2764,(R Z5788 u126 126),Z2764,Z2764⟩⟩,⟨⟨(R Z613 u80 80),Z3878,(R Z7433 u88 88),(R Z613 u80 80)⟩,⟨Z1444,(R Z5034 u126 126),Z1444,Z1444⟩,⟨Z2178,(R Z5530 u126 126),Z2178,Z2178⟩,⟨Z2877,Z6406,Z2877,Z2877⟩⟩,⟨⟨Z957,(R Z4412 u124 124),Z7608,Z957⟩,⟨Z1605,(R (R Z5246 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u109 Z2325 109),(R (R Z5607 u26 26) u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3173,(R Z6828 u88 88),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z6999 u70 70),(R u65 Z127 65)⟩,⟨Z1104,(R Z4668 u126 126),Z7787,Z1104⟩,⟨Z1869,Z5358,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z5720,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3721,Z7164,(R u8 Z376 8)⟩,⟨(R u8 Z1207 8),(R (R Z4979 u26 26) u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2044,Z5473,Z2044,Z2044⟩,⟨Z2804,Z5819,Z2804,Z2804⟩⟩,⟨⟨(R u78 Z716 78),Z4076,Z7482,(R u78 Z716 78)⟩,⟨Z1497,Z5050,Z1497,Z1497⟩,⟨(R u107 Z2228 107),Z5555,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z6488 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z989,(R (R Z4444 u26 26) u90 90),(R Z7650 u88 88),Z989⟩,⟨Z1621,Z5268,Z1621,Z1621⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3238,Z6861,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3545,(R Z7029 u70 70),(R Z190 u72 72)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4732 u126 126),Z7817,(R (R Z1142 u70 70) u88 88)⟩,⟨Z1890,Z5389,Z1890,Z1890⟩,⟨Z2661,(R Z5751 u124 124),Z2661,Z2661⟩⟩,⟨⟨Z500,Z3795,Z7253,Z500⟩,⟨(R Z1305 u90 90),Z4996,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2062 8),(R Z5492 u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2831,Z5856,Z2831,Z2831⟩⟩,⟨⟨Z776,(R (R Z4202 u26 26) u90 90),Z7525,Z776⟩,⟨Z1547,Z5207,Z1547,Z1547⟩,⟨(R u43 Z2247 43),(R Z5575 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R Z6725 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1005,Z4475,(R Z7668 u88 88),Z1005⟩,⟨Z1647,Z5287,Z1647,Z1647⟩,⟨(R Z2484 u80 80),(R (R Z5639 u26 26) u90 90),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3267,(R Z6897 u70 70),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3299,(R Z6949 u70 70),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),Z4560,Z7733,(R Z1040 u88 88)⟩,⟨Z1769,(R Z5308 u126 126),Z1769,Z1769⟩,⟨Z2522,Z5664,Z2522,Z2522⟩⟩,⟨⟨Z343,Z3633,Z7105,Z343⟩,⟨Z1163,Z4942,Z1163,Z1163⟩,⟨Z1967,(R (R Z5431 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z5776 u124 124),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3860,Z7421,(R u16 Z571 16)⟩,⟨Z1412,(R Z5018 u124 124),Z1412,Z1412⟩,⟨(R Z2099 u72 72),(R (R Z5515 u26 26) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2857,(R Z6086 u70 70),Z2857,Z2857⟩⟩,⟨⟨Z906,Z4354,(R Z7577 u88 88),Z906⟩,⟨Z1588,(R Z5233 u126 126),Z1588,Z1588⟩,⟨(R u45 Z2310 45),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,Z6808,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R (R Z6975 u70 70) u88 88),(R u65 Z69 65)⟩,⟨Z1091,Z4620,Z7765,Z1091⟩,⟨(R u107 Z1828 107),(R (R Z5341 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),(R Z5700 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3684,Z7133,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1193,(R (R Z4966 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2021,Z5448,Z2021,Z2021⟩,⟨Z2776,(R Z5793 u124 124),Z2776,Z2776⟩⟩,⟨⟨(R Z617 u80 80),Z3882,Z7449,(R Z617 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5038,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2203,Z5537,Z2203,Z2203⟩,⟨(R Z2888 u88 88),Z6430,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z967,(R (R Z4424 u26 26) u90 90),Z7628,Z967⟩,⟨Z1609,Z5252,Z1609,Z1609⟩,⟨Z2329,(R (R Z5611 u26 26) u90 90),Z2329,Z2329⟩,⟨Z3180,Z6844,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z141,Z3493,(R Z7004 u70 70),Z141⟩,⟨Z1108,(R Z4688 u126 126),Z7791,Z1108⟩,⟨Z1876,Z5367,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z5735 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3756,Z7170,(R u65 Z449 65)⟩,⟨(R u8 Z1213 8),(R (R Z4983 u26 26) u90 90),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2050,(R Z5478 u124 124),Z2050,Z2050⟩,⟨Z2813,Z5831,Z2813,Z2813⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4088,Z7488,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1506,(R (R Z5054 u124 124) u126 126),Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z5560,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2971 u26 26),Z6582,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z993,(R (R Z4450 u26 26) u90 90),(R Z7654 u88 88),Z993⟩,⟨Z1625,Z5273,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5627 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3244,Z6873,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3574,(R Z7033 u70 70),(R u65 Z231 65)⟩,⟨(R Z1146 u70 70),(R (R Z4924 u26 26) u90 90),Z7828,(R Z1146 u70 70)⟩,⟨(R u109 Z1924 109),Z5399,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,Z5755,Z2670,Z2670⟩⟩,⟨⟨(R u43 Z519 43),Z3813,Z7288,(R u43 Z519 43)⟩,⟨Z1362,Z5001,Z1362,Z1362⟩,⟨Z2066,(R Z5497 u126 126),Z2066,Z2066⟩,⟨Z2836,(R Z5862 u126 126),Z2836,Z2836⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4224,Z7533,(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5211,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2251 43),(R Z5579 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3047 u124 124),Z6739,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1009,Z4492,(R Z7677 u88 88),Z1009⟩,⟨Z1664,Z5291,Z1664,Z1664⟩,⟨(R u113 Z2506 113),(R (R Z5643 u26 26) u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3271,(R Z6914 u70 70),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3276,(R Z6935 u70 70),(R u1 Z12 1)⟩,⟨Z1023,Z4512,(R Z7682 u88 88),Z1023⟩,⟨(R (R Z1676 u80 80) u88 88),Z5297,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3582,(R Z7070 u88 88),(R Z244 u70 70)⟩,⟨Z1151,Z4929,Z7844,Z1151⟩,⟨Z1939,(R Z5410 u126 126),Z1939,Z1939⟩,⟨(R Z2678 u124 124),Z5761,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z3825,Z7402,(R u107 Z542 107)⟩,⟨Z1387,Z5006,Z1387,Z1387⟩,⟨Z2077,(R Z5504 u126 126),Z2077,Z2077⟩,⟨Z2841,(R Z5867 u124 124),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z796 16),(R Z4246 u126 126),Z7560,(R u16 Z796 16)⟩,⟨Z1576,Z5218,Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R (R Z5584 u124 124) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3065,Z6760,Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3313 u124 124) u126 126),(R Z6960 u70 70),Z35⟩,⟨Z1065,Z4576,Z7738,Z1065⟩,⟨Z1779,(R (R Z5314 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R Z5678 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3653,(R Z7111 u88 88),(R Z348 u72 72)⟩,⟨Z1168,(R (R Z4953 u26 26) u90 90),Z1168,Z1168⟩,⟨Z1983,(R (R Z5436 u26 26) u90 90),Z1983,Z1983⟩,⟨Z2734,(R Z5781 u126 126),Z2734,Z2734⟩⟩,⟨⟨Z593,Z3866,(R Z7426 u88 88),Z593⟩,⟨Z1422,Z5024,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5520 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2866,Z6298,Z2866,Z2866⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4372 u26 26) u90 90),Z7599,(R Z930 u90 90)⟩,⟨Z1597,(R (R Z5239 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u109 Z2316 109),(R (R Z5600 u26 26) u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3145 109),(R Z6820 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,(R (R Z6980 u70 70) u88 88),(R u1 Z100 1)⟩,⟨Z1097,Z4636,Z7772,Z1097⟩,⟨Z1847,(R (R Z5347 u26 26) u90 90),Z1847,Z1847⟩,⟨Z2574,(R Z5707 u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z366 8),Z3710,Z7140,(R u8 Z366 8)⟩,⟨(R Z1198 u88 88),Z4972,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2028,Z5455,Z2028,Z2028⟩,⟨(R Z2784 u126 126),Z5806,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3888,Z7456,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1467,Z5043,Z1467,Z1467⟩,⟨(R u43 Z2212 43),Z5543,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R Z6454 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z979,(R (R Z4431 u26 26) u90 90),(R Z7643 u88 88),Z979⟩,⟨Z1614,Z5258,Z1614,Z1614⟩,⟨(R u45 Z2335 45),(R (R Z5616 u26 26) u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z176,Z3501,(R Z7012 u70 70),Z176⟩,⟨Z1113,Z4708,Z7799,Z1113⟩,⟨Z1883,Z5378,Z1883,Z1883⟩,⟨Z2645,Z5743,Z2645,Z2645⟩⟩,⟨⟨(R Z483 u26 26),Z3762,(R Z7215 u88 88),(R Z483 u26 26)⟩,⟨(R u8 Z1220 8),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2055,Z5484,Z2055,Z2055⟩,⟨Z2819,(R Z5840 u124 124),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z732 16),Z4108,(R Z7504 u88 88),(R u16 Z732 16)⟩,⟨Z1516,Z5196,Z1516,Z1516⟩,⟨(R u107 Z2240 107),Z5565,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6709,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z998,(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z7659 u88 88),Z998⟩,⟨Z1634,Z5278,Z1634,Z1634⟩,⟨Z2435,(R (R Z5632 u26 26) u90 90),Z2435,Z2435⟩,⟨Z3260,Z6879,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3280,(R Z6940 u70 70),(R u65 Z21 65)⟩,⟨Z1030,Z4532,(R Z7686 u88 88),Z1030⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5301 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3599,(R Z7083 u88 88),Z300⟩,⟨Z1155,Z4933,Z7849,Z1155⟩,⟨Z1955,Z5414,Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R Z5766 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3829,Z7410,(R u107 Z551 107)⟩,⟨Z1403,(R Z5010 u126 126),Z1403,Z1403⟩,⟨Z2083,(R Z5508 u126 126),Z2083,Z2083⟩,⟨Z2846,(R Z5871 u126 126),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4280,(R Z7568 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1581,(R (R Z5222 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u45 Z2299 45),(R (R Z5588 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3071,Z6788,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R Z6967 u70 70),(R u1 Z42 1)⟩,⟨Z1072,Z4592,Z7746,Z1072⟩,⟨Z1784,Z5332,Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R Z5690 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3671,(R Z7115 u88 88),(R u8 Z354 8)⟩,⟨Z1186,Z4958,Z1186,Z1186⟩,⟨(R Z1993 u70 70),(R (R (R Z5440 u26 26) u90 90) u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2754,Z5785,Z2754,Z2754⟩⟩,⟨⟨Z607,Z3875,(R Z7430 u88 88),Z607⟩,⟨Z1433,Z5031,Z1433,Z1433⟩,⟨Z2175,Z5525,Z2175,Z2175⟩,⟨Z2871,Z6366,Z2871,Z2871⟩⟩,⟨⟨(R Z934 u90 90),Z4400,Z7604,(R Z934 u90 90)⟩,⟨Z1602,(R (R Z5243 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u109 Z2322 109),(R (R Z5604 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u126 126),(R Z6825 u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R Z6996 u70 70),(R u65 Z118 65)⟩,⟨Z1101,Z4652,Z7780,Z1101⟩,⟨Z1862,(R (R Z5351 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z5714 u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3716,Z7147,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1204 8),(R Z4976 u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2038,(R Z5461 u124 124),Z2038,Z2038⟩,⟨Z2795,Z5813,Z2795,Z2795⟩⟩,⟨⟨(R u109 Z660 109),Z4068,Z7466,(R u109 Z660 109)⟩,⟨Z1490,Z5047,Z1490,Z1490⟩,⟨(R u43 Z2225 43),(R Z5549 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z6478 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z985,(R (R Z4438 u26 26) u90 90),(R Z7647 u88 88),Z985⟩,⟨Z1618,(R Z5265 u124 124),Z1618,Z1618⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5620 u26 26) u90 90),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3235,Z6854,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z187,Z3521,(R Z7021 u70 70),Z187⟩,⟨Z1128,(R (R Z4722 u124 124) u126 126),Z7810,Z1128⟩,⟨Z1887,Z5384,Z1887,Z1887⟩,⟨Z2650,(R Z5747 u124 124),Z2650,Z2650⟩⟩,⟨⟨(R u78 Z492 78),Z3774,(R Z7233 u88 88),(R u78 Z492 78)⟩,⟨(R Z1275 u26 26),Z4993,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2059 8),Z5488,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2823,(R (R Z5850 u124 124) u126 126),Z2823,Z2823⟩⟩,⟨⟨(R Z773 u80 80),Z4194,(R Z7508 u88 88),(R Z773 u80 80)⟩,⟨Z1528,Z5204,Z1528,Z1528⟩,⟨(R u43 Z2244 43),Z5571,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),(R Z6721 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1002,(R (R Z4468 u26 26) u90 90),(R Z7664 u88 88),Z1002⟩,⟨Z1643,(R Z5282 u124 124),Z1643,Z1643⟩,⟨Z2478,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2478,Z2478⟩,⟨Z3264,(R Z6891 u70 70),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3284,(R Z6944 u70 70),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),(R Z4548 u126 126),Z7718,(R Z1037 u88 88)⟩,⟨Z1754,(R Z5305 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z5659,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z320,Z3616,(R Z7095 u88 88),Z320⟩,⟨Z1160,Z4938,Z1160,Z1160⟩,⟨Z1962,(R (R Z5418 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z5771 u124 124),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3854,Z7414,(R u107 Z558 107)⟩,⟨Z1409,Z5014,Z1409,Z1409⟩,⟨Z2092,(R (R Z5512 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2853,(R Z6050 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4308 u126 126),(R Z7573 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,Z5229,Z1585,Z1585⟩,⟨(R u45 Z2307 45),(R (R Z5592 u26 26) u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3076,Z6797,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R (R Z6972 u70 70) u88 88),(R u65 Z63 65)⟩,⟨Z1083,Z4608,Z7761,Z1083⟩,⟨(R u107 Z1818 107),(R Z5338 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),(R Z5696 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3680,Z7125,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1190,(R Z4963 u124 124),Z1190,Z1190⟩,⟨Z2017,Z5445,Z2017,Z2017⟩,⟨Z2770,Z5789,Z2770,Z2770⟩⟩,⟨⟨(R Z614 u80 80),Z3879,Z7444,(R Z614 u80 80)⟩,⟨Z1445,Z5035,Z1445,Z1445⟩,⟨Z2179,Z5531,Z2179,Z2179⟩,⟨Z2878,Z6410,Z2878,Z2878⟩⟩,⟨⟨Z958,(R Z4416 u126 126),Z7610,Z958⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨(R u109 Z2326 109),(R (R Z5608 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3174,Z6839,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R Z7000 u70 70),(R u65 Z128 65)⟩,⟨Z1105,Z4676,Z7788,Z1105⟩,⟨Z1870,(R Z5360 u124 124),Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z5727,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3722,Z7165,(R u1 Z414 1)⟩,⟨Z1208,(R (R Z4980 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2046,Z5474,Z2046,Z2046⟩,⟨Z2807,Z5828,Z2807,Z2807⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4080,Z7484,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1500,(R Z5051 u124 124),Z1500,Z1500⟩,⟨(R u107 Z2229 107),(R Z5556 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,(R Z6492 u88 88),Z2947,Z2947⟩⟩,⟨⟨Z990,(R (R Z4446 u26 26) u90 90),(R Z7651 u88 88),Z990⟩,⟨Z1622,Z5269,Z1622,Z1622⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5624 u26 26) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3239,Z6862,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3547,(R Z7030 u70 70),(R Z192 u72 72)⟩,⟨(R Z1143 u88 88),Z4921,Z7819,(R Z1143 u88 88)⟩,⟨(R u45 Z1892 45),Z5392,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,(R Z5752 u126 126),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z503 78),Z3800,Z7270,(R u78 Z503 78)⟩,⟨Z1306,Z4997,Z1306,Z1306⟩,⟨Z2063,Z5493,Z2063,Z2063⟩,⟨Z2833,(R Z5858 u126 126),Z2833,Z2833⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4204 u26 26) u90 90),Z7526,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u78 Z1548 78),Z5208,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2248 43),Z5576,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),(R Z6727 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1006,Z4476,(R Z7671 u88 88),Z1006⟩,⟨Z1652,Z5288,Z1652,Z1652⟩,⟨(R Z2485 u80 80),(R (R (R Z5640 u26 26) u90 90) u124 124),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3268,(R Z6899 u70 70),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3300,(R Z6950 u70 70),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),Z4562,Z7734,(R Z1041 u88 88)⟩,⟨Z1772,Z5309,Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z5665,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z344,Z3637,(R Z7107 u88 88),Z344⟩,⟨Z1164,Z4944,Z1164,Z1164⟩,⟨Z1969,(R (R Z5432 u26 26) u90 90),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z5777 u126 126),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3861,Z7422,(R u16 Z576 16)⟩,⟨Z1413,(R Z5019 u126 126),Z1413,Z1413⟩,⟨(R Z2100 u72 72),(R (R Z5516 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2858,(R Z6094 u70 70),Z2858,Z2858⟩⟩,⟨⟨(R Z907 u26 26),Z4356,Z7584,(R Z907 u26 26)⟩,⟨Z1589,(R (R Z5235 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u45 Z2312 45),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),Z6809,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R (R Z6976 u70 70) u88 88),(R u65 Z70 65)⟩,⟨Z1093,Z4624,Z7766,Z1093⟩,⟨Z1833,(R (R Z5342 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z5701,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3686,Z7134,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1194,Z4967,Z1194,Z1194⟩,⟨Z2022,Z5450,Z2022,Z2022⟩,⟨Z2779,(R Z5794 u126 126),Z2779,Z2779⟩⟩,⟨⟨Z618,Z3883,Z7451,Z618⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5039 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2204,(R Z5539 u124 124),Z2204,Z2204⟩,⟨(R Z2889 u88 88),Z6434,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z968,(R (R Z4426 u26 26) u90 90),Z7629,Z968⟩,⟨Z1610,Z5253,Z1610,Z1610⟩,⟨(R u45 Z2330 45),(R (R Z5612 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3181,Z6846,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3495,(R Z7005 u70 70),(R u8 Z158 8)⟩,⟨Z1109,Z4692,Z7792,Z1109⟩,⟨Z1879,Z5368,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z5738,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3758,Z7172,Z455⟩,⟨Z1214,(R (R Z4984 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2051,(R Z5479 u126 126),Z2051,Z2051⟩,⟨Z2815,(R Z5832 u124 124),Z2815,Z2815⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4092,(R Z7489 u88 88),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1507,(R Z5055 u124 124),Z1507,Z1507⟩,⟨(R u107 Z2234 107),Z5561,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6594,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z994,(R (R Z4452 u26 26) u90 90),(R Z7655 u88 88),Z994⟩,⟨Z1626,(R Z5274 u124 124),Z1626,Z1626⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5628 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3246,Z6874,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3575,(R Z7034 u70 70),(R u65 Z232 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4925,Z7832,(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z1925 109),Z5402,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,Z5757,Z2673,Z2673⟩⟩,⟨⟨(R u43 Z522 43),Z3818,Z7289,(R u43 Z522 43)⟩,⟨Z1365,Z5002,Z1365,Z1365⟩,⟨(R u8 Z2067 8),Z5498,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2837,(R Z5863 u124 124),Z2837,Z2837⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4232,Z7534,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1572,Z5213,Z1572,Z1572⟩,⟨(R u43 Z2252 43),Z5580,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3057,Z6740,Z3057,Z3057⟩⟩,⟨⟨Z1014,Z4496,(R Z7678 u88 88),Z1014⟩,⟨(R (R Z1672 u80 80) u88 88),Z5292,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3272,(R Z6916 u70 70),Z3272,Z3272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35958 ok35958)
