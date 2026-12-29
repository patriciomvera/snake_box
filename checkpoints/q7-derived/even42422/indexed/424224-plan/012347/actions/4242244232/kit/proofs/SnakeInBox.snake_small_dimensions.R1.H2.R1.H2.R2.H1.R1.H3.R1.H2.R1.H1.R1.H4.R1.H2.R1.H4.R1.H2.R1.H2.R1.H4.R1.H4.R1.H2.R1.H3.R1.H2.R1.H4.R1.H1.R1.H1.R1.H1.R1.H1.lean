import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33382 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 8596275604768780) (lf 3589)) (node (lf 85543) (lf 7472850127589392) (lf 8601228238968880) (lf 85543)) (node (lf 25954185905) (lf 47737902) (lf 25954185905) (lf 25954185905)) (node (lf 117443) (lf 15349983509524) (lf 117443) (lf 117443))) (node (node (lf 10464723799172) (lf 213345) (lf 8386956345506830) (lf 10464723799172)) (node (lf 14645746213) (lf 24467500056) (lf 14645746213) (lf 14645746213)) (node (lf 54367883) (lf 13219135520826) (lf 54367883) (lf 54367883)) (node (lf 32273451208) (lf 15350794586154) (lf 32273451208) (lf 32273451208))) (node (node (lf 10884489743) (lf 15419376713758) (lf 48265272) (lf 10884489743)) (node (lf 25950509713) (lf 6768202486936606) (lf 25950509713) (lf 25950509713)) (node (lf 32401366733) (lf 8459669337063496) (lf 32401366733) (lf 32401366733)) (node (lf 15195755057) (lf 15972899016766) (lf 15195755057) (lf 15195755057))) (node (node (lf 6414433838244998) (lf 58803808) (lf 11704606938150) (lf 6414433838244998)) (node (lf 16257413673) (lf 16518473613352) (lf 16257413673) (lf 16257413673)) (node (lf 8670640303869078) (lf 15348369744904) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65922747) (lf 6485350165793800) (lf 65922747) (lf 65922747)))) (node (node (node (lf 83595) (lf 208179) (lf 8597100238495756) (lf 83595)) (node (lf 14103629349) (lf 27686640656) (lf 14319978842172) (lf 14103629349)) (node (lf 5840189336935760900) (lf 17344184225838) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576901) (lf 114236) (lf 27576901) (lf 27576901))) (node (node (lf 40705675) (lf 204141) (lf 22323153956) (lf 40705675)) (node (lf 16241060825228) (lf 8458288505067544) (lf 16241060825228) (lf 16241060825228)) (node (lf 31863445189) (lf 8458842824288314) (lf 31863445189) (lf 31863445189)) (node (lf 8812479994762410) (lf 15352406777904) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28097979023) (lf 14044990838828) (lf 31993683006) (lf 28097979023)) (node (lf 63794867) (lf 8880501778585630) (lf 63794867) (lf 63794867)) (node (lf 32405562001) (lf 16520086347852) (lf 32405562001) (lf 32405562001)) (node (lf 32409246385) (lf 16386432490600) (lf 32409246385) (lf 32409246385))) (node (node (lf 7612489329617032) (lf 8454714018508816) (lf 16240104994854) (lf 7612489329617032)) (node (lf 25684694683) (lf 17344721098792) (lf 25684694683) (lf 25684694683)) (node (lf 59093657) (lf 58529804) (lf 59093657) (lf 59093657)) (node (lf 32830017) (lf 7330462296989704) (lf 32830017) (lf 32830017)))) (node (node (node (lf 43324037) (lf 206149) (lf 22317386766) (lf 43324037)) (node (lf 14107824649) (lf 7047752515075096) (lf 8177093504442430) (lf 14107824649)) (node (lf 14112034373) (lf 58769454) (lf 14112034373) (lf 14112034373)) (node (lf 64342693) (lf 28362962980) (lf 64342693) (lf 64342693))) (node (node (lf 53811851) (lf 217465) (lf 27960844326) (lf 53811851)) (node (lf 14914706987) (lf 30104666136) (lf 14914706987) (lf 14914706987)) (node (lf 28105873039) (lf 8880231464079424) (lf 28105873039) (lf 28105873039)) (node (lf 34020383405) (lf 15972895871026) (lf 34020383405) (lf 34020383405))) (node (node (lf 47000211) (lf 16518895689786) (lf 8314941286140964) (lf 47000211)) (node (lf 32797451412) (lf 32253730846) (lf 32797451412) (lf 32797451412)) (node (lf 15725791765) (lf 8459670947676244) (lf 15725791765) (lf 15725791765)) (node (lf 30729779) (lf 5991119685426184) (lf 30729779) (lf 30729779))) (node (node (lf 78988) (lf 14587878461456) (lf 8597654020845610) (lf 78988)) (node (lf 97855) (lf 17349552955432) (lf 97855) (lf 97855)) (node (lf 128667) (lf 15350786721804) (lf 128667) (lf 128667)) (node (lf 203021) (lf 16373517940744) (lf 203021) (lf 203021)))) (node (node (node (lf 39657095) (lf 221519) (lf 8385307078052878) (lf 39657095)) (node (lf 8200149547) (lf 7048714587756568) (lf 8200149547) (lf 8200149547)) (node (lf 31325522569) (lf 8880230121902134) (lf 31325522569) (lf 31325522569)) (node (lf 16270021193) (lf 29974100006) (lf 16270021193) (lf 16270021193))) (node (node (lf 27821153927) (lf 17339223439376) (lf 23936918576) (lf 27821153927)) (node (lf 8737020457) (lf 7259821627168798) (lf 8737020457) (lf 8737020457)) (node (lf 15192072783) (lf 17343110508608) (lf 15192072783) (lf 15192072783)) (node (lf 12885191690853422) (lf 16795920558136) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 55913093) (lf 14595960645708) (lf 12666411184164) (lf 55913093)) (node (lf 33199842983) (lf 12806265531432) (lf 33199842983) (lf 33199842983)) (node (lf 36375) (lf 62976112) (lf 36375) (lf 36375)) (node (lf 31780407) (lf 27952979976) (lf 31780407) (lf 31780407))) (node (node (lf 20003) (lf 16512031153168) (lf 8386136275182640) (lf 20003)) (node (lf 25819968694) (lf 27425544236) (lf 25819968694) (lf 25819968694)) (node (lf 12391577405141072) (lf 14523737596942) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 220441) (lf 22316862476) (lf 220441) (lf 220441))))) (node (node (node (node (lf 9735) (lf 204075) (lf 11701117277196) (lf 9735)) (node (lf 5299825134215644166) (lf 8880225021628432) (lf 15967641958456) (lf 5299825134215644166)) (node (lf 50691248) (lf 48788526) (lf 50691248) (lf 50691248)) (node (lf 118467) (lf 16247765915668) (lf 118467) (lf 118467))) (node (node (lf 13764334260870) (lf 221537) (lf 23661142036) (lf 13764334260870)) (node (lf 23801976461) (lf 7190826466705432) (lf 23801976461) (lf 23801976461)) (node (lf 10891856397) (lf 7261749530628154) (lf 10891856397) (lf 10891856397)) (node (lf 29152811) (lf 16247771682858) (lf 29152811) (lf 29152811))) (node (node (lf 10884489737) (lf 51199006) (lf 31723673656) (lf 10884489737)) (node (lf 25816291472) (lf 25005945886) (lf 25816291472) (lf 25816291472)) (node (lf 32405562063) (lf 32264740936) (lf 32405562063) (lf 32405562063)) (node (lf 29678185) (lf 14527778299972) (lf 29678185) (lf 29678185))) (node (node (lf 9855475836790792) (lf 63014512) (lf 12116923801638) (lf 9855475836790792)) (node (lf 48590489) (lf 14045636759592) (lf 48590489) (lf 48590489)) (node (lf 31765077) (lf 29966235656) (lf 31765077) (lf 31765077)) (node (lf 32828013) (lf 8314937528044552) (lf 32828013) (lf 32828013)))) (node (node (node (lf 68101) (lf 219447) (lf 13487825778700) (lf 68101)) (node (lf 7661178377) (lf 15412521648144) (lf 16793889441852) (lf 7661178377)) (node (lf 7473132551373956) (lf 16520084232238) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28625445) (lf 60931688) (lf 28625445) (lf 28625445))) (node (node (lf 53302923) (lf 205711) (lf 43022372) (lf 53302923)) (node (lf 6589011471) (lf 8458425944022040) (lf 6589011471) (lf 6589011471)) (node (lf 31864494733) (lf 8459667458015290) (lf 31864494733) (lf 31864494733)) (node (lf 16806894125) (lf 16247773255728) (lf 16806894125) (lf 16806894125))) (node (node (lf 28097979017) (lf 17343525746732) (lf 31998401616) (lf 28097979017)) (node (lf 48588453) (lf 8880639217540126) (lf 48588453) (lf 48588453)) (node (lf 8459670569719952) (lf 53538892) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 32408720081) (lf 16386969361516) (lf 32408720081) (lf 32408720081))) (node (node (lf 81563) (lf 10877015178256) (lf 8389845784776742) (lf 81563)) (node (lf 13081846043802) (lf 16520352668712) (lf 13081846043802) (lf 13081846043802)) (node (lf 47691) (lf 15346760174604) (lf 47691) (lf 47691)) (node (lf 31777377) (lf 12250336224264) (lf 31777377) (lf 31777377)))) (node (node (node (lf 51714693) (lf 214345) (lf 37255182) (lf 51714693)) (node (lf 5372024291182269986) (lf 21246262296) (lf 8390126299830352) (lf 5372024291182269986)) (node (lf 10890807817) (lf 33855434798) (lf 10890807817) (lf 10890807817)) (node (lf 27577895) (lf 15972892200996) (lf 27577895) (lf 27577895))) (node (node (lf 53813901) (lf 213919) (lf 32792700966) (lf 53813901)) (node (lf 14910508559) (lf 17337741799448) (lf 14910508559) (lf 14910508559)) (node (lf 7825252091006094) (lf 14044574554176) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34019318445) (lf 16795918985266) (lf 34019318445) (lf 34019318445))) (node (node (lf 9716662359303172) (lf 14594751899712) (lf 11704338502692) (lf 9716662359303172)) (node (lf 7664854567) (lf 23116929064) (lf 7664854567) (lf 7664854567)) (node (lf 6128982939130169364) (lf 16521160089684) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 8813030826419378) (lf 8172550771186696) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10069194215795726) (lf 17336668016656) (lf 15965762910250) (lf 10069194215795726)) (node (lf 8740695599) (lf 66123816) (lf 8740695599) (lf 8740695599)) (node (lf 32817757) (lf 15972885909516) (lf 32817757) (lf 32817757)) (node (lf 211217) (lf 8316586795498504) (lf 211217) (lf 211217)))) (node (node (node (lf 52252295) (lf 214357) (lf 12113702576142) (lf 52252295)) (node (lf 6051088909) (lf 23125317656) (lf 6051088909) (lf 6051088909)) (node (lf 31329718921) (lf 8459666921144374) (lf 31329718921) (lf 31329718921)) (node (lf 6489413298765219912) (lf 14527770435622) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 10877042234502) (lf 26212323352) (lf 26352846896) (lf 10877042234502)) (node (lf 15183667757) (lf 12803044301854) (lf 15183667757) (lf 15183667757)) (node (lf 15187876425) (lf 7895344989902920) (lf 15187876425) (lf 15187876425)) (node (lf 32275027174) (lf 28371355708) (lf 32275027174) (lf 32275027174))) (node (node (lf 8139287) (lf 53577292) (lf 13491047004196) (lf 8139287)) (node (lf 8668436978558102) (lf 17341768297512) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111303) (lf 14518635730952) (lf 111303) (lf 111303)) (node (lf 31780469) (lf 32784836616) (lf 31780469) (lf 31780469))) (node (node (lf 85667) (lf 12526303603728) (lf 13492657616944) (lf 85667)) (node (lf 25684438174) (lf 14591646017580) (lf 25684438174) (lf 25684438174)) (node (lf 59096272) (lf 29967808526) (lf 59096272) (lf 59096272)) (node (lf 217375) (lf 36730892) (lf 217375) (lf 217375))))) (node (node (node (node (lf 75397) (lf 203057) (lf 8315212942824460) (lf 75397)) (node (lf 24471487622) (lf 8458287431325712) (lf 8175855748545592) (lf 24471487622)) (node (lf 102083) (lf 25801293870) (lf 102083) (lf 102083)) (node (lf 120483) (lf 55399466) (lf 120483) (lf 120483))) (node (node (lf 11278859) (lf 199017) (lf 11427313110036) (lf 11278859)) (node (lf 31855040141) (lf 8879676339552280) (lf 31855040141) (lf 31855040141)) (node (lf 5984022775292528652) (lf 26892341306) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65919723) (lf 15348380230704) (lf 65919723) (lf 65919723))) (node (node (lf 9575653213215756) (lf 27431573544) (lf 51415100) (lf 9575653213215756)) (node (lf 32262677136) (lf 8879677144858654) (lf 32262677136) (lf 32262677136)) (node (lf 32401365705) (lf 7895482965728332) (lf 32401365705) (lf 32401365705)) (node (lf 29678129) (lf 16795923703876) (lf 29678129) (lf 29678129))) (node (node (lf 9857679021583368) (lf 66143868) (lf 7330603762476070) (lf 9857679021583368)) (node (lf 95803) (lf 16519547359272) (lf 95803) (lf 95803)) (node (lf 25473561) (lf 15972884860936) (lf 25473561) (lf 25473561)) (node (lf 34023009005) (lf 6485625043702792) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 5511685) (lf 207165) (lf 16374054811660) (lf 5511685)) (node (lf 6587435529) (lf 8882973800718352) (lf 16795500060732) (lf 6587435529)) (node (lf 20746823) (lf 27680349230) (lf 20746823) (lf 20746823)) (node (lf 62247653) (lf 64077428) (lf 62247653) (lf 62247653))) (node (node (lf 9432437527680004) (lf 200053) (lf 31718430756) (lf 9432437527680004)) (node (lf 14911036967) (lf 7895888303269912) (lf 14911036967) (lf 14911036967)) (node (lf 16245767640204) (lf 16517670428730) (lf 16245767640204) (lf 16245767640204)) (node (lf 6561611630829422636) (lf 14524552343602) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 14317311564936) (lf 32263430190) (lf 32005741676) (lf 14317311564936)) (node (lf 64317093) (lf 8881051534403614) (lf 64317093) (lf 64317093)) (node (lf 43603) (lf 28508203086) (lf 43603) (lf 43603)) (node (lf 16593399697616) (lf 18826139656) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 41760403) (lf 10877036149776) (lf 6908254392180778) (lf 41760403)) (node (lf 17205014647962) (lf 28485658664) (lf 17205014647962) (lf 17205014647962)) (node (lf 114379) (lf 14523737072652) (lf 114379) (lf 114379)) (node (lf 199555) (lf 8175436989231112) (lf 199555) (lf 199555)))) (node (node (node (lf 69127) (lf 212301) (lf 31712663566) (lf 69127)) (node (lf 31590275755) (lf 13764315336728) (lf 31590275755) (lf 31590275755)) (node (lf 5911824443228325896) (lf 7894105623393334) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64869095) (lf 15347303863334) (lf 64869095) (lf 64869095))) (node (node (lf 53828237) (lf 13426105548816) (lf 44595242) (lf 53828237)) (node (lf 8737021485) (lf 13765120643102) (lf 8737021485) (lf 8737021485)) (node (lf 107089) (lf 8880643780942912) (lf 107089) (lf 107089)) (node (lf 8882986311850156) (lf 14526164535352) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 40184467) (lf 50415168) (lf 8315216164049956) (lf 40184467)) (node (lf 25684176551) (lf 27400363048) (lf 25684176551) (lf 25684176551)) (node (lf 14872050501780) (lf 55636052) (lf 14872050501780) (lf 14872050501780)) (node (lf 13096848487663700) (lf 22315813896) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 5155429569463331854) (lf 7259819748120592) (lf 6909216464862250) (lf 5155429569463331854)) (node (lf 8471211551) (lf 12804939609132) (lf 8471211551) (lf 8471211551)) (node (lf 114271) (lf 16795909023756) (lf 114271) (lf 114271)) (node (lf 220433) (lf 8319473013542920) (lf 220433) (lf 220433)))) (node (node (node (lf 5509489161) (lf 213335) (lf 13075775780878) (lf 5509489161)) (node (lf 14641550861) (lf 14588952206360) (lf 14641550861) (lf 14641550861)) (node (lf 8177644761352328) (lf 32260022326) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489413298764681256) (lf 16247770634278) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 14177456430726) (lf 14044985595928) (lf 31990012976) (lf 14177456430726)) (node (lf 15179469329) (lf 21237881886) (lf 15179469329) (lf 15179469329)) (node (lf 15187876369) (lf 27432884296) (lf 15187876369) (lf 15187876369)) (node (lf 32139496654) (lf 31193878588) (lf 32139496654) (lf 32139496654))) (node (node (lf 41759383) (lf 15421668114516) (lf 16377276037156) (lf 41759383)) (node (lf 94777) (lf 14593515615272) (lf 94777) (lf 94777)) (node (lf 126675) (lf 35694088) (lf 126675) (lf 126675)) (node (lf 16271069753) (lf 6485212726839304) (lf 16271069753) (lf 16271069753))) (node (node (lf 10276865685341188) (lf 7190825392963600) (lf 16378886649904) (lf 10276865685341188)) (node (lf 17071677) (lf 16515791380524) (lf 17071677) (lf 17071677)) (node (lf 58981) (lf 15972886433806) (lf 58981) (lf 58981)) (node (lf 204069) (lf 5992632050796556) (lf 204069) (lf 204069))))) (node (node (node (node (lf 75399) (lf 199987) (lf 6697144131543052) (lf 75399)) (node (lf 15829951136902) (lf 7895474912664592) (lf 15968447265852) (lf 15829951136902)) (node (lf 13578310213) (lf 14595394670638) (lf 13578310213) (lf 13578310213)) (node (lf 8530729332999330) (lf 58549298) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 37558923) (lf 209257) (lf 12114507882516) (lf 37558923)) (node (lf 31855037069) (lf 8458013627158552) (lf 31855037069) (lf 31855037069)) (node (lf 5984586550283110412) (lf 27429214266) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62772939) (lf 29976721456) (lf 62772939) (lf 62772939))) (node (node (lf 23794622093) (lf 32263430184) (lf 62446652) (lf 23794622093)) (node (lf 10774259140674578) (lf 8880226900676638) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 32401365649) (lf 28507678796) (lf 32401365649) (lf 32401365649)) (node (lf 15194169905) (lf 16247781644368) (lf 15194169905) (lf 15194169905))) (node (node (lf 29173822089) (lf 7047339124469776) (lf 13078997006374) (lf 29173822089)) (node (lf 16524801579) (lf 14183613110312) (lf 16524801579) (lf 16524801579)) (node (lf 59093717) (lf 16795907975176) (lf 59093717) (lf 59093717)) (node (lf 34022746348) (lf 8174474916549640) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 18098693) (lf 198981) (lf 8319473550413836) (lf 18098693)) (node (lf 14103628297) (lf 33860679696) (lf 16386939738172) (lf 14103628297)) (node (lf 60661447) (lf 55617582) (lf 60661447) (lf 60661447)) (node (lf 64346853) (lf 14523474927652) (lf 64346853) (lf 64346853))) (node (node (lf 9434640309819908) (lf 203659) (lf 24739606566) (lf 9434640309819908)) (node (lf 8468059687) (lf 28494047256) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853485732934) (lf 48820282) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34019333837) (lf 14526162962482) (lf 34019333837) (lf 34019333837))) (node (node (lf 13381139) (lf 99886) (lf 6485353923890212) (lf 13381139)) (node (lf 64320149) (lf 8881876168130590) (lf 64320149) (lf 64320149)) (node (lf 108179) (lf 32266313806) (lf 108179) (lf 108179)) (node (lf 16593398636720) (lf 9638996088840) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 49100427) (lf 13213483683856) (lf 8597104265027626) (lf 49100427)) (node (lf 21723960603692) (lf 30096277544) (lf 21723960603692) (lf 21723960603692)) (node (lf 128723) (lf 29967284236) (lf 128723) (lf 128723)) (node (lf 209815) (lf 13487288907784) (lf 209815) (lf 209815)))) (node (node (node (lf 37556871) (lf 210255) (lf 11289068849166) (lf 37556871)) (node (lf 8245948021818506) (lf 16513104891928) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28104298121) (lf 7190830493237302) (lf 28104298121) (lf 28104298121)) (node (lf 64868007) (lf 15348377609254) (lf 64868007) (lf 64868007))) (node (node (lf 10611335695) (lf 16518884679696) (lf 31183130666) (lf 10611335695)) (node (lf 15179472425) (lf 16513910198302) (lf 15179472425) (lf 15179472425)) (node (lf 10892384785) (lf 28504533056) (lf 10892384785) (lf 10892384785)) (node (lf 12885191691914318) (lf 16246164740152) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 78485) (lf 16519569137736) (lf 7330466055086116) (lf 78485)) (node (lf 33200369319) (lf 32241638440) (lf 33200369319) (lf 33200369319)) (node (lf 48729) (lf 17347405475936) (lf 48729) (lf 48729)) (node (lf 66448101) (lf 24731742216) (lf 66448101) (lf 66448101))) (node (node (lf 15281266963598) (lf 12801165253648) (lf 8319477576945706) (lf 15281266963598)) (node (lf 25954186911) (lf 13767012290604) (lf 25954186911) (lf 25954186911)) (node (lf 115423) (lf 15346492262414) (lf 115423) (lf 115423)) (node (lf 213273) (lf 9776971914252) (lf 213273) (lf 213273)))) (node (node (node (lf 4758337232222555140) (lf 215387) (lf 16236883769358) (lf 4758337232222555140)) (node (lf 8200149517) (lf 7049401782529048) (lf 8200149517) (lf 8200149517)) (node (lf 20748875) (lf 7050093540704314) (lf 20748875) (lf 20748875)) (node (lf 32273452260) (lf 15348110221354) (lf 32273452260) (lf 32273452260))) (node (node (lf 6581132813) (lf 17339225536536) (lf 25548061746) (lf 6581132813)) (node (lf 5480321169996402704) (lf 7893827524258846) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 15192072721) (lf 27701320776) (lf 15192072721) (lf 15192072721)) (node (lf 15195757137) (lf 31999188028) (lf 15195757137) (lf 15195757137))) (node (node (lf 48049811) (lf 16522790363232) (lf 8319476771639332) (lf 48049811)) (node (lf 7664849433) (lf 17342305170472) (lf 7664849433) (lf 7664849433)) (node (lf 114327) (lf 15346759126024) (lf 114327) (lf 114327)) (node (lf 32831035) (lf 8314800089090056) (lf 32831035) (lf 32831035))) (node (node (lf 10280714512909316) (lf 8879675265810448) (lf 8388197859500080) (lf 10280714512909316)) (node (lf 8740172337) (lf 12806265531438) (lf 8740172337) (lf 8740172337)) (node (lf 6381115388755739682) (lf 15346762271764) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 200999) (lf 6696319497816076) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 5637) (lf 197931) (lf 11426239368204) (lf 5637)) (node (lf 7394316839) (lf 7895062595801104) (lf 6909217538604082) (lf 7394316839)) (node (lf 25953923248) (lf 13219120837678) (lf 25953923248) (lf 25953923248)) (node (lf 117411) (lf 15350788818964) (lf 117411) (lf 117411))) (node (node (lf 7047339141565572) (lf 215393) (lf 8601223675566094) (lf 7047339141565572)) (node (lf 14641547789) (lf 7049676660438040) (lf 14641547789) (lf 14641547789)) (node (lf 8247326714725514) (lf 8879680902955066) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 15352405205034) (lf 120427) (lf 120427))) (node (node (lf 6581131785) (lf 16514593382430) (lf 26354944056) (lf 6581131785)) (node (lf 32397157037) (lf 7049677465744414) (lf 32397157037) (lf 32397157037)) (node (lf 28105874065) (lf 30117249096) (lf 28105874065) (lf 28105874065)) (node (lf 29679185) (lf 16247776925758) (lf 29679185) (lf 29679185))) (node (node (lf 78361) (lf 58820192) (lf 7330054006658086) (lf 78361)) (node (lf 16257413657) (lf 25801293864) (lf 16257413657) (lf 16257413657)) (node (lf 111193) (lf 14524541333512) (lf 111193) (lf 111193)) (node (lf 65918651) (lf 11425702497288) (lf 65918651) (lf 65918651)))) (node (node (node (lf 99979) (lf 210231) (lf 12663189958668) (lf 99979)) (node (lf 7663276583) (lf 8881049655355408) (lf 15969252575292) (lf 7663276583)) (node (lf 28642218693) (lf 52465710) (lf 28642218693) (lf 28642218693)) (node (lf 27576869) (lf 58555454) (lf 27576869) (lf 27576869))) (node (node (lf 44899979) (lf 207213) (lf 22860026916) (lf 44899979)) (node (lf 16241464264844) (lf 14039205845016) (lf 16241464264844) (lf 16241464264844)) (node (lf 31863445133) (lf 14593525065786) (lf 31863445133) (lf 31863445133)) (node (lf 121453) (lf 15971284734000) (lf 121453) (lf 121453))) (node (node (lf 23794621065) (lf 16518892019756) (lf 31189946436) (lf 23794621065)) (node (lf 49112723) (lf 27421874206) (lf 49112723) (lf 49112723)) (node (lf 8459670569720008) (lf 8882981853782092) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 32409244369) (lf 16798746208360) (lf 32409244369) (lf 32409244369))) (node (node (lf 14868143220872) (lf 10464719286288) (lf 16377544472614) (lf 14868143220872)) (node (lf 33738815147) (lf 53516328) (lf 33738815147) (lf 33738815147)) (node (lf 56988313) (lf 14521858017292) (lf 56988313) (lf 56988313)) (node (lf 32825953) (lf 8174887233413128) (lf 32825953) (lf 32825953)))) (node (node (node (lf 51712645) (lf 209221) (lf 22854259726) (lf 51712645)) (node (lf 87595) (lf 8455127409114136) (lf 8319480261300286) (lf 87595)) (node (lf 9816541705) (lf 32243769390) (lf 9816541705) (lf 9816541705)) (node (lf 60132005) (lf 29973575716) (lf 60132005) (lf 60132005))) (node (node (lf 38083205) (lf 221561) (lf 31182082086) (lf 38083205)) (node (lf 14910510607) (lf 16513107025944) (lf 14910510607) (lf 14910510607)) (node (lf 32132931215) (lf 26893914176) (lf 32132931215) (lf 32132931215)) (node (lf 32408705709) (lf 16246163167282) (lf 32408705709) (lf 32408705709))) (node (node (lf 47001235) (lf 51213370) (lf 8385310030842916) (lf 47001235)) (node (lf 32795871380) (lf 17338547105822) (lf 32795871380) (lf 32795871380)) (node (lf 6128983214411523140) (lf 15421648453716) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65923827) (lf 6202225919532040) (lf 65923827) (lf 65923827))) (node (node (lf 40446092) (lf 15412515328016) (lf 13079533877290) (lf 40446092)) (node (lf 8740697655) (lf 62971944) (lf 8740697655) (lf 8740697655)) (node (lf 17209720673434) (lf 14527763619852) (lf 17209720673434) (lf 17209720673434)) (node (lf 204045) (lf 16785836374024) (lf 204045) (lf 204045)))) (node (node (node (lf 43851399) (lf 203089) (lf 11701385712654) (lf 43851399)) (node (lf 6588487181) (lf 7259820821862424) (lf 6588487181) (lf 6588487181)) (node (lf 31329723081) (lf 26891292726) (lf 31329723081) (lf 31329723081)) (node (lf 16270021161) (lf 15349988228134) (lf 16270021161) (lf 16270021161))) (node (node (lf 27824824975) (lf 17343518406672) (lf 24742228016) (lf 27824824975)) (node (lf 6588486161) (lf 7470927861274654) (lf 6588486161) (lf 6588486161)) (node (lf 13040393745) (lf 50393152) (lf 13040393745) (lf 13040393745)) (node (lf 32409245391) (lf 16797531170872) (lf 32409245391) (lf 32409245391))) (node (node (lf 109205) (lf 16520106008652) (lf 8175440747327524) (lf 109205)) (node (lf 33201942183) (lf 13218583964712) (lf 33201942183) (lf 33201942183)) (node (lf 6165082517612825622) (lf 33885845616) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64874167) (lf 31174217736) (lf 64874167) (lf 64874167))) (node (node (lf 22051) (lf 19358833680) (lf 12668021796912) (lf 22051)) (node (lf 13219823971486) (lf 7473266202549292) (lf 13219823971486) (lf 13219823971486)) (node (lf 30257295568) (lf 15348371317774) (lf 30257295568) (lf 30257295568)) (node (lf 210207) (lf 22853735436) (lf 210207) (lf 210207))))) (node (node (node (node (lf 9739) (lf 208171) (lf 6696731814679564) (lf 9739)) (node (lf 5299825683971458054) (lf 26881331216) (lf 16242520913976) (lf 5299825683971458054)) (node (lf 50688176) (lf 14182002491438) (lf 50688176) (lf 50688176)) (node (lf 118435) (lf 55396388) (lf 118435) (lf 118435))) (node (node (lf 13764334260868) (lf 197987) (lf 38828052) (lf 13764334260868)) (node (lf 31856089771) (lf 7261195211407384) (lf 31856089771) (lf 31856089771)) (node (lf 14651005453) (lf 8458018190561338) (lf 14651005453) (lf 14651005453)) (node (lf 32298539) (lf 16385210637354) (lf 32298539) (lf 32298539))) (node (node (lf 9573450028423176) (lf 25007256616) (lf 31992110136) (lf 9573450028423176)) (node (lf 32262677164) (lf 7190827272011806) (lf 32262677164) (lf 32262677164)) (node (lf 30253883025) (lf 17344184250440) (lf 30253883025) (lf 30253883025)) (node (lf 15195230801) (lf 15971289976900) (lf 15195230801) (lf 15195230801))) (node (node (lf 9857674860046344) (lf 33874049144) (lf 8174891259944998) (lf 9857674860046344)) (node (lf 25952611993) (lf 14183076237352) (lf 25952611993) (lf 25952611993)) (node (lf 23374361) (lf 15349980363784) (lf 23374361) (lf 23374361)) (node (lf 32827965) (lf 8385306272746504) (lf 32827965) (lf 32827965)))) (node (node (node (lf 3412485) (lf 198973) (lf 14312462645260) (lf 3412485)) (node (lf 14107824679) (lf 8881874289082384) (lf 15970863194172) (lf 14107824679)) (node (lf 8036082504795268) (lf 53516334) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30722629) (lf 61974124) (lf 30722629) (lf 30722629))) (node (node (lf 7118946179815563) (lf 209263) (lf 25544391716) (lf 7118946179815563)) (node (lf 14911036971) (lf 14176644799512) (lf 14911036971) (lf 14911036971)) (node (lf 31863442061) (lf 15418158792762) (lf 31863442061) (lf 31863442061)) (node (lf 15195216429) (lf 16385212210224) (lf 15195216429) (lf 15195216429))) (node (node (lf 12114126772360) (lf 45172268) (lf 31736256616) (lf 12114126772360)) (node (lf 48588437) (lf 27690310686) (lf 48588437) (lf 48588437)) (node (lf 8459670569717904) (lf 33876408396) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 32408720049) (lf 16799283079276) (lf 32408720049) (lf 32408720049))) (node (node (lf 79507) (lf 6766276462525456) (lf 6486041923969066) (lf 79507)) (node (lf 17205419664554) (lf 17344989535272) (lf 17205419664554) (lf 17205419664554)) (node (lf 47643) (lf 15347297047564) (lf 47643) (lf 47643)) (node (lf 31777345) (lf 6697281033626632) (lf 31777345) (lf 31777345)))) (node (node (node (lf 43330181) (lf 216393) (lf 26343933966) (lf 43330181)) (node (lf 5372023466279846922) (lf 20413173784) (lf 8390129521055848) (lf 5372023466279846922)) (node (lf 14112033289) (lf 61486) (lf 14112033289) (lf 14112033289)) (node (lf 29150791) (lf 16246159497252) (lf 29150791) (lf 29150791))) (node (node (lf 27560059533) (lf 211867) (lf 23666909226) (lf 27560059533)) (node (lf 14914706959) (lf 39907352) (lf 14914706959) (lf 14914706959)) (node (lf 8389164252632206) (lf 8880506341988416) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8882986311862476) (lf 28368205880) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 18977855382532) (lf 16518897262656) (lf 6696735035905060) (lf 18977855382532)) (node (lf 8470160935) (lf 45111336) (lf 8470160935) (lf 8470160935)) (node (lf 32940337813) (lf 8882982927523924) (lf 32940337813) (lf 32940337813)) (node (lf 125557) (lf 8383657005292552) (lf 125557) (lf 125557))) (node (node (lf 10069198377858070) (lf 37769232) (lf 16240641865770) (lf 10069198377858070)) (node (lf 8740695583) (lf 14179318127660) (lf 8740695583) (lf 8740695583)) (node (lf 24422989) (lf 16246153205772) (lf 24422989) (lf 24422989)) (node (lf 213265) (lf 8386955540200456) (lf 213265) (lf 213265)))) (node (node (node (lf 6977933276680327) (lf 217429) (lf 8597100506931214) (lf 6977933276680327)) (node (lf 14641550885) (lf 13764315339800) (lf 14641550885) (lf 14641550885)) (node (lf 8177645701663940) (lf 15417621921846) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298765219880) (lf 15352404156454) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 7258857692533894) (lf 26212326424) (lf 27963465776) (lf 7258857692533894)) (node (lf 15179471377) (lf 13215362735134) (lf 15179471377) (lf 15179471377)) (node (lf 10891858449) (lf 8458294947518536) (lf 10891858449) (lf 10891858449)) (node (lf 16524813913294) (lf 29981968444) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 14430743) (lf 16520366055502) (lf 14315683870756) (lf 14430743)) (node (lf 8668024526163094) (lf 47737896) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126681) (lf 15343269451784) (lf 126681) (lf 126681)) (node (lf 31780457) (lf 5851894024521736) (lf 31780457) (lf 31780457))) (node (node (lf 87715) (lf 8878988071037968) (lf 14317294483504) (lf 87715)) (node (lf 98881) (lf 28499290156) (lf 98881) (lf 98881)) (node (lf 30257295568) (lf 15349981936654) (lf 30257295568) (lf 30257295568)) (node (lf 198949) (lf 26343409676) (lf 198949) (lf 198949))))) (node (node (node (node (lf 83589) (lf 207153) (lf 8385581687526412) (lf 83589)) (node (lf 30917873314) (lf 14038132103184) (lf 8319479455993912) (lf 30917873314)) (node (lf 104131) (lf 17343110479918) (lf 104131) (lf 104131)) (node (lf 124611) (lf 58545194) (lf 124611) (lf 124611))) (node (node (lf 11279883) (lf 201065) (lf 6204151675507732) (lf 11279883)) (node (lf 23801973389) (lf 25809682456) (lf 23801973389) (lf 23801973389)) (node (lf 5984585725245949964) (lf 8458293068470330) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248651) (lf 14524551819312) (lf 62248651) (lf 62248651))) (node (node (lf 9575653213215752) (lf 28505319464) (lf 54566972) (lf 9575653213215752)) (node (lf 16518490708112) (lf 25811255326) (lf 16518490708112) (lf 16518490708112)) (node (lf 28105347729) (lf 8458432923343948) (lf 28105347729) (lf 28105347729)) (node (lf 15195218481) (lf 16797534316612) (lf 15195218481) (lf 15195218481))) (node (node (lf 9857679021582344) (lf 66160252) (lf 12666679619622) (lf 9857679021582344)) (node (lf 8471737907) (lf 26875039784) (lf 8471737907) (lf 8471737907)) (node (lf 31765065) (lf 16246152157192) (lf 31765065) (lf 31765065)) (node (lf 34022746348) (lf 11700580406280) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 9705989) (lf 208189) (lf 16786373244940) (lf 9705989)) (node (lf 14105727525) (lf 32250060816) (lf 16248963387452) (lf 14105727525)) (node (lf 54366919) (lf 17344989535278) (lf 54366919) (lf 54366919)) (node (lf 64344805) (lf 15346766466084) (lf 64344805) (lf 64344805))) (node (node (lf 9434636550935556) (lf 202101) (lf 22860551206) (lf 9434636550935556)) (node (lf 8468585999) (lf 8458838260885528) (lf 8468585999) (lf 8468585999)) (node (lf 16245364197516) (lf 8882979437862970) (lf 16245364197516) (lf 16245364197516)) (node (lf 6561189211801688108) (lf 15349186064434) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 14317311563912) (lf 33865660462) (lf 32811051116) (lf 14317311563912)) (node (lf 64317077) (lf 28495620126) (lf 64317077) (lf 64317077)) (node (lf 109267) (lf 8459670142369870) (lf 109267) (lf 109267)) (node (lf 16593399697584) (lf 5990982246471688) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 41760395) (lf 8877338803584016) (lf 7330466860392490) (lf 41760395)) (node (lf 8740173357) (lf 17345794844712) (lf 8740173357) (lf 8740173357)) (node (lf 128735) (lf 14524542382092) (lf 128735) (lf 128735)) (node (lf 203659) (lf 8316174478635016) (lf 203659) (lf 203659)))) (node (node (node (lf 3936775) (lf 215373) (lf 31981100046) (lf 3936775)) (node (lf 12804953031818) (lf 14039194292248) (lf 12804953031818) (lf 12804953031818)) (node (lf 5912387943877872648) (lf 12806281786422) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61198023) (lf 14523475451942) (lf 61198023) (lf 61198023))) (node (node (lf 7189451020506244) (lf 13770105589776) (lf 25545964586) (lf 7189451020506244)) (node (lf 6589012497) (lf 14039999598622) (lf 6589012497) (lf 6589012497)) (node (lf 10892384841) (lf 27699223616) (lf 10892384841) (lf 10892384841)) (node (lf 8882779749193900) (lf 15352408875064) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 76435) (lf 51216448) (lf 8385584908751908) (lf 76435)) (node (lf 25684176535) (lf 27669322792) (lf 25684176535) (lf 25684176535)) (node (lf 16796599297172) (lf 33878505556) (lf 16796599297172) (lf 16796599297172)) (node (lf 13097123365570644) (lf 22852686856) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 25677344399) (lf 8456088408053776) (lf 7331428933073962) (lf 25677344399)) (node (lf 8471207455) (lf 25009615916) (lf 8471207455) (lf 8471207455)) (node (lf 49759) (lf 16797519636492) (lf 49759) (lf 49759)) (node (lf 205077) (lf 8389841758244872) (lf 205077) (lf 205077)))) (node (node (node (lf 9804456457) (lf 217431) (lf 13488094214158) (lf 9804456457)) (node (lf 8200149541) (lf 39869464) (lf 8200149541) (lf 8200149541)) (node (lf 8177645701663880) (lf 17341768331318) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32407670473) (lf 16385209588774) (lf 32407670473) (lf 32407670473))) (node (node (lf 14177456166022) (lf 14594741413912) (lf 32795322416) (lf 14177456166022)) (node (lf 15183667729) (lf 17338547067934) (lf 15183667729) (lf 15183667729)) (node (lf 15192072777) (lf 7895482428857416) (lf 15192072777) (lf 15192072777)) (node (lf 123505) (lf 31197024316) (lf 123505) (lf 123505))) (node (node (lf 40185479) (lf 16521179750484) (lf 16789594470436) (lf 40185479)) (node (lf 8739122729) (lf 15418152481832) (lf 8739122729) (lf 8739122729)) (node (lf 108183) (lf 58527752) (lf 108183) (lf 108183)) (node (lf 31773241) (lf 11288263542792) (lf 31773241) (lf 31773241))) (node (node (lf 10280714513697314) (lf 7261194137665552) (lf 16791205083184) (lf 10280714513697314)) (node (lf 8740696625) (lf 32257400876) (lf 8740696625) (lf 8740696625)) (node (lf 54887) (lf 16246153730062) (lf 54887) (lf 54887)) (node (lf 207141) (lf 6203738284902412) (lf 207141) (lf 207141))))) (node (node (node (node (lf 83591) (lf 202035) (lf 6908250365648908) (lf 83591)) (node (lf 6587436581) (lf 8458424870280208) (lf 16243326221372) (lf 6587436581)) (node (lf 11427678725) (lf 15420031537198) (lf 11427678725) (lf 11427678725)) (node (lf 117349) (lf 55406648) (lf 117349) (lf 117349))) (node (node (lf 40704651) (lf 199021) (lf 8315626333429780) (lf 40704651)) (node (lf 12117892221068) (lf 13764327936024) (lf 12117892221068) (lf 12117892221068)) (node (lf 28105348805) (lf 8458430507424826) (lf 28105348805) (lf 28105348805)) (node (lf 62772907) (lf 15349990849584) (lf 62772907) (lf 62772907))) (node (node (lf 28089589389) (lf 51179560) (lf 64022588) (lf 28089589389)) (node (lf 10774259677545490) (lf 26885001246) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32405562057) (lf 8459669873934412) (lf 32405562057) (lf 32405562057)) (node (lf 29663793) (lf 16385220598864) (lf 29663793) (lf 29663793))) (node (node (lf 12664958429320) (lf 7188076613873680) (lf 13491315439654) (lf 12664958429320)) (node (lf 8471209515) (lf 15420568410152) (lf 8471209515) (lf 8471209515)) (node (lf 56994505) (lf 16797518587912) (lf 56994505) (lf 56994505)) (node (lf 66447596) (lf 8315212405953544) (lf 66447596) (lf 66447596)))) (node (node (node (lf 18106885) (lf 200005) (lf 8601223407130636) (lf 18106885)) (node (lf 7663276553) (lf 10878088920088) (lf 16799258171452) (lf 7663276553)) (node (lf 54365831) (lf 16522768597038) (lf 54365831) (lf 54365831)) (node (lf 62245573) (lf 15348108648484) (lf 62245573) (lf 62245573))) (node (node (lf 38083211) (lf 211321) (lf 43546662) (lf 38083211)) (node (lf 6319525391) (lf 8459662894612504) (lf 6319525391) (lf 6319525391)) (node (lf 6020121941324106766) (lf 33871689786) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34019333805) (lf 15350796683314) (lf 34019333805) (lf 34019333805))) (node (node (lf 13383187) (lf 15419383005238) (lf 11429460593700) (lf 13383187)) (node (lf 64309909) (lf 30106239006) (lf 64309909) (lf 64309909)) (node (lf 109141) (lf 17344989556814) (lf 109141) (lf 109141)) (node (lf 16593130201264) (lf 8172413332232200) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 40708749) (lf 13763241594896) (lf 12667216490538) (lf 40708749)) (node (lf 11126791401141292) (lf 17347405463592) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 108187) (lf 14525347691532) (lf 108187) (lf 108187)) (node (lf 222127) (lf 14311925774344) (lf 222127) (lf 222127)))) (node (node (node (lf 39654023) (lf 213327) (lf 8314800894396430) (lf 39654023)) (node (lf 16105366963338) (lf 20432572440) (lf 16105366963338) (lf 16105366963338)) (node (lf 31325523593) (lf 13218598649910) (lf 31325523593) (lf 31325523593)) (node (lf 60657319) (lf 14524549197862) (lf 60657319) (lf 60657319))) (node (node (lf 10615529999) (lf 19358828048) (lf 31720003626) (lf 10615529999)) (node (lf 8737021457) (lf 21237878814) (lf 8737021457) (lf 8737021457)) (node (lf 13040393801) (lf 30115151936) (lf 13040393801) (lf 13040393801)) (node (lf 12885191691914286) (lf 16247775352888) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 55915157) (lf 26894725192) (lf 8174890991509540) (lf 55915157)) (node (lf 25683650215) (lf 31480872) (lf 25683650215) (lf 25683650215)) (node (lf 45639) (lf 58781792) (lf 45639) (lf 45639)) (node (lf 66448085) (lf 35682312) (lf 66448085) (lf 66448085))) (node (node (lf 15281266961550) (lf 13213483686928) (lf 8600952555753514) (lf 15281266961550)) (node (lf 25954184863) (lf 26888671276) (lf 25954184863) (lf 25954184863)) (node (lf 114383) (lf 15346760698894) (lf 114383) (lf 114383)) (node (lf 214297) (lf 5991532539160588) (lf 214297) (lf 214297)))) (node (node (node (lf 27015844487) (lf 217435) (lf 16374323247118) (lf 27015844487)) (node (lf 14645748269) (lf 7190139271932952) (lf 14645748269) (lf 14645748269)) (node (lf 54368971) (lf 7190831030108218) (lf 54368971) (lf 54368971)) (node (lf 16524007557320) (lf 15349183967274) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 10876100109) (lf 17343520503832) (lf 31185227826) (lf 10876100109)) (node (lf 5480322201191733264) (lf 12528182651934) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 6056784125626454032) (lf 8458844703336520) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 15195757105) (lf 32002333756) (lf 15195757105) (lf 15195757105))) (node (node (lf 41758343) (lf 30107562080) (lf 8389845516341284) (lf 41758343)) (node (lf 16255315497) (lf 48788520) (lf 16255315497) (lf 16255315497)) (node (lf 126663) (lf 15347295998984) (lf 126663) (lf 126663)) (node (lf 66451187) (lf 8385168833792008) (lf 66451187) (lf 66451187))) (node (node (lf 45435525) (lf 25807585296) (lf 8319478382252080) (lf 45435525)) (node (lf 17070649) (lf 13218583964718) (lf 17070649) (lf 17070649)) (node (lf 118501) (lf 15347299144724) (lf 118501) (lf 118501)) (node (lf 202023) (lf 8174063136557068) (lf 202023) (lf 202023)))))) (node (node (node (node (node (lf 9733) (lf 199979) (lf 6204150601765900) (lf 9733)) (node (lf 5298136284355380230) (lf 8458012553416720) (lf 8175854943239218) (lf 5298136284355380230)) (node (lf 25953923248) (lf 14181197181998) (lf 25953923248) (lf 25953923248)) (node (lf 120551) (lf 15352399437844) (lf 120551) (lf 120551))) (node (node (lf 13763258682500) (lf 217441) (lf 22318959636) (lf 13763258682500)) (node (lf 14645746189) (lf 12802255254552) (lf 14645746189) (lf 14645746189)) (node (lf 105037) (lf 25818595386) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 15972893773866) (lf 29153899) (lf 29153899))) (node (node (lf 10876099081) (lf 16518888349726) (lf 27965562936) (lf 10876099081)) (node (lf 32392960657) (lf 7894102402167838) (lf 32392960657) (lf 32392960657)) (node (lf 30253883081) (lf 16519549476936) (lf 30253883081) (lf 30253883081)) (node (lf 29679153) (lf 16385215880254) (lf 29679153) (lf 29679153))) (node (node (lf 3361483273) (lf 32263434352) (lf 8315216432485414) (lf 3361483273)) (node (lf 16255308313) (lf 17343110479912) (lf 16255308313) (lf 16255308313)) (node (lf 25473621) (lf 15349175054344) (lf 25473621) (lf 25473621)) (node (lf 17351060346042) (lf 6696456399899656) (lf 17351060346042) (lf 17351060346042)))) (node (node (node (lf 99987) (lf 213303) (lf 8316175015505932) (lf 99987)) (node (lf 6587436553) (lf 28491950096) (lf 16244131530812) (lf 6587436553)) (node (lf 28641168005) (lf 14183613110318) (lf 28641168005) (lf 28641168005)) (node (lf 30726757) (lf 58564688) (lf 30726757) (lf 30726757))) (node (node (lf 53288587) (lf 209261) (lf 23665336356) (lf 53288587)) (node (lf 6589011495) (lf 8880500973279256) (lf 6589011495) (lf 6589011495)) (node (lf 31864494789) (lf 8881055292500026) (lf 31864494789) (lf 31864494789)) (node (lf 16805844525) (lf 15972895346736) (lf 16805844525) (lf 16805844525))) (node (node (lf 28089588361) (lf 23128240172) (lf 31726819396) (lf 28089588361)) (node (lf 63796915) (lf 8458426749328414) (lf 63796915) (lf 63796915)) (node (lf 7895689420968080) (lf 32265789516) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 32409244337) (lf 16798749354088) (lf 32409244337) (lf 32409244337))) (node (node (lf 79387) (lf 8876926486720528) (lf 16789862905894) (lf 79387)) (node (lf 25145726619) (lf 14596199980072) (lf 25145726619) (lf 25145726619)) (node (lf 15422343712920) (lf 15346491738124) (lf 15422343712920) (lf 15422343712920)) (node (lf 32825921) (lf 8315624722817032) (lf 32825921) (lf 32825921)))) (node (node (node (lf 39131781) (lf 211273) (lf 23659569166) (lf 39131781)) (node (lf 7931189803) (lf 10878109891608) (lf 8319482677219408) (lf 7931189803)) (node (lf 14112034313) (lf 17349552955438) (lf 14112034313) (lf 14112034313)) (node (lf 118375) (lf 15349987703844) (lf 118375) (lf 118375))) (node (node (lf 23257750149) (lf 199555) (lf 31718955046) (lf 23257750149)) (node (lf 8468057615) (lf 8882974874460184) (lf 8468057615) (lf 8468057615)) (node (lf 32132404879) (lf 7262025213843520) (lf 32132404879) (lf 32132404879)) (node (lf 34019330765) (lf 16383602121778) (lf 34019330765) (lf 34019330765))) (node (node (lf 7400970914441363) (lf 13770118172736) (lf 6204153822991396) (lf 7400970914441363)) (node (lf 32797444244) (lf 41480222) (lf 32797444244) (lf 32797444244)) (node (lf 6128138514200037396) (lf 8881883415887956) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64349875) (lf 9776435043336) (lf 64349875) (lf 64349875))) (node (node (lf 75916) (lf 16512031150096) (lf 13491852310570) (lf 75916)) (node (lf 8740697647) (lf 33855434792) (lf 8740697647) (lf 8740697647)) (node (lf 25475669) (lf 15352397340684) (lf 25475669) (lf 25475669)) (node (lf 206093) (lf 6909211901459464) (lf 206093) (lf 206093)))) (node (node (node (lf 52240007) (lf 211285) (lf 6696732083115022) (lf 52240007)) (node (lf 14642600491) (lf 7470927055968280) (lf 14642600491) (lf 14642600491)) (node (lf 29180138121) (lf 8880504999811126) (lf 29180138121) (lf 29180138121)) (node (lf 15194165801) (lf 14526159816742) (lf 15194165801) (lf 15194165801))) (node (node (lf 27824823947) (lf 42803216) (lf 46168112) (lf 27824823947)) (node (lf 15179471401) (lf 11840987879454) (lf 15179471401) (lf 15179471401)) (node (lf 15187877393) (lf 33873262656) (lf 15187877393) (lf 15187877393)) (node (lf 32409243343) (lf 28369779772) (lf 32409243343) (lf 32409243343))) (node (node (lf 55913093) (lf 27431596108) (lf 8316178236731428) (lf 55913093)) (node (lf 6697699689188502) (lf 14043220831272) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111315) (lf 66123896) (lf 111315) (lf 111315)) (node (lf 64868023) (lf 31711090696) (lf 64868023) (lf 64868023))) (node (node (lf 26147) (lf 17336668019728) (lf 8316179847344176) (lf 26147)) (node (lf 25819968670) (lf 14179329154092) (lf 25819968670) (lf 25819968670)) (node (lf 30257295568) (lf 15349176627214) (lf 30257295568) (lf 30257295568)) (node (lf 213279) (lf 23659044876) (lf 213279) (lf 213279))))) (node (node (node (node (lf 69253) (lf 198961) (lf 6907838048785420) (lf 69253)) (node (lf 5299825684776764422) (lf 7262018771392528) (lf 16379960391736) (lf 5299825684776764422)) (node (lf 35395) (lf 14594320924718) (lf 35395) (lf 35395)) (node (lf 124651) (lf 58542116) (lf 124651) (lf 124651))) (node (node (lf 71179) (lf 202083) (lf 31177363476) (lf 71179)) (node (lf 23264578189) (lf 7472301445513240) (lf 23264578189) (lf 23264578189)) (node (lf 14649952781) (lf 13768891338810) (lf 14649952781) (lf 14649952781)) (node (lf 28087851) (lf 16797527500842) (lf 28087851) (lf 28087851))) (node (node (lf 9575649051678728) (lf 26221245480) (lf 32797419576) (lf 9575649051678728)) (node (lf 32258742416) (lf 7261196016713758) (lf 32258742416) (lf 32258742416)) (node (lf 32401366673) (lf 52490312) (lf 32401366673) (lf 32401366673)) (node (lf 15195230769) (lf 16246167885892) (lf 15195230769) (lf 15195230769))) (node (node (lf 9857679021583380) (lf 83576) (lf 8597103728156710) (lf 9857679021583380)) (node (lf 50688665) (lf 14595394670632) (lf 50688665) (lf 50688665)) (node (lf 25473609) (lf 14526151952392) (lf 25473609) (lf 25473609)) (node (lf 32823869) (lf 8596412506852360) (lf 32823869) (lf 32823869)))) (node (node (node (lf 9703941) (lf 203069) (lf 15961736378380) (lf 9703941)) (node (lf 14103629321) (lf 30102568976) (lf 16245742149692) (lf 14103629321)) (node (lf 8036632260609156) (lf 14596199980078) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30722597) (lf 61980268) (lf 30722597) (lf 30722597))) (node (node (lf 72205) (lf 218023) (lf 27960320036) (lf 72205)) (node (lf 8468586023) (lf 8880638412233752) (lf 8468586023) (lf 8468586023)) (node (lf 16245767640260) (lf 8881879926227002) (lf 16245767640260) (lf 16245767640260)) (node (lf 16805829165) (lf 16795918460976) (lf 16805829165) (lf 16805829165))) (node (node (lf 7330463521249416) (lf 51206188) (lf 32004693096) (lf 7330463521249416)) (node (lf 64320179) (lf 8458839066191902) (lf 64320179) (lf 64320179)) (node (lf 8459670569193616) (lf 8458845508642894) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 32408707761) (lf 16799286225004) (lf 32408707761) (lf 32408707761))) (node (node (lf 79499) (lf 7047751441333264) (lf 12117460672554) (lf 79499)) (node (lf 17205419664538) (lf 54041640) (lf 17205419664538) (lf 17205419664538)) (node (lf 38427) (lf 14523468636172) (lf 38427) (lf 38427)) (node (lf 31769153) (lf 12662653087752) (lf 31769153) (lf 31769153)))) (node (node (node (lf 51718789) (lf 221513) (lf 27954552846) (lf 51718789)) (node (lf 5372024290913567754) (lf 12527360036888) (lf 8601235755161704) (lf 5372024290913567754)) (node (lf 14114132489) (lf 66123822) (lf 14114132489) (lf 14114132489)) (node (lf 29150759) (lf 16247770109988) (lf 29150759) (lf 29150759))) (node (node (lf 45423237) (lf 26210226192) (lf 23935345706) (lf 45423237)) (node (lf 90673) (lf 33862776856) (lf 90673) (lf 90673)) (node (lf 8389164252630158) (lf 27430787136) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882986311862444) (lf 29978818616) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 18977856170500) (lf 26222850112) (lf 7330053738222628) (lf 18977856170500)) (node (lf 5588619561984085014) (lf 25786604584) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32939281045) (lf 32267886676) (lf 32939281045) (lf 32939281045)) (node (lf 16808995413) (lf 10188751906824) (lf 16808995413) (lf 16808995413))) (node (node (lf 10069198377858062) (lf 11839089432592) (lf 16378081343530) (lf 10069198377858062)) (node (lf 8740691487) (lf 45112364) (lf 8740691487) (lf 8740691487)) (node (lf 32815701) (lf 16247763818508) (lf 32815701) (lf 32815701)) (node (lf 215313) (lf 8176261622958088) (lf 215313) (lf 215313)))) (node (node (node (lf 70153) (lf 221525) (lf 12251141530638) (lf 70153)) (node (lf 8199099917) (lf 14039194295320) (lf 8199099917) (lf 8199099917)) (node (lf 7614145052117128) (lf 8881879389356086) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6489131342348980264) (lf 15972892725286) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 14175577117830) (lf 13426107645976) (lf 31184703536) (lf 14175577117830)) (node (lf 8737018385) (lf 15414394379294) (lf 8737018385) (lf 8737018385)) (node (lf 15192072781) (lf 14045648296008) (lf 15192072781) (lf 15192072781)) (node (lf 32275027150) (lf 28374507580) (lf 32275027150) (lf 32275027150))) (node (node (lf 14433815) (lf 16520374444110) (lf 15964957603876) (lf 14433815)) (node (lf 8668436978551958) (lf 13219120837672) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111255) (lf 15343537888264) (lf 111255) (lf 111255)) (node (lf 31779433) (lf 5992631513925640) (lf 31779433) (lf 31779433))) (node (node (lf 91811) (lf 24465402896) (lf 15966568216624) (lf 91811)) (node (lf 8740698681) (lf 8459665578967084) (lf 8740698681) (lf 8740698681)) (node (lf 52837) (lf 15350787246094) (lf 52837) (lf 52837)) (node (lf 199973) (lf 31175266316) (lf 199973) (lf 199973))))) (node (node (node (node (lf 99973) (lf 208177) (lf 6486037897437196) (lf 99973)) (node (lf 30913938566) (lf 8880499899537424) (lf 13494536666172) (lf 30913938566)) (node (lf 100933) (lf 50364462) (lf 100933) (lf 100933)) (node (lf 124579) (lf 55402544) (lf 124579) (lf 124579))) (node (node (lf 11286027) (lf 204137) (lf 11702191019028) (lf 11286027)) (node (lf 31856089765) (lf 7472851201331224) (lf 31856089765) (lf 31856089765)) (node (lf 5984586550283113484) (lf 14043769247802) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248619) (lf 15349185540144) (lf 62248619) (lf 62248619))) (node (node (lf 9575653213214728) (lf 30115938344) (lf 60870716) (lf 9575653213214728)) (node (lf 10770410849977362) (lf 8458014432464926) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32405562061) (lf 8880645391555660) (lf 32405562061) (lf 32405562061)) (node (lf 29676113) (lf 15972903735376) (lf 29676113) (lf 29676113))) (node (node (lf 24870465161) (lf 10464698314768) (lf 8175441015762982) (lf 24870465161)) (node (lf 8471737899) (lf 17344184225832) (lf 8471737899) (lf 8471737899)) (node (lf 23368217) (lf 16247762769928) (lf 23368217) (lf 23368217)) (node (lf 66450676) (lf 6696731277808648) (lf 66450676) (lf 66450676)))) (node (node (node (lf 18094597) (lf 209815) (lf 8316587332369420) (lf 18094597)) (node (lf 7661177353) (lf 17336668057616) (lf 16386402865212) (lf 7661177353)) (node (lf 60658375) (lf 54041646) (lf 60658375) (lf 60658375)) (node (lf 61196997) (lf 14522669618212) (lf 61196997) (lf 61196997))) (node (node (lf 9434640309819914) (lf 205173) (lf 23665860646) (lf 9434640309819914)) (node (lf 14914708015) (lf 14588961663000) (lf 14914708015) (lf 14914708015)) (node (lf 106063) (lf 32261070906) (lf 106063) (lf 106063)) (node (lf 6561611424266754092) (lf 28366633010) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 75283) (lf 33874049070) (lf 5992772710976548) (lf 75283)) (node (lf 48581269) (lf 8459663699918878) (lf 48581269) (lf 48581269)) (node (lf 108227) (lf 30118821966) (lf 108227) (lf 108227)) (node (lf 8495820645179568) (lf 6202088480577544) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 49102491) (lf 21244165136) (lf 8174891796815914) (lf 49102491)) (node (lf 16794286651) (lf 55617576) (lf 16794286651) (lf 16794286651)) (node (lf 114331) (lf 15349176102924) (lf 114331) (lf 114331)) (node (lf 205711) (lf 8597649457442824) (lf 205711) (lf 205711)))) (node (node (node (lf 10228231) (lf 216397) (lf 32786409486) (lf 10228231)) (node (lf 16105367230114) (lf 14176633770008) (lf 16105367230114) (lf 16105367230114)) (node (lf 5912387943877871624) (lf 8879268049220662) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61197991) (lf 15348109172774) (lf 61197991) (lf 61197991))) (node (node (lf 73231) (lf 14044983498768) (lf 26351274026) (lf 73231)) (node (lf 8737021481) (lf 14177439076382) (lf 8737021481) (lf 8737021481)) (node (lf 13040393805) (lf 14594330372160) (lf 13040393805) (lf 13040393805)) (node (lf 8882986310277292) (lf 15971286831160) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 55913107) (lf 14045667956808) (lf 12116655366180) (lf 55913107)) (node (lf 33201943223) (lf 28476202024) (lf 33201943223) (lf 33201943223)) (node (lf 16796195850388) (lf 8882984538136672) (lf 16796195850388) (lf 16796195850388)) (node (lf 13097123769010260) (lf 23657996296) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 15277104901262) (lf 11839108831248) (lf 8175853869497386) (lf 15277104901262)) (node (lf 8470158879) (lf 25814925356) (lf 8470158879) (lf 8470158879)) (node (lf 48719) (lf 58530830) (lf 48719) (lf 48719)) (node (lf 206101) (lf 8600947992350728) (lf 206101) (lf 206101)))) (node (node (node (lf 9808650761) (lf 210267) (lf 14312731080718) (lf 9808650761)) (node (lf 6588484109) (lf 6556820569615384) (lf 6588484109) (lf 6588484109)) (node (lf 8177645701662856) (lf 47771702) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407669449) (lf 16795915839526) (lf 32407669449) (lf 32407669449))) (node (node (lf 74257) (lf 15419375140888) (lf 24742752306) (lf 74257)) (node (lf 5478632320136138768) (lf 41442334) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 13040390673) (lf 8458432386473032) (lf 13040390673) (lf 13040390673)) (node (lf 15195757161) (lf 31730751548) (lf 15195757161) (lf 15195757161))) (node (node (lf 48050839) (lf 28505337940) (lf 8175853064191012) (lf 48050839)) (node (lf 8739122713) (lf 16517668303912) (lf 8739122713) (lf 8739122713)) (node (lf 114375) (lf 15346490689544) (lf 114375) (lf 114375)) (node (lf 6777679273082794040) (lf 6696318960945160) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 5263725831013024772) (lf 8457462797598736) (lf 8177091625394224) (lf 5263725831013024772)) (node (lf 17071673) (lf 45150252) (lf 17071673) (lf 17071673)) (node (lf 58983) (lf 16247764342798) (lf 58983) (lf 58983)) (node (lf 208165) (lf 6485213263710220) (lf 208165) (lf 208165))))) (node (node (node (node (lf 99975) (lf 205107) (lf 8174887770284044) (lf 99975)) (node (lf 7661178405) (lf 14175571057680) (lf 16380765699132) (lf 7661178405)) (node (lf 5840188786643076100) (lf 16519547359278) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28627557) (lf 58552376) (lf 28627557) (lf 28627557))) (node (node (lf 44898955) (lf 200045) (lf 13076581087252) (lf 44898955)) (node (lf 16241464267940) (lf 8880226095370264) (lf 16241464267940) (lf 16241464267940)) (node (lf 31864494795) (lf 8880642975636538) (lf 31864494795) (lf 31864494795)) (node (lf 65918635) (lf 14526162438192) (lf 65918635) (lf 65918635))) (node (node (lf 23794622089) (lf 33865660456) (lf 31188373566) (lf 23794622089)) (node (lf 49114803) (lf 8458289310373918) (lf 49114803) (lf 49114803)) (node (lf 30253879953) (lf 8881882342146124) (lf 30253879953) (lf 30253879953)) (node (lf 32409246441) (lf 16248990390376) (lf 32409246441) (lf 32409246441))) (node (node (lf 14863981684872) (lf 7258445358575632) (lf 14315952306214) (lf 14863981684872)) (node (lf 25684698795) (lf 16520084232232) (lf 25684698795) (lf 25684698795)) (node (lf 56994457) (lf 15343538936844) (lf 56994457) (lf 56994457)) (node (lf 32830065) (lf 8385581150655496) (lf 32830065) (lf 32830065)))) (node (node (node (lf 37032581) (lf 202053) (lf 10189557213198) (lf 37032581)) (node (lf 14107828777) (lf 6062590089247768) (lf 7331843934292030) (lf 14107828777)) (node (lf 102985) (lf 30096277550) (lf 102985) (lf 102985)) (node (lf 62245541) (lf 15348377084964) (lf 62245541) (lf 62245541))) (node (node (lf 23257750155) (lf 213369) (lf 25544916006) (lf 23257750155)) (node (lf 14910510631) (lf 15413595389976) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853485732878) (lf 7191381591232576) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34020383461) (lf 14527773581362) (lf 34020383461) (lf 34020383461))) (node (node (lf 39660179) (lf 51211318) (lf 6696460157996068) (lf 39660179)) (node (lf 24742807700) (lf 16513912332318) (lf 24742807700) (lf 24742807700)) (node (lf 15727897157) (lf 54063182) (lf 15727897157) (lf 15727897157)) (node (lf 124531) (lf 19094576136) (lf 124531) (lf 124531))) (node (node (lf 40446092) (lf 14038120550416) (lf 8175441552633898) (lf 40446092)) (node (lf 21732013667372) (lf 58769448) (lf 21732013667372) (lf 21732013667372)) (node (lf 128715) (lf 15349981412364) (lf 128715) (lf 128715)) (node (lf 206089) (lf 15961199507464) (lf 206089) (lf 206089)))) (node (node (node (lf 43848327) (lf 215375) (lf 11426507803662) (lf 43848327)) (node (lf 88621) (lf 17337741758488) (lf 88621) (lf 88621)) (node (lf 31327621829) (lf 7191380249055286) (lf 31327621829) (lf 31327621829)) (node (lf 8671741968485542) (lf 15349182918694) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10615537167) (lf 19358844432) (lf 31988440106) (lf 10615537167)) (node (lf 15183667759) (lf 17338547064862) (lf 15183667759) (lf 15183667759)) (node (lf 15187877449) (lf 16518475735104) (lf 15187877449) (lf 15187877449)) (node (lf 6597218146260130862) (lf 16383603694648) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 55915157) (lf 17344202864712) (lf 8315628480913444) (lf 55915157)) (node (lf 25683650199) (lf 33855396904) (lf 25683650199) (lf 25683650199)) (node (lf 61017) (lf 33881651296) (lf 61017) (lf 61017)) (node (lf 64342741) (lf 25537051656) (lf 64342741) (lf 64342741))) (node (node (lf 7824008685366414) (lf 13763241597968) (lf 8601227433662506) (lf 7824008685366414)) (node (lf 25684700831) (lf 7262022529488940) (lf 25684700831) (lf 25684700831)) (node (lf 114335) (lf 15347297571854) (lf 114335) (lf 114335)) (node (lf 217369) (lf 6202638773266444) (lf 217369) (lf 217369)))) (node (node (node (lf 27015844485) (lf 207763) (lf 16786641680398) (lf 27015844485)) (node (lf 14642600461) (lf 12527377345560) (lf 14642600461) (lf 14642600461)) (node (lf 61709003) (lf 7261199774810170) (lf 61709003) (lf 61709003)) (node (lf 31333140680) (lf 29975148586) (lf 31333140680) (lf 31333140680))) (node (node (lf 6581132809) (lf 51195928) (lf 31722100786) (lf 6581132809)) (node (lf 5480322201191731216) (lf 8878989950086174) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 28105874121) (lf 14595404113992) (lf 28105874121) (lf 28105874121)) (node (lf 29679209) (lf 32804497468) (lf 29679209) (lf 29679209))) (node (node (lf 48053911) (lf 30115950688) (lf 8601226628356132) (lf 48053911)) (node (lf 16255315481) (lf 14044563013672) (lf 16255315481) (lf 16255315481)) (node (lf 102039) (lf 15348101308424) (lf 102039) (lf 102039)) (node (lf 66451179) (lf 5992768952880136) (lf 66451179) (lf 66451179))) (node (node (lf 60119717) (lf 7191375148781584) (lf 8389847126954032) (lf 60119717)) (node (lf 17070641) (lf 14592978742318) (lf 17070641) (lf 17070641)) (node (lf 120549) (lf 15348104454164) (lf 120549) (lf 120549)) (node (lf 204071) (lf 8314800625960972) (lf 204071) (lf 204071)))))) (node (node (node (node (node (lf 5639) (lf 203051) (lf 6485625580573708) (lf 5639)) (node (lf 5299825684777029154) (lf 13763254194192) (lf 13493731358776) (lf 5299825684777029154)) (node (lf 50691256) (lf 17342305170478) (lf 50691256) (lf 50691256)) (node (lf 124647) (lf 15972888006676) (lf 124647) (lf 124647))) (node (node (lf 13764332424324) (lf 220075) (lf 22855832596) (lf 13764332424324)) (node (lf 23801976485) (lf 25004373016) (lf 23801976485) (lf 23801976485)) (node (lf 14651005509) (lf 7191380785926202) (lf 14651005509) (lf 14651005509)) (node (lf 28628523) (lf 16246161070122) (lf 28628523) (lf 28628523))) (node (node (lf 10884489741) (lf 26213937182) (lf 31186800696) (lf 10884489741)) (node (lf 32397157009) (lf 8879264827995166) (lf 32397157009) (lf 32397157009)) (node (lf 32401366729) (lf 8882981316911176) (lf 32401366729) (lf 32401366729)) (node (lf 15195742769) (lf 16797532743742) (lf 15195742769) (lf 15195742769))) (node (node (lf 7656974857) (lf 17349571573872) (lf 6274935152992294) (lf 7656974857)) (node (lf 50688695) (lf 50364456) (lf 50688695) (lf 50688695)) (node (lf 23374409) (lf 28355622920) (lf 23374409) (lf 23374409)) (node (lf 129661) (lf 8174200038640648) (lf 129661) (lf 129661)))) (node (node (node (lf 6836920372497540) (lf 214327) (lf 13075507345420) (lf 6836920372497540)) (node (lf 14105727527) (lf 8459661820870672) (lf 16381571008572) (lf 14105727527)) (node (lf 8036632798268098) (lf 15420568410158) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28625477) (lf 60925544) (lf 28625477) (lf 28625477))) (node (node (lf 44906123) (lf 197999) (lf 24739082276) (lf 44906123)) (node (lf 8468586027) (lf 27420301336) (lf 8468586027) (lf 8468586027)) (node (lf 28105345677) (lf 28502960186) (lf 28105345677) (lf 28105345677)) (node (lf 16806894157) (lf 16246162642992) (lf 16806894157) (lf 16806894157))) (node (node (lf 28097979021) (lf 26217607212) (lf 31729965136) (lf 28097979021)) (node (lf 8527424342803602) (lf 14177450105886) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8458639374389392) (lf 17344721121356) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 32409232049) (lf 16386966215788) (lf 32409232049) (lf 32409232049))) (node (node (lf 15482395) (lf 20438855696) (lf 8175853332626470) (lf 15482395)) (node (lf 33737762475) (lf 15420836846632) (lf 33737762475) (lf 33737762475)) (node (lf 48733) (lf 14522126453772) (lf 48733) (lf 48733)) (node (lf 32817729) (lf 8597099701624840) (lf 32817729) (lf 32817729)))) (node (node (node (lf 43326085) (lf 213321) (lf 23928005646) (lf 43326085)) (node (lf 5370334616419582986) (lf 8877339877325848) (lf 8389851421921360) (lf 5370334616419582986)) (node (lf 14114132549) (lf 62971950) (lf 14114132549) (lf 14114132549)) (node (lf 29151847) (lf 14527769911332) (lf 29151847) (lf 29151847))) (node (node (lf 45425293) (lf 201607) (lf 31987391526) (lf 45425293)) (node (lf 14914706983) (lf 32252157976) (lf 14914706983) (lf 14914706983)) (node (lf 8389164252632262) (lf 8458293873776704) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34019330733) (lf 16385212734514) (lf 34019330733) (lf 34019330733))) (node (node (lf 76309) (lf 14044996081728) (lf 6485628801799204) (lf 76309)) (node (lf 93751) (lf 33864349726) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 30120394836) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65922739) (lf 6694807132445704) (lf 65922739) (lf 65922739))) (node (node (lf 81439) (lf 19358830608) (lf 14316489177130) (lf 81439)) (node (lf 8740697631) (lf 61480) (lf 8740697631) (lf 8740697631)) (node (lf 25475661) (lf 15971275296780) (lf 25475661) (lf 25475661)) (node (lf 208141) (lf 8175849306094600) (lf 208141) (lf 208141)))) (node (node (node (lf 43855495) (lf 212309) (lf 8315213211259918) (lf 43855495)) (node (lf 8199099941) (lf 11840182573080) (lf 8199099941) (lf 8199099941)) (node (lf 31327621769) (lf 14592988194870) (lf 31327621769) (lf 31327621769)) (node (lf 16267907625) (lf 15350793537574) (lf 16267907625) (lf 16267907625))) (node (node (lf 27824823943) (lf 51191824) (lf 25547537456) (lf 27824823943)) (node (lf 8737020433) (lf 23126890526) (lf 8737020433) (lf 8737020433)) (node (lf 13040392777) (lf 7262026287585352) (lf 13040392777) (lf 13040392777)) (node (lf 16524813913294) (lf 29980392508) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 77335) (lf 17344739735628) (lf 13078728570916) (lf 77335)) (node (lf 8668436978558118) (lf 24459111464) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 114393) (lf 28368223800) (lf 114393) (lf 114393)) (node (lf 33215335606) (lf 31979527176) (lf 33215335606) (lf 33215335606))) (node (node (lf 84643) (lf 37772304) (lf 13080339183664) (lf 84643)) (node (lf 25819966622) (lf 27693980716) (lf 25819966622) (lf 25819966622)) (node (lf 59096280) (lf 28357195790) (lf 59096280) (lf 59096280)) (node (lf 215327) (lf 24732790796) (lf 215327) (lf 215327))))) (node (node (node (node (lf 71301) (lf 201009) (lf 8174475453420556) (lf 71301)) (node (lf 31052353159) (lf 7895337473710096) (lf 16792278825016) (lf 31052353159)) (node (lf 101059) (lf 16518473613358) (lf 101059) (lf 101059)) (node (lf 120515) (lf 58543142) (lf 120515) (lf 120515))) (node (node (lf 3938827) (lf 209251) (lf 31714236436) (lf 3938827)) (node (lf 31855040165) (lf 13214572118040) (lf 31855040165) (lf 31855040165)) (node (lf 5984586550283113540) (lf 8880230658773050) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773995) (lf 14523746509872) (lf 62773995) (lf 62773995))) (node (node (lf 4902734445166467080) (lf 26894700584) (lf 49839164) (lf 4902734445166467080)) (node (lf 16518490708112) (lf 7472302250819614) (lf 16518490708112) (lf 16518490708112)) (node (lf 30253882057) (lf 33875359816) (lf 30253882057) (lf 30253882057)) (node (lf 29678161) (lf 16247778498628) (lf 29678161) (lf 29678161))) (node (node (lf 5047131659050690568) (lf 99960) (lf 12254362756134) (lf 5047131659050690568)) (node (lf 25818393752) (lf 15420031537192) (lf 25818393752) (lf 25818393752)) (node (lf 31769177) (lf 15352396292104) (lf 31769177) (lf 31769177)) (node (lf 16807942717) (lf 6204150064894984) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 18092549) (lf 205117) (lf 16236615333900) (lf 18092549)) (node (lf 7663276581) (lf 16512033284112) (lf 16383181627452) (lf 7663276581)) (node (lf 8036632797480068) (lf 16520352668718) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 26511909) (lf 62504558) (lf 26511909) (lf 26511909))) (node (node (lf 10346570253) (lf 199029) (lf 31181557796) (lf 10346570253)) (node (lf 6589009423) (lf 27688737816) (lf 6589009423) (lf 6589009423)) (node (lf 14321218848908) (lf 30113579066) (lf 14321218848908) (lf 14321218848908)) (node (lf 6561611630829422668) (lf 16797529073712) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 14317311564940) (lf 26222821422) (lf 32810002536) (lf 14317311564940)) (node (lf 47008405) (lf 14589766969374) (lf 47008405) (lf 47008405)) (node (lf 108115) (lf 14596209420366) (lf 108115) (lf 108115)) (node (lf 32407659185) (lf 16799554660462) (lf 32407659185) (lf 32407659185))) (node (node (lf 95899) (lf 8455126335372304) (lf 6697148158074922) (lf 95899)) (node (lf 17205419660442) (lf 16521157978152) (lf 17205419660442) (lf 17205419660442)) (node (lf 6237280849675981850) (lf 15348102357004) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 29672001) (lf 6908799584595976) (lf 29672001) (lf 29672001)))) (node (node (node (lf 51726981) (lf 211277) (lf 31175790606) (lf 51726981)) (node (lf 25144153739) (lf 13214557425688) (lf 25144153739) (lf 25144153739)) (node (lf 5912387943877872708) (lf 6768205708162102) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62771943) (lf 16385209064484) (lf 62771943) (lf 62771943))) (node (node (lf 53811845) (lf 26210229264) (lf 24740655146) (lf 53811845)) (node (lf 6589012521) (lf 21218480158) (lf 6589012521) (lf 6589012521)) (node (lf 8389164117101710) (lf 7473268886903872) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8460567284127916) (lf 15349992946744) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 40184467) (lf 17343530989632) (lf 8174478674646052) (lf 40184467)) (node (lf 24878343847) (lf 26862443560) (lf 24878343847) (lf 24878343847)) (node (lf 16796599297220) (lf 17345794863188) (lf 16796599297220) (lf 16796599297220)) (node (lf 13097123769017444) (lf 22047377416) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 10069198377856014) (lf 7048713514014736) (lf 16790399776810) (lf 10069198377856014)) (node (lf 8471211567) (lf 24472742956) (lf 8471211567) (lf 8471211567)) (node (lf 32815693) (lf 16385202773004) (lf 32815693) (lf 32815693)) (node (lf 216337) (lf 8316999112361992) (lf 216337) (lf 216337)))) (node (node (node (lf 9802355207) (lf 210263) (lf 12663458394126) (lf 9802355207)) (node (lf 14645746219) (lf 14176633773080) (lf 14645746219) (lf 14645746219)) (node (lf 8177095005538440) (lf 30112530486) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489413298765205544) (lf 16246160021542) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 14177456430730) (lf 13770107686936) (lf 31721576496) (lf 14177456430730)) (node (lf 15183667753) (lf 16513910201374) (lf 15183667753) (lf 15183667753)) (node (lf 13040392721) (lf 8880507415730248) (lf 13040392721) (lf 13040392721)) (node (lf 32275025102) (lf 29985120316) (lf 32275025102) (lf 32275025102))) (node (node (lf 40185491) (lf 54101582) (lf 16239836559396) (lf 40185491)) (node (lf 8668436843023510) (lf 13768878748712) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108231) (lf 15344343197704) (lf 108231) (lf 108231)) (node (lf 31779385) (lf 6203737748031496) (lf 31779385) (lf 31779385))) (node (node (lf 84517) (lf 25002275856) (lf 16241447172144) (lf 84517)) (node (lf 8740698673) (lf 30109909036) (lf 8740698673) (lf 8740698673)) (node (lf 54885) (lf 15352397864974) (lf 54885) (lf 54885)) (node (lf 202021) (lf 31712139276) (lf 202021) (lf 202021))))) (node (node (node (node (lf 71303) (lf 197939) (lf 12113434140684) (lf 71303)) (node (lf 15829951136902) (lf 27418204176) (lf 14319173532732) (lf 15829951136902)) (node (lf 11428729413) (lf 14183076237358) (lf 11428729413) (lf 11428729413)) (node (lf 100003) (lf 58548272) (lf 100003) (lf 100003))) (node (node (lf 19682827) (lf 207209) (lf 8315214016566292) (lf 19682827)) (node (lf 31856089741) (lf 7895063669542936) (lf 31856089741) (lf 31856089741)) (node (lf 5984586549879670796) (lf 8880505536682042) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 65920747) (lf 28366108720) (lf 65920747) (lf 65920747))) (node (node (lf 19499129481) (lf 32255041576) (lf 61921340) (lf 19499129481)) (node (lf 10774259678340642) (lf 13765133242398) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 30253882001) (lf 27702369356) (lf 30253882001) (lf 30253882001)) (node (lf 29676081) (lf 16246171031632) (lf 29676081) (lf 29676081))) (node (node (lf 24870464137) (lf 6062176698642448) (lf 8316178505166886) (lf 24870464137)) (node (lf 8202774059) (lf 52465704) (lf 8202774059) (lf 8202774059)) (node (lf 31765017) (lf 16385201724424) (lf 31765017) (lf 31765017)) (node (lf 66450668) (lf 6907837511914504) (lf 66450668) (lf 66450668)))) (node (node (node (lf 9710085) (lf 222127) (lf 8386956077071372) (lf 9710085)) (node (lf 14107824677) (lf 37810192) (lf 16798721298492) (lf 14107824677)) (node (lf 52792967) (lf 28485658670) (lf 52792967) (lf 52792967)) (node (lf 61196965) (lf 15347303339044) (lf 61196965) (lf 61196965))) (node (node (lf 9434640309031940) (lf 207221) (lf 23934297126) (lf 9434640309031940)) (node (lf 14911036943) (lf 8881050729097240) (lf 14911036943) (lf 14911036943)) (node (lf 14919441935) (lf 17342305202234) (lf 14919441935) (lf 14919441935)) (node (lf 34020383467) (lf 15349991373874) (lf 34020383467) (lf 34020383467))) (node (node (lf 13380115) (lf 83502) (lf 6203878945082404) (lf 13380115)) (node (lf 64320165) (lf 15414400696350) (lf 64320165) (lf 64320165)) (node (lf 124627) (lf 16520354783310) (lf 124627) (lf 124627)) (node (lf 16593399685296) (lf 6483563459385352) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 49100435) (lf 19339431952) (lf 8315629286219818) (lf 49100435)) (node (lf 16793237037) (lf 16522768597032) (lf 16793237037) (lf 16793237037)) (node (lf 108235) (lf 28356671500) (lf 108235) (lf 108235)) (node (lf 207763) (lf 13074970474504) (lf 207763) (lf 207763)))) (node (node (node (lf 10231303) (lf 221517) (lf 5992632319232014) (lf 10231303)) (node (lf 16103487915146) (lf 14588952203288) (lf 16103487915146) (lf 16103487915146)) (node (lf 31327621831) (lf 25012237366) (lf 31327621831) (lf 31327621831)) (node (lf 62770855) (lf 14523743888422) (lf 62770855) (lf 62770855))) (node (node (lf 6316368399) (lf 15419373043728) (lf 27961892906) (lf 6316368399)) (node (lf 6589010449) (lf 14589757509662) (lf 6589010449) (lf 6589010449)) (node (lf 15187877453) (lf 8881056097806400) (lf 15187877453) (lf 15187877453)) (node (lf 15195741743) (lf 15972897443896) (lf 15195741743) (lf 15195741743))) (node (node (lf 40184453) (lf 14595423774792) (lf 6697147352768548) (lf 40184453)) (node (lf 24878337687) (lf 30089960488) (lf 24878337687) (lf 24878337687)) (node (lf 45651) (lf 32271032416) (lf 45651) (lf 45651)) (node (lf 66448115) (lf 23926432776) (lf 66448115) (lf 66448115))) (node (node (lf 15281266963606) (lf 23123220496) (lf 8316591358901290) (lf 15281266963606)) (node (lf 25954186935) (lf 8458016311513132) (lf 25954186935) (lf 25954186935)) (node (lf 48671) (lf 14521858541582) (lf 48671) (lf 48671)) (node (lf 211225) (lf 19095624716) (lf 211225) (lf 211225)))) (node (node (node (lf 9808654857) (lf 212315) (lf 15962004813838) (lf 9808654857)) (node (lf 14642600485) (lf 6767926803721240) (lf 14642600485) (lf 14642600485)) (node (lf 104011) (lf 33870641206) (lf 104011) (lf 104011)) (node (lf 16524007557320) (lf 16797526452262) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 2285640201) (lf 16518886776856) (lf 46692402) (lf 2285640201)) (node (lf 5480322201191733288) (lf 6767927609027614) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 15187874321) (lf 14183087250504) (lf 15187874321) (lf 15187874321)) (node (lf 29679213) (lf 31733897276) (lf 29679213) (lf 29679213))) (node (node (lf 41758355) (lf 55674452) (lf 8316590553594916) (lf 41758355)) (node (lf 16257413687) (lf 24995984424) (lf 16257413687) (lf 16257413687)) (node (lf 126687) (lf 14522125405192) (lf 126687) (lf 126687)) (node (lf 128635) (lf 8174062599686152) (lf 128635) (lf 128635))) (node (node (lf 10280713976038404) (lf 13213498376208) (lf 8317829114798128) (lf 10280713976038404)) (node (lf 17071665) (lf 33868019756) (lf 17071665) (lf 17071665)) (node (lf 58987) (lf 16385203297294) (lf 58987) (lf 58987)) (node (lf 197927) (lf 11288800413708) (lf 197927) (lf 197927))))) (node (node (node (node (lf 75403) (lf 207155) (lf 8315625259687948) (lf 75403)) (node (lf 5513169417) (lf 8880637338491920) (lf 16793084132412) (lf 5513169417)) (node (lf 5840189336398889988) (lf 26875039790) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30724709) (lf 108092) (lf 30724709) (lf 30724709))) (node (node (lf 53287563) (lf 203117) (lf 14313536387092) (lf 53287563)) (node (lf 16241464267916) (lf 26883428376) (lf 16241464267916) (lf 16241464267916)) (node (lf 28105348749) (lf 27697650746) (lf 28105348749) (lf 28105348749)) (node (lf 61707947) (lf 15350796159024) (lf 61707947) (lf 61707947))) (node (node (lf 28089589385) (lf 33874049064) (lf 31725246526) (lf 28089589385)) (node (lf 48064147) (lf 14040011151390) (lf 48064147) (lf 48064147)) (node (lf 32401363601) (lf 30118297676) (lf 32401363601) (lf 32401363601)) (node (lf 32409246417) (lf 16248993536104) (lf 32409246417) (lf 32409246417))) (node (node (lf 14868143221908) (lf 7469551592681488) (lf 15965226039334) (lf 14868143221908)) (node (lf 33738815155) (lf 27411912744) (lf 33738815155) (lf 33738815155)) (node (lf 59093705) (lf 15344344246284) (lf 59093705) (lf 59093705)) (node (lf 32830049) (lf 12112897269768) (lf 32830049) (lf 32830049)))) (node (node (node (lf 39129733) (lf 204101) (lf 22048950286) (lf 39129733)) (node (lf 14105727497) (lf 6766277536267288) (lf 8176268870715454) (lf 14105727497)) (node (lf 10890808901) (lf 17347405463598) (lf 10890808901) (lf 10890808901)) (node (lf 64342725) (lf 15349182394404) (lf 64342725) (lf 64342725))) (node (node (lf 45423243) (lf 215971) (lf 26350225446) (lf 45423243)) (node (lf 8468059663) (lf 8881875362824216) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485730830) (lf 7261750335934528) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34020383437) (lf 15971285258290) (lf 34020383437) (lf 34020383437))) (node (node (lf 40708755) (lf 15419384053818) (lf 8174203796737060) (lf 40708755)) (node (lf 32797451428) (lf 8882975679766558) (lf 32797451428) (lf 32797451428)) (node (lf 12504566293) (lf 33876932686) (lf 12504566293) (lf 12504566293)) (node (lf 31255155) (lf 5780013451320328) (lf 31255155) (lf 31255155))) (node (node (lf 78996) (lf 14175560028176) (lf 8316179042037802) (lf 78996)) (node (lf 21732014455340) (lf 32243769384) (lf 21732014455340) (lf 21732014455340)) (node (lf 104091) (lf 14526153000972) (lf 104091) (lf 104091)) (node (lf 198925) (lf 16236078462984) (lf 198925) (lf 198925)))) (node (node (node (lf 52236935) (lf 216399) (lf 8174200843947022) (lf 52236935)) (node (lf 6588487205) (lf 39866392) (lf 6588487205) (lf 6588487205)) (node (lf 28104297097) (lf 13768354467894) (lf 28104297097) (lf 28104297097)) (node (lf 119401) (lf 28363487270) (lf 119401) (lf 119401))) (node (node (lf 21378702983) (lf 26210267152) (lf 32793749546) (lf 21378702983)) (node (lf 15179472401) (lf 41439262) (lf 15179472401) (lf 15179472401)) (node (lf 10892382737) (lf 32262643776) (lf 10892382737) (lf 10892382737)) (node (lf 12885191691901998) (lf 16385214307384) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 76421) (lf 52528712) (lf 8597103459721252) (lf 76421)) (node (lf 33201942195) (lf 23592) (lf 33201942195) (lf 33201942195)) (node (lf 45591) (lf 17349552959600) (lf 45591) (lf 45591)) (node (lf 17350255036628) (lf 26342361096) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 18979) (lf 14038120553488) (lf 12255704933424) (lf 18979)) (node (lf 13219823971486) (lf 7895341231806508) (lf 13219823971486) (lf 13219823971486)) (node (lf 115297) (lf 15348102881294) (lf 115297) (lf 115297)) (node (lf 218393) (lf 22048425996) (lf 218393) (lf 218393)))) (node (node (node (lf 27017945737) (lf 211297) (lf 8316587600804878) (lf 27017945737)) (node (lf 8199096845) (lf 8878989144779800) (lf 8199096845) (lf 8199096845)) (node (lf 61710027) (lf 7472306008916026) (lf 61710027) (lf 61710027)) (node (lf 32273452232) (lf 15349989276714) (lf 32273452232) (lf 32273452232))) (node (node (lf 10876100105) (lf 14044987168798) (lf 31990537266) (lf 10876100105)) (node (lf 5480322201191206928) (lf 24469072926) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 30253883085) (lf 28506630216) (lf 30253883085) (lf 30253883085)) (node (lf 15195755089) (lf 32807643196) (lf 15195755089) (lf 15195755089))) (node (node (lf 48049799) (lf 17347424090208) (lf 6204154091426854) (lf 48049799)) (node (lf 8739115545) (lf 14594320924712) (lf 8739115545) (lf 8739115545)) (node (lf 126615) (lf 14523736024072) (lf 126615) (lf 126615)) (node (lf 66451131) (lf 6203875186985992) (lf 66451131) (lf 66451131))) (node (node (lf 15691169481860) (lf 7261743893483536) (lf 8390122004863024) (lf 15691169481860)) (node (lf 17068593) (lf 24459111470) (lf 17068593) (lf 17068593)) (node (lf 124645) (lf 15349178200084) (lf 124645) (lf 124645)) (node (lf 207143) (lf 8385169370662924) (lf 207143) (lf 207143)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c1833609183899cac2b29c9c35e0df67230399ec59c7c862437d1964378ac52f1cbb228d8b3e2f1671b0a3837d42fd15a42f67173a6a6919c4c0e60c8670f3ad8f299c2c71a0cd67071c688159c0ca422f466b30d4a6b19bfc13601366fb3bd8f299bdca1a26666f303983153c9cd6e3be8f259bacbba9ba66ef2bb8afe9bac7b22d366e72e08f29413d17e41366e34418fb745f8fb59b7c2aa01366db3bf8f299b5ce9e416916745c91659aec2d61e8a6d59adcba60d38bc243f91960b487a69ad4fc79ae8fc59b5cb222e9834e9a783959b4c5868f866cf2998aa59b2ca0623d895d9b1cc623664a9f2998a9d9a7c7560c641170b4a69d044c11200681159b0c0e622866bf18e87599aed19643f66b73f183959accbba1ed82fa0eb41bf0bd81bd9a4cb16298a6919abcefe9aacd7e3cb66a70ac837d0abc7ba0be8b4d0a7c2ae0a7804d9a8cbb22f3669f2eb878e0d383959a6c8aa433d0ce9a5d19242350d345f90d19a4ca8e0c6a68f43391923ec668b0b8833d9a1c1b20894bcb2ec8bc99a0cb222f0667f0d983ad0fac0760fa667b2cd8aa199dc8462a866731c18b2e0c84dab04e8da932cccb632c8b0199bcd36374666b30f8eda335442f0f48cb610b510f3088c0a02e84293efd10e3ef666740b8fd5998cc6233c665f3198cf1996cc62367665737e8db5994c08a013664f34a813a14884b1962e58a3f665e332aa5e1992ccae37466470538b85990cd2a12a663f3958c6298dccaa33c500b344858604984953fbccaa9474bdb02b85760ef8fee1048bda2f983e6989a6353fbc3be3fb8ff2462918e3f5900a0f98bde98d663b07480c22c0505f454905d98dc12615d849598cc3da1ad842598bcf1a1dd662b05184ad989e5423f5508343e9081988cff63f543f30ef83f1251c9462e1661f144813a129661b3438d69985cca230c66132008621983c51212c65f337aa5f1982cf1e3584bf337a8bf1981c86e01366032068a8220f65ef154812697b65ff0f68c0a306843200c864d97ec3da00b803e10c8c0e19365f70ef8c5a0f965f33428d6197bc3be12f848d97acb362c0442f034842d938c09a93865e73478d990dcc3720db804d978c0c610c65df0f1872a1f7a559401c7f217b4f634018f62976d0561dc65d73068dd1974c56a17b65cf0f0869218b65cb3fb918a40685e9971cc7a36665c30e981d196fce0233565bb34e8b8596dd17244f65b3458918e449485f207895621748432068c562a0884196bc9422e1502f462902d3f0c3223ddcf763f065ab2de8961969cea60a58f6e45b511740d91724034bf33428c8e3588bf244d918a44565a3207885d967cc9e374659b3278cf5965cc9e33c659341f916b4549169963d13a962d18e407514b108842600b8c0a12d4f733dc91493fdd18a3fb4f673d98ff5447cbf23dc911d961cd0e12465833488d262e1657f3fb918a406657b30c804e1078c320138eca0bf86d995dc7fa17b65733fca56f463900994fc3ce95a83fe2fd8bfa94f656b006801e10a8c0a12b656740b918a457656334a84ad952c26e18a503b0f3a5493dacf6a40e655f0d78759956c1221368772123a5579509055954c3ce0ff654f0f38d2a92d654b00783fd951c81e0278c862154fab207809e32188593dbcf6e3ea6543462900540cd18e40c48eb0f284561a488ea004863194fc42a00b84ad94ee4da0e14f8b43e8f8994dcb362a96517945900594ccf8294bd17241e65173d8a51594ac122138816d949c3ce0278c860ff652344f8fdf45c8fdd947c0c610a651b34f815212c65173df816d446cf664468bf136acd3612b4bcb2cc8bc9368cda22fe8da9944c3c602b8576104549b3e481e34658fc5077c1de00b81e11bbc7021bb870652654ef1bd870a53b650f3ce8f4266f65033b6a501942c0aa32484115a4d69233297b1941d7825df8e9a5d765033848f126af5f6b2b38aca0d69f3b0548b857a5cee63b69f697a3c14634a84b57a0de8e7a09e9615f9f397a0c5961609e817a3df2a7a385867e564ff32b8d1e378562f182818e0974d0334095a258b8cc658a5097456909593ecbb22cf8a3a2f241bf06fa4ed56dc6560e24d0334095b633095b1340ccca333967933fcd022fd8cfd93dc44e10d9eed93ccbb227f88f626464ef0d483a9933cbb69335d3f74f9d3a2c05b776dd9b7a2c064eb34e84ad3c1cf063c08c31939c36601348eb3248415237c8ea2b488dd938c81e2a68c7e21764df34c8d2e2e164db0d5835a01364d74408ce346490cd337cce22f68cdd934c8f224864cf2198999932cbb22878bc5931c8f62564ddf34d84b5376cdde3028dd9930cbae2cb82d21c1839e92fc3221d5cfc64658fad0d1c4a612b835e34e8d3e2e143370d18ada0cd47531d58b821d464bb3438d6192dc3fe00784ad92ccc8e3448db992bcc0a2fda4ab064818e3674d8b35c8d8a30c64a735d8d8e30c4b4f0da83ad2acca622ac8b4e2a364a30d483ad04fc2da0e5413704d813e2e1649f0ef83e9) (ReplayFast.packedGroup 6 0x934a8222a168b3a2c8391a37cc7e21368dba268385a35c86626368d323c90e9a33c09221468cb2df896125cc86225c68c73b8a211a30d17e0df655b218a559931ca029314fc73f18ba5a2fcc8696868bb2778ba5a2dca8e33891022e968b32b089759e6e79a24a68af1e8834e9fc68ab2d68391a29cd1e36768a32cca6a1a27cefe3cb669b20b8b969a68a89a26c09221567eb056a7e9a25c2d206c8316a11cfb6a116893073a4eda23c132069688721881b2a21a845a22c2fa93b688742488a5a20cb3e9a8687f2de8965a1cc35e3bfa871a1ec0b2041655b06ca559a1dd0be3f468733cb8f2a2e18c723498d9da1bc952069686b351815a24c68672f18d7e9aaa7ca2de8962a18c95a0248859a17cc7e3cd43139a38311a16cec61908e91a15c13606968532b1909622943bb0da83b9a13c07e041684b3038ebd433c8aa18fd0ce2a142f30bc863da11cfce42ea559a10c07a069802e04164df2cd8aa5262e4de2628905a0fc866264683b2188975961c08621442ff0bfa585a0dcad22f568339688c7631f8f31a0bcd7e39d682b20b8a8aa09c91ea08d0aa435681706f823605d8186a0567b32e5882e9ec8a89a07c2c63af681b06183899a5c89e9a5891da05e4eea04c2ee013680f888889688a680b0ea836a1f0680720ba24918fc63e0a2680331f88559ffc8f626367fb927a58a17f67d72d689759e3c2ee0a266f72cf8bd59b8cc6a21566b733088a9995cee622a66433bf875925cc8f225c660f18e86c997cc6f29b865df01f80862a865870bc804d95ac91e25c90b2427655b2eaa7d5952c9be9e3650b0f1a55992dc60292d43470f5834593dcb229ad54ef323a6554e9c54e97745c317093a5465cbb69bd43eb31783e9464c3d2990514b0f59149463cc3a97c518b0f5a641458c3d698347031c094ed456c44a93d51570f2a549454c45a942514f0f1a58544ec3d695a439b2eb8399102c3c210246330f2863118bc3ca18b46370f2863518ac3ca18a44130f08411106c3c2106440f0f0840d125c3c6125448f0f1848d126c3c612644930f1849120ec81a20e483f206883d2a4ca622a443e70ef83e525dcbaa25d4a8f2988a8d2a1ca622a143a32eb83a10e4cbae0e4439f2eb839d25fcbaa25f49732ea897125ecbaa25e43ef0ef83ed0f8c3be0f85133463916141dd18e41d4fdb4638fd943ed18e44e50ab45690a93e7d15a3e750e746490e5428d19242850eb46590e941ad06a45550f741a9131421d06a4214f7b43e8f793e9d1523e950f3462914d2d7d0f62d750ef43c8b5d43ad0ea2d750e743b8b5d2b1d0e62b150e34388ac59fdcc92105c3c210567f30b683972eb83952f0cb222e9cba62f043af0d482e20eb667f2eea67d99eca6699e484301c8841978c3d2978500b0f1900998ac3d698a651f0f4a51d36ac3d636a41bf2ee81bd93bcbba93b5e8f0f59e8d93ac3d693a4ddf0f58ddd213c81e213485b20788593a4ca6e3a4428b29c828910cc3d210c44a70f584a52f4cbb22f4442b0f48429109c3d210944230f484212aaca662aa4aa32998aa1241c82624148532078851215c81e21549932ed89912f5cbb22f544b70f584b512ac3d612a44b30f584b112bc3d612b49972ed8995263cbb6263499b2ed8999267cbb6267464f0f6864d0edcbba0ed43ab2ee83a92d3cbba2d343af2ee83ad0eccbba0ec664f0f5a64d3fbc3d23fb651b0f5a51994fc50e94f64cb2cfa4c99fbc08625767eb0a383799f9c1920e043bb2ee83b9928cbba92867e30d387829ea67df21a8b019f6cbba06f817608b804e0bba4ed9f5c3922d689759b8c2d69a0cb222e983229b8a6819f4c8f625867cf01e81011a6c2d61a642ab0df83820b082aa9f04aa729982c62a967cb35e8eb23cd67c70df83820a982be9f0c17601367bf79ca006116a05996dc6f20b5a69141ecd6696d90799eec86293488a29a5e69642867b731b8cf59ecd0ce22767af27f89599eacbae0b483959e9cfb60c867939e497e99e8cefa3bd8c3145fcb823cc509345f90919e7cd7a35b8c3145cd7ea3d697dd40dd17240d678f03aa78d9e6cd463cb679742c90892a2ca622a267933d597e59e3e6de089909245f8f995ebccc633397ad9e2c862229678742c8f919e0cc7a3cd677f0f3867d9dec82e22743ff19f83fe1a067773f3904f41386999dcc2d20c6676f10da1c59dac0e20c843ff02583fd04fcbae1ea813d41bd0963ee4fa341b8fa19d9c3127c5cfb63e65ef77e99ef61109f1542cd19642c65633bfa6bd4e9c5de17693a5530c0e203a94c10c9c3d695843130c98abe0c46677299a6759b7ccce2c980ea21889be22946cf10186990b2c2ca9b746cb1b28afe1b367630b4a6919d7c2b60baa75b2ce833d9d5ca623a68a8d2a9ceb62a942af2ee82ad9d4c2ea1c4a74f0ac833d2f3cbb22f3674b26181dd9c0cbb29c06747183881594dca6694d6743298882e2a1673f01e81a5411d1964114bcf2d08bcd9cec35e9b6a73719c837d9ccc2b21c6a72f)) (q (ReplayFast.packedGroup 6 0xac4cbb638e8dd9602eaea1f255d32ed8bba57a986a06c93cd4eccbb62ee95d260281b24ec571f5c7971626a9711ac3c1320756b0b7189c19ac1cbb6ab9cd36ab96b032ed8d363278de1abfc70e1b66afb0518dddabdc6760e16af30779b39ab4cb6a0e157372ed8bb25d389b25cd53872ed8bb24df9386ab489c23619389abacb6a2d9aae9abbc1de6f7690f2c2a90dabac63a1d8559f2ed8bba56781b25a96ae732b8de1ab8c6621b46adf336aadb43d9001ab5c0b20756ad32ed8bb24e1937e26a9379ab2eaca73c85266d56acb143851a6d76a970498552aa585e9718c4ba6d0851a14c85267099c5a7109c2eab29c3a1fc9c627179c2eab49c4270e87f2982c8165a65c63343855637d85ee406901e95090fa124872e70c86627188c4a9826ad3154854a6ea9c1eab3ccae9476acb7109c5a7098b6a2d9865219b9c321d89c623cc872e3c796f1ab1cbb62eeaabdab0cbb62ee854e1599d166fbaabf051aabb03181e5aadeab676b9d2a1199c7daadeab6752846e71d6ab7117847a7246ab374d9cf21609d55059c06a20ea5320596aaf016a49daaac0d20318991aa9cd2a145a629aa8e5223596a9b048aa99aa7c8be9516a9b344855617caa9795b849595fc55e17ca57e1046a8faa399d626d9a25673c9da6736a9326b89ba67459cf27089e66736a8f26a89ce67a6a8b37288722636a872308c6a0218859a39cb0ea39427f09f81420134bf330e8bf1aa0c1a20e16a7f80ba2aa141a3dda9ec4aa12d813a15165cf3a0a5cda9dc08631a88c22156a7334a8c7a1478d9da9bccc6330971da9ae2628788e1a8966a671c6880da98c2b62a86a5fa96a2c689f84527bb6a5ba96843a11a9f0da96df6210fa329a66c60e204685f31da85d89bc9cea665eff7bf8466113847e7b55eff89b84721109efd89be26e7b760438af84fe8106a57a95a3928b684be8f66a57a9584c2139a29da95e2b6133a369a94ea528b6a05a13aa3d9a94ea5280e84e67fd6a5313f84f28ad57e37b1a18610fa15d5a4d6965eb96925f86a4f1a2aa4b0a0864da87ea4aa87a0121359feda87c4e2a876a4b817a2de134a395a91ea4613684fe8a86a4780884ce7fe6a4308c824e2646a3f110844e8aa690b38ea6614a0d2f248292e647b9282a429261a8ec95229462af8d7a2ae133a3cda8dcc7a95468b72c2a8b5a8ccee68116a2f3e89111a8ac9fe2f56a27a4e8cf1a88dfc61339fbda87c5068a46a1b34d84a989bc45a89b617b1e7840685e6a172d48ba5a84c35e0e1682f288a82d22acb2e33080e60c8906e22a6a0f2cb8319a82c35e0e06a079298f2d240c90201366772cda675a80cd2624169ff2cd88e5a70cc0a33b681b02280922a842c30b0a819939c3520e042ab93682a90ede9c20ed83b20bda4e5a7ec13207667db0978262061a7d9a7dccda43d8fe9a7cc7b2204699b20b88622e2a999a7be1c2872a9eb1cba195a79cb7a25669e30da83b1a77cada2be88e1a76c8760708991a75c18e0e269d3356a22da73c78220467c3061a7c1a72e8f620e678f0d8a78da71cf3a55d69c30bba4a1a6fc3520df69bb3648f2da6dc986294497b23c8979a6cc5a680b69af3d49589a6acf5256369a73608f2da04c2f6a0469a32c48b2654a5e8f1519e8e14d699f51c8f3a519671f2eaa71da66e4d2a3890a64248eda22768532ea8862a14699728b8bd1a64cc1a367698f92fa8ada4be92e0e868e72e5882ea39698b0638545a61c1fa82a67f30d3a69f1e882da9a7a7f1a25c862a25597765d8f3e65760c3159856a156a0c1a60e3723b6a3699d8e762a61a9828d684fe802698712f84ea139a011a60c4ce134a02d9d8e7628aa9fe6136a2899d8e7627f884f28a4697f12f84ee139a395a0ac4ce135a3dd9d8c4c61309fed558c7aa1e7961145ecb8a9d8488b2c79561220ca6222090ca4368ce24378f7645e831e2228ee9461c1a215151770b4a69e9ea4ab3026a5a12a4cb9623ca7b2384a829220ca622ac8a9245d831e3eb8f7643791862205177221889643791763ba6897039a895a5ec2da0b59489558cb122cb9561a5dcb962a348af23188ae2c04ca73298ca22c069732e28a8d54be972a5b8b1e2cb8b2654b69732c28b162c3952da5bd56a2c89a85a4ecc66a4e696b3d49681a59cd7e36081a5a58cbba1f4695f0b583192a2c82e2a2695b1d6a4ea1d4695720ba8e1a54ca122f4694f148832599eca2a2f4656f95b901d7ebdfae79e8206822484b21282c299e694b35f8959a51c756a2b69430078105a4fcb0ea0a693b3188f35a4dcd3612b65c734aa5c5a4cce5a2f5692fa1d897d9dac70a9da692b04e84ada49d0463eb692302ea7cda47c8262e16917a4597dda46cc823af69175fb8f3e5fa48832208ee9a44c0ea089690f2e28ba5a42cb8a93d69071ea81ae0e769031e98399a3fcd1e30c653b007818294e68ab06ca8aa25e68fb06c839197cc0e297c68f74218fe9a3ccc7621568ef0d981ca0ea68eb06ca839a39ca86a088931a38cb96) (ReplayFast.packedGroup 6 0x3fdab5e6ea57370ef83ea0f883e697d806e3118c526e050eb71282026ea412b07a824a04a85f104bc4ba74fab0a6cf9bf60038522014873204b8bdd2f8d59e6ed4bdf6b69b2a37d959e17c412f12eab0a74f9b3e6fd800e14880521cc8bde17b812e17c4bdf2ed8bb23798df6380812a29588ce78f412f12eab0a74f9b3e00385220148732567812d2e8c7de1f99d9904bdbd21f7812d1ccc56215b87326fa9bd23148d0a0f98a473fa8f72acf47332ed8bba077aac608b9af1014c5226fd84ba2ed8bba014856215b856a04b873207781ea08d812a17f473301683e23fa8f726faab4e6f4412f2ee87d604b9bd26ed9bd61fc87ce1a89bc904beac670740531489bf612e8bb62ee805204a85f207a81fa084aaed04ace0e37d9e31014c4ba01683e23f98f7a1489bf6014887a068812a07a823617c80f237d80a66fa412b2ed8bb22ee8a5237985ee17c81fa1fe81de6f4405312e81a22ed8bb22928732291400fac29d3e6cf9bf61669c6212e853a70280523f58fe63fda54243c90823de8bde2f88c5e01d812a04b90ea224800e2548ba1003cbb62ee9d06344900a1259bde046800eac5aaba73550eb7028bb62ee883a2428ba243a81ea07e82126f7813207580a2031ab1673550eb17c80f2383800e7418c9734484952e8cbb62ec8a46325873337981ea17c412f0368bb62ba8bb22b3887a23688e22548e5229481ea08d80f20299ba904ac4ba2f880763178d466fd812e21e9d1a04a412f70284ba1cc883a43a8e0e04b89520658ba143ac4ba1cc9c0a2ed8bb217c81ea3258ba226f89ea6998d866884c972ed8bb22548a492e8cbb62ee8ba11ccdc0a2ed8bb22ee890a04b85f207a8a4a1cc8ba37419b1e344900a1259bde046aad51cccbb62ec89de26c89d6679412f7028bb62ec8bba3798e0e2919d066c78d1240284966f7811a08baad504acbe221e883e20e8a622e5890a7028bb62e89ade344900a1248496046812e04a8c96383892a42790ea1cc9bd26c4822e02c81d9325c5f25cd892a42790b236f8db632589756b7daf674288ce7418e0e17c973727797352f8dba63449d012f7c052024895631d885e215887a2f79d1a2f840530f880520f94be37028c7602489562158be2344885e3f58fe29508fa612580066cd82c66b74bdf702887a7468be2344805a2f7a6260f84be37429bda2f85d1b3118e02323a9f60f94bdf21e9c0a01683e23f88fe63fa8fa63de90f62f78c46704ce02703cc8e3365c0b2ed8bba155856215b9ca26ee9c0703181320794bdf2f79d0a6f6c8ba7418e0e08485f12f7c87a29d84962f7800e03c82120b19c0e22e9c096e9cbb62ee9d02155900a1259bda046800eac5aaba7335b370248956217885629d8be21558bdd2f8daf62309d092f7c4960058295014cc5a3118c5e2f88bde30d8052001800a016806e6e98556125900e40d9b367759c06789866675d872e18d5b3725588566b7a4e2792aa766cd5adf6b788c27035bf70ef84ba408901a3f7a5420fa83e20f98006016806e30d8bde3118c5a3149b821489ba615584956e9dd026fd9d1a2558a9a2ac5b837049e3d6cfdd3eac284ba6dca7f66cf83e23f6901e38287fa7875b3f3169ba63119b923179b82016806e6b5aa866cf5e1f2ed8bba78767f76dc8bb62ee83e63f6901e38287fa787c5ee17f856e07aaaf174feb0a12e8aea2bb8af22b3ab2e74f9e1e3f58fea3fd8f72ad485161449b726e69b76314a7f66d4ab06ad29b9d9fdc5122ed8bbaad69b3a02bab5e6e7ab023769b92181a7f61a387cdad7c0ae164ab15ad6c5122ed8bba05181de079860218280a21f38dda1a39b9e3268415ad4eb0a74f9e1e3fa8f723f5a542acb84ba2ed8bbaad49b7a73f9dce14b9e06314ab5a782900aac69bd5ad6cbb63768de63c6a4b9ad4eb0a7878fea3dc8fd69508bb62ee980a1808606077ab52ad5cdda7176b5312eab52344900a6ce9bd214b9bea314ab3dad4c4ba6d59cfa14b9d12ad3cc52ad2cd0aacf6b37728900a6ed580b2ee980a1f35d3fac29c6212e8bb62ee9b5eacd853a73c9d3e3f58fea3fda54243dab4a755900a6ef813207980c60289caa15eab15ad2cbb62eeab123478dda93f8de27528de638f9caa3228c463369d422f6889a6ef9afaad1c22e0776b37acb9b5eac29c6212e8522acd6b4302e804dacddd5231483e63f5902e74d9d322eeab421f587ce1f2868eacd6b437548c520f98fe2417813a74cab327548c520f98fea3dc9d32a9e8dde3419d56acfcdeeacecf1a3586b371c8873a748915618b9bfa3a09d5e19c87f674a6b331c8a62dacbcb6a2d98782aca875a18e96be5b58bba1ea95bdacad6f6aca8bba56f6b2b1e996bdac7c7a26045d3f0ef8aea2bb8af22b383ea0f8a5f674f806e75789569389bf9787c3be12e83ea0f883e6016806e3118c5a314ab1e704852e6e09ad66cfaa866e95c136ca9c127969e1eaa1ca9aaa16b2702b8411ac8cbb63908dd9ac7de3e14b9b91ac6c2320776b173268411))) (q (q (ReplayFast.packedGroup 6 0x3c69b29789dd32766847611e9b127799e1f02e9dff32a8429757dd5e77f8f1277b5d8f7639d3277b84463c49d9a19b9dfd763dd421119d5e19b9d773c69db5757cf1a3c59e59750cf1a7544f871f5800e2ed8b6a2d98bba37686063e1870e1f49bf2194866e1d8851eac0ab0672c9d061139d1b74f9d31741dde63c59e4972cdcc23c69ce16fcdbf214eab02ac190256fccbb6ac4a4fe409d0266fc9c661199cd96fcc44e10d9c91409dc76752844272a4f870039d063c69bf2ac4aab60039d063c69bf272c85324099b5e75081f63e150270039d063c69bf214c902607c8f856fcdd5276d847611e84466ca9e3e73880ba3278429409dd1a6da84466d44f870039d062ed8dda37984ba2bb8af2056811e7469bf201881623e18f8a41790261dc8722a5886d61989d3e17d855e3c59ced74fcf167575bf374f9bf26fe8f1619d9d5d74fdbfe3c586767715bf311e84467369bf23c68f1638e86767965d1b2edab0693f853d741dd32766844611d9cc204b9b11718cb66a69559f718959d740dc661589c9d72ccbb638f8dd95b5d5be1ea96d5718cbb62ee95a9712dc4a6ee85967455c4b160857e6fb5c0b15caab293f9ca92e8e622ad747db2e89d321f69d29701cbba1ce87c93f8dc063f8856a43a4fe33f89d35701dbee78285667555bf72da83816f7d0563c587796f6cfd640b862d6f1c7f61fe9d296e9cbba1f3400f0038b6a05683816e2dc421fe9c2d6e0c65eab45b3f71087f670e5b3719783855d3c42a00e8c315cdcf8a058538702aab1543ac5961639bbeab19ca93f8c56e1589bd6ab19cc5065c7a6589412f02e812b32b8429028cbb62ee823a07740533d78f4a6ae40132ee879a1e29611003eb0a71884ba2ed9d3e166800e004805a0f88fd63fa8fda3fda54243d901e01480a21519b9e34aab126e48c463768de23798e3e32281966e240a3718ab0a74f800e00484ba01683e23f58ff69508fda40780523f8905e2ed8bba148813a028812a07a85b607e81de6fa9bee6f4ab32377412b12e9d3e0038012ac2805a0f88fd63fd8fda4079c62950805214880a22ed8bba04a8d36ac18dda3788de632285fe1f5812e10287ce1a387c61fe9cc11f1c0aa10545eb2ec840f3d68f426ae440b1fe9dcd065c89a336412f2ee879a56f412b0039c5d028c0a217a85f21fe8129028cbb62ee81ea07e81de6fb9bd2103a575014c59a0ef84ba14e853601497366cd840aac480a204b81fa6f891526ed412f347ab122ed85f23798dce322812e4549c1d028eb1203684ba2ed8aea2ec8ace1f185f237980a206582362399c4a673aa925d340a34e180a11f1cbb62ee8731028cbba2ed813207580a23478bb23738c8a1049cd6254a9b5102cbb62ec8bba77d9ce602a840a104868e2f984921c8872a78287c61f585ea17b81ea0848de643a5b372ed8bba7018bba6cd9df66fb81fa97b85ea1c8872e1ca87d67639e0a1ad87c56cdcbb63478cae3738de638f85f207e82126f757372ed9d16ac49d0a454a4fe72840532ed8bba5cd813207980c6707854a70940130039d3e166ab0a7188bb62ee801214e8536014973604c8bda0799af6031854a6bc57372ed973693f9ade6ee854a6ed5adf154855e728573774585526fb405312e805271750eba8e9e352f6cbb62eeab45014cbb62eeab120149d0a6c88bdaad19be12f6eb122ed8bda93f9cd9014cbb631183e63f6901e0149af643a9ada2f6a4fe6bc50eb2ed90ea3798dd943acbb62ee85f21ccc1ea07740532ed8bba01490eaad1873143acbb62ec895238f824a294473331183e63f6901e43a85f238c9d066f78bda73540532eda4fd004c00e74fab0a12e80121489b9e6b5ab126e48c460f98fd63fd80521cc8bdfac19b511cccbb62ee8c9210480a202b9b3a05181e5014cbb62eea4fe6d4855e6ce81461cc40130039d3e166ab0a71884ba2ed8bb2151813a5cd8fd63f88fea3f68ff640b905e3dc90f640780522f780126cb9e522f89bee15785667399e0a6b79b363798e1a3899e4278d88ce0928a556cdcbb62ee85fe56ac1ae06d95a96b7cbba1f587f21f386a276f401304e9ae6377872234d8bb63788c8a3768de6ac1ab022f880126ed9ce21598c52731873a72c9ade18b8beeace5adf2ee868e1f387d698b40131c8855e1569bea6f59be2314873a3369bc621e9ade105801218a5adf2ee868e1a487ce6f287d61c685fe07a81112f8cbb62ee87312f7cbb62ee9df66c4ab06730855e6f4873302c81e5014c4ba01481ea17c840e717405312e8bb62ec805217b8de61039b2e7948e1a3899e4278d88ce295440f3798bb6376412f736ab266f8412b3798bb677b9df63868d363738c9e77940530148bba2ed81de1f584ba5cd8fd67118ff61f287ce128868e717ab063768de23798c8a17c840e2f840531f79c41003dd3eac284ba2ed8bba6cf9bf60038522014873204a81de04b412b07a812a17c8df66ca412f12eab0a74f9b3e6fd800e14880521cc8bde04a812e5cd8fd6) (ReplayFast.packedGroup 6 0x23553a72ee840a3e18b6a2d993a62f68be205185362059d3e20453a7702800e1f68f861028fe29fd93a673b5d07156856a7395cef00387da3e18fe22da8b662bb8af22ee9d8e2028f1673b86621b59d0573bddc61119ced4e9c00e1f68f861028fe2702a7f62da8b661c3865219b9d8e7578762ac48532a589e5a7469ca273193a66d45d1b1589bf9702c00e1f68f861028fe272a9d1a6be843e1149c0a71d5d1b3e187da6ef8bda2f8814614d9d1a93fc66e2055c0b74a866e7464fe370b8fe27029be232a842610a870e02e9bca11d9ad9702c47a11f9bca6b690eb1c39e5d3f8c0c6947842232a870e714847a70e47dfac7aab66c8440b3e1800e93f8fe2ab890eaac2840a702a51e32a8cae39c823eac987de60a856aab06b276c5847e780440bac99cfe102854a60a6b271f7855a60a6b1f11f847676b5c0b2da8b661d79ca27029cc5ac2d0ea3f8800eab1aaf30518be2763a7f5750dd362da8b6673c875e702c72a700d90a004c01270050eb3e18fe2ab89d362ed9d421f8982a43a9c0a73c50eb3e1800e76390ea6fc9d55ab8cf860038bba1f2980a127aac62f89d8eaaee7f672a9afa10f9c759fde7f610d844a6ba67f76bc84627194fe33e187da0038fe2602a7f67639e319fdd80a2ee87ce3e187da6ef800e1a89bb676384366ec64ff1f68bb62eea4fd3f8dbbe6f587de9fd982a1568fe2ac19bb59fddbd66ee854e60a4f871f68f862ee8bb6182a4ff0779ba93e1c7da3c3800e2ed8bba3768f866ff86020779bd26fb8f1a6fa852a1459bb26ee858215e9bd66ed88026f2846e11aa7f69425bff2ec9bfe66f9e4b3d39aad6ffcbb23d29bfd3e1d88e2ec8f4662047db1f6a4fe3d88f85577cbb62ee93c257781b26174f8793f8f867929dce1f68b6a2d9aae21d7aaba182982a3d2988daaecbb62ee93b21da95d6605d81606c93b593fcf867929dce1f68bb6ab89cfe16185767829cc693faab9ab8eae27736aef3428d65ab8c516aaecf1a7815e4b1f68f862ed9e4a165857e1e486063769df674585163c69e511e4cbbaaae962600487925cd95fdaaecbb61e681ba6695e4b1f68f862ee9e4a5cd8f6257a98021e59829792dc023d89829700d8122ee878e57a4f6318095d11f6cf8612e8b6a2d99e4a1d7aaba7009d3674c9cf2783872a049903212387da3d85c033e19e4aaae8b6a2d9875e7009e0e40c87da2029829783cbba57aab1e6005c033e1800e7739c02731844610d9d9e722866e7835c033e19e4a73f9dce00384baab89e0a402900e40d9c02783cf1678364b325ba4b1700eaee78c9c8a19c865a11984627009d6e942826e1cb868e18a6aef2bb8af219b86621b4aab1ab8ddce0038bb62bb8af26fca4fe32b9e061098f1e783866eab86abbaae85661549cfdaaedd3615f9cf1aadc47a11f9b09aacdd36767844611d847a9afe50a7315e4b3e181aa0039d8e6fc8fe26fe5d773d398816fecbb26208f3e62550331c3903274d9d321f898295cdcb6a2d9a6bd40cd82a1fb84093e1c00e2ee8f861f387ca602868e1c8863a5cd86a27639d76ac09e4a97d903272a9ce61fe856e60a503340c855e455c7fa60a503302b9d227559d1a1648c9a19c841a6fe8ff240c915597ddc8674c84367305e4b3e1980a5cd8b6a145851275786720e15d77409851672ca5f61109e4a77957373e197366029d8e75d6a87aa1848211a9c91aa1db2211b9ae9a8ec07e0425d77602800e78c85162ee87ce1f2863a2bc8aee1b5a5f611b846a95d5bff3d199b55cdcbba3e187ce1f2863a1c8868e60284ba7599d7619e9bfe146850e4559b6a74a903e04781f2018973575ddd9a0039d7678c851e19daa3975dc51675d6a3b7718f1e76d662732a974d95ddae67879c5178ceab678ca57674a843a11aaa3978ceab6aa19c753e1c00e3e1a62678c859aaada576aa1dc7e11184767199e1e6ba657710d845e1189cba7879b0978ce6263e18f0e003a57678c9c3a706800e10e846aa8e8602707a7f71ad867a19f8c726b980ba01f842a9fd8101a8eeab672a9e1e6be5e330039d7697d9e321809d4274c5e337578f0e10e846a72c86b619e9e3202e807e10a81022fda7f730382ba3af5e3378c9b1198bc0ba10a657770e9c1a11b843a11aa57575ddd7676666273e1800e200870e97b9c2d97ddc863c69c9997bdc1a10d8466118a577707a50b109842232a80ba6c85e5f02e8421796ddf63c59e5d3e1cb6a2d98bba7638f8674fc70e1949d071d887d13e1cf867105adf1119cc13e1dd8e3e187d6796852a14c9ade74f9cf27559b5e1988586748872e9425adf3c59d8e6b79dbe6da9cf6771856e94286621cb9d656b7dd8e2da81aa2d881560fd800e12e844611d847a97b9d067399b52acd9ade38281f295d5d0702e9d0597bdad66cb9af607c856e382900a95de56e17d5d070f38b6a108842a3048caa0139d0619d82f1796cf1a7165d8f003851e1439d8e72c9d5e19b9e267509d7611d847a78c80ba10a8caa792cf1a78f5e33)) (q (ReplayFast.packedGroup 6 0x1f69b3660287922bc8aee1f79c061b5ab060f58bba1f284a212787221a3840a00384ba78c867a19f9c7a72785167269b026ca8c1232a841eaa19c9201f918e013913609a902e18a5b2b10a974e02e8c66aa15b033ab9b5139ec7922bc8aee1f787da6cd980a70186d60f58bba1f284a212787221a3800e12e83de11b846a78c867a19f85161449b76aa19b2a6c09ad632a8c6631480665d383f239e9bd96ddc0ba01f842a3048caa0139e3e6e49d8209a8c52019862a99983f16cdc7921f787da0038aee2bc97366dd86da0049d9e722846e11a9af37809e1e6c547931f787da102800e12e8b6a2d98bba1f39b366dd9b8200487221d785161449bba1f8982a1dd87924168fde6bc9c7e76d9b6a31480660fc5af36bc9bb2028aac66ba84527195af310e846e11aa50a6ed80a26bc5bbb7669c8610e846e11aa50a7305b837679c8a10e846e11aa6bd6dddb361f787da10284ba2da8b66143852614a875e0049dce7679cfe1fd8aee2b38aea2bc9b760489e063439dce6e09d6e1cb877695584996cdc7de1f6800e2da8b6674c9e3274d9d4214680126cd87591f7c7da70b840a2ed8b661f78dda3908f2e6d4d9ca17a9ac96c7c01271147df71787de182840a71899ca6c79b2f71087e27115b1f2ee8bb607787ce1a89baa707993b1649899577dc1e706843e6b947df1f7993a10284ba2da8b662ba8aee2bc8ace5778f2e3ca851614b865a1d780127739b7673f9d6e0488d126b6c72e126a5561de55df1f7840a577593b1028b6660285163cb95df2ed989a5778dae69f55df2ec906366f90136aa8f5a6af47df00386221028b662d88bba1f787ce60286a214385161449ce67279e526e78f2e10f9b2e0949e362588e1e2459a451f7cb6a2d99e0a004875a1d786561448385004cbba0049c02065c19660a47db2ed87de1f68606ad547db1f787da1c3840a0038bb67558dda3e19caa71898ee10198993e1ccae10947df1f687de70b4f63625988e3d4988135ac18e0e047df2ed8bba18088020779baa574859671147db102800e2ed87da1f79bd274c86021818dda77d8d6a73e85865744d6b2ed8dda77d9d9a12e850e14585127218d6a10e9cc11f7c7da1f5840a00384ba1f78f626ef9e3274a8f86755906275284826be80ba108901273c851e754918e450905e1df50633d88f86755800e78c87da6ef87de1f5840a12e8caa109842a02e9afa404aaca047805607b877e0588f8a4185013402901241787761ca872e74d86b67484f873d887da6ef87de1028bb62ee8ddaac18cae73c8426aba9c6220286b6748872e64e980e06e960d3d8c7de0f487da102800e2ed8b6a2d886021818dda3e18f625779dbe72783f61499ada0559e421209b2e02e842210a8102304804e0a882f16b6ccaa0fe8cf1577c7da6ea800e10287de1808f8657493a71619c253d8c00e1028f862ed860637686020f78e923f893a6577846e3d89d09577dcf676b858637e95dd4e9c00e2ed86063768fe232a842a02e93a611a8f6273d53a76bd8f631618f613f8cfe276f4f872ed8606376860212e850e14585123e19dbe7278fe311b846a7909e1e6cb4f877068d6b2ed8bb23e19db66da8d0a31480660fc8fea3dc8d6a24289162949da53e1cbb62ec846e11a8f8602e842a32a9b9278f80663428c520fc8fea3dc8d6a24289162949e293e1cbb62ec9ad66ca80663428c520fc8fea3dc8d6a24289162949b1d3a4dbca6ec846e11a9be27879ad91f7c7da205800e2ed860637687de18095d26ea47df1f78be26fb9ce615d9d152f8cbe2164857a6ee4be36ed858672847df12e850e14585121f78be27199ce26d48a473148d0a0198a460fc4be31649bca10e9bb11f7dce676f843a72747db2ed8bba077860270b440b3e19c2e2ed87de1028dda3e187da0038e923f893a66ff9bfa7469cee9fd8bda2f8814614d5d1b74684461589dbd746dce672e855611d9ca26bc9d070518be1702dc1e1119c396ffd3a600387da3e18e923f89bb611184366f29cee6ec53a700387da3e187de3a48fe22ed840a3768b6a2d990326ff93a66eda0c211184367839bca6ec86521d65bff2ed8dda7319d1a78253a700387da3e187de3a48fe22ed840a3769d063a4800e1f68f863f890322da8b66783aaf21d750332bb8af2abf4e931f7840a6ff47df3e187da0039bd274c9ade4e9aae27738e921f790316b7dd327899ade76653a73e19d321f69bd2003870e3a49cee97d902703184213a4c00e2da8b6677387de783875a1d7849e194aac62f8a7f51f7c55a1539cc2ab19cf9102cf861f6800e2da8b661028fe270287de6ed844610d9bca6ec870e1949cee6f5875a1569e0d1f7dc0a00387da3e1840a3f88b6a2d993a64098e921f7870e1949cee1d6ab26783855a6bc847e7365cef194870e2da8b662ee87d276387613a4c00e40983fa0fd8bba2ed81de2f68be202c823e051853e3619cee205464b2d98aee2eea85a3a4864a1f45cef2ba8ace1c6866e19a810e9b3a5a2) (ReplayFast.packedGroup 6 0x2f89cf63f89d0a3b997e93f8ccaa5f2842a5a59c6e02e846a6bd4aeb74585767398aea5f29c9e3f896955f2ccaa31ba55200684292baddbe2ed8bba7908ee65f281ba57247772ed8ddaac88e4e39296962ba877615d9cf61159d092badbca04b8e791ddcb663cb8aea2b3a526235993a7389cb27358776733593b2ed99395cdc00e2f78bb673f9736722979a16185767829cc664eccae10a8de20069bbd5cdc00e0f7979a003855a5ea8bb616185767829cc63768cae3928de25a5910e3e1870e39e4bdf0039b3e2f7aaa634aab2212a84ae5cd802e007813aa8d993a7229dce6f59e0a6de84fe5e685921089cc564edb3e71f800e2f78d2a12b801ea8d813a6ca4bdf2d98f2e64e9b3a2f79bd26ec85961629df6ac19cc12f7db3a64e8bde6fa9bb6165858a794ab067385bb72d98f2e6ecdbfa6264bdf6ce9b3e64e9c7e2d98f2e003850a1408bde3c698996cedb3e64e9c7e0038bb62ee814698a81e67168bfa006a5522914bdf2f79bb26cea53e36a9bb61639bed2f7c5961629c6636a8bdd719dc9e94f9ce564ecb663cb9b3e0039dce7818f1a5fb9c661408daa7169c8a7829bd694f993a7315c9334da62971fc00e5e6800e2ee95ce00387a61ea97a65cd979d719db7a7199dcd71ecbba783956257f5c671429e056fdc4a612a801e6ef5b9b2ed8bba06b965306d96516cfdb3e6fd4a472919b726d285026e65c630f58c7a34aa4b5716cbb62eeab196cfc00e04ea94e36a855a6cf88025ea8616184824e3989b827165b3f04ea94e2d98f2e00384ae3068bfa0f5a61e1ce8ace0ff8ebea06a5520f5800e2d9813a987a94e12b873a3cb8bfa306867aa07867d156c55a6cf5c5f04ea94d716dc4271685027065b8b0f683d61d85b2f6cb9cfa1359ded6cbc4ce1409d11350cd4230c5afb70b9c421399c19577c0ae95f51530f09151156dafa1569b8a6fd800e6cb82465775bf36c49c8610f9cc16cbdb8a1f5800e18455df7079ae6577845a6e09c51156dafa6fd9b8a00387d66cb86120919bf22da9c1a6b984727148caa10986a29588559702c63a1f35c07091a9211f6c0ba04047931e49c2d16cc7da16c5c0330284ad6ffcb6a2d98bba6c887596fcdb2e6fd800e2da8b66023865295487622fea9296f8c3d612c8c1e0135b2f2ee87d61f29b2d6f6ddee74c84ee7215bcb6f29bda724843a7365bdb115846e7195bcb72e9dae1109c7d6f1c08ea8d5bbf2fea5516eec13a1295b8331b9b77023a5516cdcf5a6575b2b6d09c1a13f9c416c8c6a21f35b1f1a89b1732a84256c2ce8218d5b036c09b5e6dc84e66d25b036c09c7613c9c856c0c4ea13f9d316becbb26bcd77a3d6978d6bac34e9ea5adf2c9a26d68acc6e455c0829544a47291850613f9ded39eea8671f9b0a11c9dad2d8cc0a3674a47721850a72647df131aa991f6c7da6c8846272447db1198a451e4dc1a10d8466707840a71447772ed8b622ec89a2243895a68a9a3a26d99dd192c64a1dd9c7611a9af91ddc4761179ae9192dd2a71f84626c245eb233810916cdc766be8472752455b2ec85ea6d48f4e6ad44a34da878e4f7449f1279d2a71d843a72a449f1279c661179cb9127c44610d9c7d102ccaa0fec0ba10c43f7343849509acc520fc400f0038b6a2d9840a1e4859a1f6826a0fd85ae16c83fa194866e1288f8610984221278caa03180baac9a9623ca8762146851e0958e6651844a31f683fa19b83f609a840a0038b663ca98ee1019c1d0fec3f609a8792166800e0feaab215a855a153849e72e9ce6728847aac09cd9127c56a3e1aac10fec26a2ee87ce1e4859a20543f709a87da1028b6a2d983f6a5883fa19887621478f2e62643fb10283f90fdc00e10287921f6826a0fd859a2da8b66aac9e0e626875a1d786621478f310fdc66e0fe426b003879209a870e0fd9c3a11e847695d43fb2d98f2a62643f7003879209a870e702426b003879209a859a39e9bc66b7426b39e87de1a387da0fe83f60f38792166840a00384ba2ee9ade45587ca6029c061c8849e1288776416903609a841e5d3864a3ab99c909ac42a3048caa013826a18a9d6611e9d81455caee2bc97361b480121909d9e11e84767809b16443a62539ec7de1f68b6a2d986521a8875a6c747df1f78aee2bc86da1b59c0660247df1f6840a2d98aee2bc865219b86de602851e3cc9b511f6c792166800e78c9bf21f6a5f61f7870e39e8436740915539ec00e1e4859a78c87de1c387da9fda5f66fc9ce6455856e1559bb67419ca11f7c00e97b87911f6c7da109842232a80ba1f79c92291c47e6ba47df119846294247db1669e321c386a25cd801272284661189af11e4c4ba2bb8af21f687de1e49b366029c061b5ab0639e9d9a74a9dbe14385161449c7e76d8a466da4e7b1f69b3660287922bc8aee1f79c061b5ab060f58bba1f284a2127872210284ba2da8e7a0fd83fa143851a1479d227559d526c0974eabd86496c0c68e3048caa107804e752826a463862a40d913d39ece7a)))) (q (q (q (ReplayFast.packedGroup 6 0x3068d957c3c13a0695dbf94d9dbd7bfcc723af5ef75dd9e5ba519cb1794cd46a395e431818e6d78dcb7e0df5e331e99ae978ad8c203993d5789c3560bc5d1b746a3b109ec35292883b204c8279783e4de1dd88dd782c2b29c25e072d1807a20186da0919e0302e8109773c99626788662965dc74e280e65c85dbf9518aa976dcf2e14ba70576bc3ce19e5da72739409739cb3a7395d9f936a7c5766c35e35a5d8fa339d3621458af3308cc64dd47971e5878e62b47871e1961125ecdae25e5d83006801e0745d6f17085ce5a55d6723c81b20e4a87625d5d5717785d25a55d531e382d26ba875699c4aa72cc8aa5752e2ba71fa36d750e3ba91d84ce8be5d3f0669d370af838974ae0f282d84ce8335d230d6817e0e05d1b8df8ee28ee418b2088a6a2c0417b05e818a0135d179988c622d85d134e98b3aa009ce5742c6460a25d072fe8c0a33e428b0b78289740c3da0f486d573fe13a90a8a8290f47871e3878573dc0b201e8109227c9e227689ae50c463f18f889d73bc9d23309ca93a2c68a19e8e8a1935ce70ada6cd738e8c2a1a8389736c37e0a9a6520e05cd70d79ccf0b1837d282cb3e2828bd5731cb3257fc2c69b34a8b2e58a8909ec2f609e804d528ccc633094a11e1c78657f574f0f4974d72ec3d29895cb32cba76972acb0e9a65ca32c3a7b1727d9ceaa35c9b270aa91722cb8aa2d5c7f12fa82971ec88aa5b5c770b6a9051e4cc7e1e45c6f327a909719cb2ea6843eb05184a50efc3be0fa51931459191716c2e29ba5c4b2cc8aa1711cefe9c34903266899621d8901709ca6697a498b2e1814a2625c1f23ca5696fec68a19e8e8a3af510b2778932442a90d6bec81e0b18aa154be416811891a90352db063853d4a0d2da0e08b8254b838a0b1a4e66fea7466fb881e2098c1e3098c2e3048c026be8f2e367895e268928154be7463078c026bea9963678f2d4b6d2da2f4824e205528345892814b6e7466d29b92064815a6fb881e2098c1e3098c2e2088c123008816091824ea90aa26237952e4b491624b992b24bc92da4c25bfb9d1aa0a3bf9b4a3cb5bef0aca72d6fac602a62525349092524b38d564c35bdb20788260648a322575bd70cb88154b1e45291d891a81952470568389490d2423538d5a49152434b18d524905bcb20788269eb5bb72cc8a9d6ecc81e2088c123008b3e28e8cf2235539b4e69ef611684728a15bab28b895d6e7cf0a2e15b930b18eb6a305b7b2ed97954b6e26e4b65b6b922a3ea37da48d6d4cdd22675b4b3078c0292a5b432058e5a2f45b3f0638d826cec3826cbcb823cb5b2b4c48dae49c539b7e9a35210fa2f5499ca3e4e6515b7bf9266456a27e1189f0d6bec6022055af7038a6816b9ca324ec5ad72e0837d0f7c3dea878502a91593b1d08b85602c9d6a3957cba9e85395e5c82629a90315cdcefe2e155d328093b32078826a5253a72ceaa614e8c3522e1510b42a91094e6c81e20880fe2d188d949ad2a63d6931d499defe7d1a2b610fa315458cc323a4931e30c50333bf835e2e14fe371787613a4cf524c14e7b13b84d6141a3c68dda0462bbc13a4584a9b2858bd11e4ca9a216464b192979606b93a1192c1ba06c939916cc66a0df449f003849e5a580126be449f00485b2156849e1c38792aae45b30048aee16c8caa156864a2f7c70e1094aef02e855a2bb870e1084aef0049e312bac01a00b81a5217dbda21784e61409d51217dc7613d9c991ddc09231d885d156c012003855a5ea87766c08aea74c9c76133850273c9c5e7544aeb004800e15697aa1dd9b022ba9c8613084f671b9c5e7264aeb004800e15697aa1dd9b0213984be6f69c5e73e47770038aea9548c7a1dd4aeb0238096ab447772d98f2e3209d5e6d446d35c196fe3a69709190c8c225740a31c6a74d004c00e1dd8b6a2d98bde1e0875e0048fe21c3903202883d22bb8af21b4864271fab2a2ba8e9239e9cf671b846a6cb846e6bd9d0a4438c629894e7b2da8b661e0875eaca857e39e80ba10a8caa49984ce1ca84da4ec82466d252677669de611b9c8539ece7a1339b1211a9d9939edc861ca98112bac7762da8b662f787821d7ab2a00380123f8870e40c80a22bb8af21b49c7e64e97ca1989c4a2baa55231e8f3275798992bac08e0208aea39e92661209d9a1369b69499dad61369b1139edb921369de52badaf6742848273d40a3028ab2a2baa51e3fb8bf69548e793f8cbba7839c7a55887a662b4aeb2ed8bba006801e07947772f79c261dd8aea3f89c5a6ea4fe33f89b421369c413f8c00e6ea9c3a0289ae65a584821149c523fb9c1d2badc462f7880260247771dd8bde0038aea49993a63f852672ba87762f7800e2ed8b66376ab226cb8f2e4999cfa73f9d123c6980a6e6860e51c526715d92661379cc264e9c85499eb22738993a7264fe37459df613684ce1379b9e7279bc67944aeb2ec8f621568ae92f8d26649a8c312bad5d218398291ddcbde156800e5ea9736200979a06a87762ba8586) (ReplayFast.packedGroup 6 0xaf6c2b2a6f6bd70d49ccdaf4cd3a12c6bcf0d78fe2a826bcb2ee8352a47675f1c5a75daf1cb820d5a6fdae0c352939a88e0ea4877263899621d81d1058c0620586a7f852a14e11ea15d0ecc3520ec5ffb7feaa7e13984ea8176a7f7fea03e13faa7d7fec50214184ee80b5fe77feab827f9850aa9f6b8313dab817fee2ba7fe84f28b76bc3af08466117a20daf0e1da11ba1c5aefcd3a12a6bbb0d48d69aede9063cb6bb342c81e2a2c6427909954dac6c9eaac66baf2778fc671d6bab3b086f61b3439b43f8399ac2c89620e6973137914da56c73a377670b038a70934fcd3e12b691ba468681a44e6e69a9685f0d78182068a9592afd5d2a17439f64f878e669439b0e7839a2afab09a2ad0b2078a8a997fc5daa4465fb6718f4e6b247973d195851e1c7961e1657f2c2a9712a2cb0e2a25cf708b9cf52a4cd3e95f49bb1ad873a97ea5fe12d48832ca888122ac9ee22a42c326e8a910aac2c20aa655b26fa559433cb0e43367bb269a7b9624cf466246ba73d19961a85cb1a27a81b2a856ba3a418f29ae7c1b261a6b9b06c81ae6186b9732ba66da85c862a856b933618965ae3c9c6ad86b8b3618a222586b870d7aa81ae0c4fa7fb53834e080e65c66b7f4e380e65c96b7b6728f4666f6b775178f4651a6b736b28f466b06b6f2e48b8a6a76b6b038ab69acfcb0aacf6b6b1bc8321ad9c03a01188220748991ad8d0b207881b29f5c39e0e68ac29f56b5b0b4839da0cc092a0c6b4f33aab4d9adc82e9ad6b57023a9a10d0cb46a778341ad4c7a66276b4f3398c31ad2cd92150691f29aa91dad1c5ce088691ba468679acfce96a5c639f91da39e132a3e5acdcd7e288895976bc3da76b6b333648f313e9cfa641f6b2f23d8a022586b2b17385da5a56b2706e943dac8c11233f9159ac7d07644968ab06ca8a9a40c1fa8375e270a99e25a2ae8aa2b0897d450c34ea4049fb23d8d920688f2e3cd896227e9141ac6c0e6089685f35f88f6280a4c6aa2a6aaa17a7a1a85cfd207890be43faa1625d6b132de896228891432e08b7a4508385ac1c9c62e38ba643f81e242cab05a2ecb8ea2e6b0b2d58ba5ac1c8f2a2cc1b2a2c690306ba901465c8724656b031c2970d82dceb60b1a70e3cd8b8282d6aff33988dd9bfcae60b9a6fdabdc8722c06af31cba1b1ab4c15aab46aeb31da5a16e2c35e6e26ae3135a1a1450c9661e4c09a1e4505f41791410dbd06a40042a30a8836dab4c25609981aa2688975882ce0e882678b1129385767dd9e74dc18674d67770f683d61d448a321889a622846cf0b687aa1b3413f0b687aa04f84069dd506f0c7906e9e243a31e983a1a4bc9ba21881baa4b6acb3028d99ab0c2b20e267ef2dfa7ee9366abb2df8381aadcc22366692f1e98daea4b43930b4a4be0e45d0b1c38815652c0b2013591f647994a64b5447511941220b94290dbc36e74253cb4f285b616e94614f2d3ca1799889aacc08e04e851a6ef84ad75bd49a089586761981b24f25d570688389170c5c275b9d564e26a9b04d8905aa4c0c60746a8f06ca0a125cc9a625c64df2e6a4ddaa1ea866758cce5ce6a873318cc25c4683727fa8369ff6a630d7a7e5a93c1a20e0648b28ba489a8dc82ea7668eb23ca8e9645d6de3319915a76cb122e58a85989d3a674482b698967df3b2a7dda1dc1b223ca875a68c51a7c3699312ea855a62ceb23ab8c31a5bca122f269473d98f819dec9d29de50af278815e42ba945a1dc39ea1da8e9a58cd3e241694f26ca4d1a52e442246a055a3ac9b225d682327588f2a3a6607208a60542bc2223e890ad24be82224b67e3078a7e1738d0a2738594b20b9949a51c9e20578d5624a66cf285a9d97cedf3a0d15c0b3188ced3aec2c63ae5bfb1a28c726fe52db1d89c0a1d74ebb3aea6cd25ec60a4b648af22b8cf90e8c9ae06e83a2a1d8979a48cdde95f835a2e1690b42f90d52d7d0be2d769072e08385a3eccb210c68db3008c1233c64b72fda4b5a2fcc123098ece06268b73098c1e2099b9da1acc023048ced6d4cc122088c1e2099b51a0ac7d2203680303a89d63339ca99fdcc063058cf12accbf62ac67c700681a59ecc1329ebc0b2074533f52b80ea4cf67ab03a9f999dac09ea2f675720ba2459cbcd2a12d670b03996dd9b8e85e21366bf00b835a9f1669b2fe8c0a33c66832338cfd99cea4e19f666704c81d1994cbfa2ff8f09989c0920e160b72aaa53682da8d9987ceca3b1a4a597dcc063088d9d97bc42210980ce32c65df22fa5de21565eb0dd8b8595fc15212d65772ffa9912d4cd2a12c49330f383d614d49272498b5224c656b65787a263765632b58ada1b565570389ec5942c8ba9b864df2c4a75592dcc0a36564ab1818815923ce863c2648b2858905914c0b2040642755c882e54f63532fe8c1a3af63173b098e18becc828bdc5266dd62b7909a2ca11c9f658a1c5127c3627f31f80929685fa77e99efd89bc2d2a3e5dbf19b9dbd833c52e36860c32b38b8582dcc7231d8aa97e9cbfe)) (q (ReplayFast.packedGroup 6 0x7a9868e0fe512b351aae2851829a21eacfe86a8c4eb40a1be12e9fc66e0a1b23b8a1a23c7808e13da1963aaa10e197a19a3a08e9e45a912a242890e355a1ae337824e12081a67a982b2a874eab6e0a1b201c8ea9b40c4ba320a5520239fc5980c0729806cffab8a146210c4ba949429bab8a14635184ba0a6a1b26e09fc50a6c29a7a9aae285184ba949a1aa3518896210867686f866a868a19e3c784823cd9729210c29a7a9aae285184ba949a1aa225805e2108d468439fc63aae52686a8c4e8bea1be2a0a60241f916a8688f1e3aa8ea63b88e828678652866429b0a6884386584f6868429bab8a14612e808235191563208c8686fa1aa7f18246b14811206983060ac890a843884201c8a820a66cdf02d832a0405b0b09b9b097f1ecde7f49fc61379fdd968e14685884de8546537024885694da5a1b3eecfaab8c502ab86cfb86d84ce88b665b395a659335cc923356cf7b3da14613fa1a1b3dc4da134a151b3cc66a0e26cef0e280969546ceb89588968926ce786c84da88a68c7899a8c68956cdfb37a1b6136a22db37c50a138a1a1886ecde8868ee68976cdf3b78eda8834fa73e9aca3b28acde13c84c68686cdf7f484c27f16ca33e9a1967f284da8726bdf3068da53e9ecd6b37aca2130abdd0a6cfa60a66ce321e8105b37ecd6865a146139a1a1b36cda23678efa04d6cd712e9bc6b34ecd2b35a1b6130a22db35c4f6132a1a1b34e19687784de8726ccf2a08072969654b3d69a3eb33942e61585b6a2099e23d59a4aa549a2e06da54a5d16ccf3d6acce68f67c306fa7c1b33e7023d59a49744dd1221467d742d8fca9f5684f85aa14a10f9ea90dee84e041807a0de497325c8a89b32c0e626f8219b31e8122c06ad321888f2ab4a4d1a42c86226f897d729dd267478692729685b74b8f1e756670f23ca90982dcef6a164aab3ad82c62aaa70e82d8f36255a905a44c2b29caaac29a9a9120cd8b820d58eb201e8f2e3a28532954497343290b225c6cc31768225450cb263a6a9553f1d1422778fc5b2fc4fa7df490734c8905b2ec2d21bfa4bdb2dccce7b16cb32b6a6a1b2bc9863766b0baae89651b2c3da0f486c9310cc42ac26cabb2a89d2269985db2ad83a26b982db29e3928cf857683b4cd7104aada3356ca3865a1ca133a149b27cd82a2748472118959ac4c9cea43660f068ab110b9c2e6a24480718e87ae983875219fa53e2016c9b9468d2a99184b1b25c03601081d9937cce29376a3b0b8a4ed608c0baa8e53ef4fb99ba16f9821ab2c35ea936a9b62185b651745cb3d09309170c5c25ea85ca5c085d64dc45cb17185ca4fa66ff7f281ee7aa653394c816d059c8960595807332940d5fdea9a2e14143050835207557f32fdaac91cdd80657587a25fd46971cd85721a597f10b7c2de9bf67132caa711738c28e3a59ce24235c7fb25a97e71fa359b25e2aa8b784ca8a45e070ba871a9d49e0aab08ad67816b7badea72592fc0e22c5a4be6ba6c930a3a9bdaf1caf2af143670d983a961fcf3a61f646f3b9a46db23c46a114a27591bcede91b6c8b20b90cd371cdc6a3568ab272a8a9b21c56236e6c8306f9d9db1fc36a0af827a0e06c7b1ec880dadecefea27a6da199abcda19c2be09e659328aa865350ca6a29b8b6e2dc8d4154acc569645403ade99b54cfd33e4e0d38203b80e2500533f4cf9529b1dcc6a2166c73243889220e514f950914db1bc4ba36765932a0a6029648ea9b1aca82980a5923a86c671a78425b18c0d210a6c5f2fe8dd127dcdf225b89f5969ce8209ba5a5a02cada1aba809b03cf123a76c0b869a21e1c987368686c07b03ac06b028f5266d61a71c9872e8696c5b3438499a02c42e10c80ce2c04bdf32a8bdd998ce5699862635ad96ae3cf96b92e8cba20fb47cfa0287cd894e2523818e1e89862538948dee8936c57298a851b14c02e0078109b13c32e0e26c4b872843685d6c475658f3e5666a475168f3e51c6a1f00b801e0405fe3a87aa4614284de7f86aef37daaedb10e3d28b484368cd6c3f37caaed0a4c26e0a46c3b2318cfd18cce8218c4c5b316806e0fb695f9cea7459c4c6eaa57427f2caa71103ec26609783820e280fa03d827d2f0cb8e2778bc1b0dc1a2939690b2a2a90a25d6c2fb0b8975028cafa2b480a1b0cc0b2a7e6c2f42d89234288ce224843630d883a9b0ac90a29d882e7639ebdb09deaa38b9ec5b08c2be06683850c4c3122a242b70ada725b07c86a2386c1b011802a0696c1701080260696c1331fa8994edc8fe26745df17785da178981d177d3c217793b5b03d9c66b08f5e6ad6c0b66fac073d58f5a6ab6bffaff8f523cf9781b00d67a3d19685affd77e3d19789afecf3a6546bf759a8f3a59c6bf35a1966e3d19679634d8d26366bef05184b5634cf3e3ce98d1afacf5259f6be75e3abc35de8f525e16a2fa8b8221a9febc2a9f67eb3cf8f3a6ab492320b8a8a9fa8921af8cc42454883a41d8ff1af7e15212fa1a17fec0b2041801e0765fe77fe9fe5) (ReplayFast.packedGroup 6 0x45c11625fa8825ed497f045a8a225f97ea2c98bce2f489a253497d65f38a1627f8a124eb97c25f980e620b8b963ce8cc273ba6b65fb9ce243355c3044ac2925fd5ce25f95c1573d15e045497f045897ea2888625fa8b264eb97d69c0a9965f997c23ce8cc20b088f220b8b965fb863e9a5828e3a58d46a30497f5fa897e572c0e62c982d2a218ee644b497f5fa897e42e90929b7969525fc86257381169a88ada93b81aa25d897e23c95ca5e68dae5f955cb045a67a5f055c722880daab455c35348bce04555632caa6f144bc1b226f88620b4a84609f512b077a09520acb2a039a88518fcb0e20b89a6218863d045d12aa45882a045a706570912e5e7a74655855c31a3a91620a8116a4455639d4a6a6ab09e0a0048aca2e0807a9aaa85554ae18611ba1410e6c1b2a85ab8e0e6539f0a3924520ae91644a912e045882a1a3a7465a594d25e686f210193ae0388c437ac9e5e85c482b5e7882a9ac95cd20ad7de310882a2aa97d520ad12e04594ce2e28b0a53488169d1979a54a8e965e981169d188162e28b0a93d9e322688fca338a57e2a1828e20a838a0df8b820d6a6aa3cba9665f08e5601e8fc627388de4e7552b0458f3635f8e565f0a21a5e88fc64ea54cf1eb880d310eb7a0e38116a0a43030178c41062c03a012830206254cbb239f05530c2b276b547b8c4a0d215da3594cbc82e9ee525b85084668615257118a14145be2fe8c4872e8c349b71a88f85192c2d609f43b70bda4ed09ec2d6ada411745b97de5fa811645b979e44ba91619296962c7827a5e683b6a5793ad0ede91644ba6ae5f08b8eaeb8eaa5739c5a534427b5e697a609e969633397b63b6916e49581165e7912e1928cbe10189b62ee925a4eb85ae4cb88020ed532f5e7912ea459696a0ba16a70a97c297b8b8e3aa8b46534525b1018cbe1838a3e39c8f8685e94ca86449b75e9827a5a58ed6045979e1b895ce0d3813d0edc3b685e464b45b912909ed16e44a925a45b97de5309256045979e51e96964cba6da3cd8f2a3c98d7a35f918a2dc8b662de8b823bda7a20e0837ea92827a20087d25e684061929b16394ab4eaa297a65ed97ce26da33a8c8872e8c1464b1928e3ea0591722b68afa2bfa5ee32e464b39c8f86861427b3ca8b820df83820228f3635ea7a22de8d7e5a5a99a204827a0698e5a395979a573802e04caa8a1018422192a0bd4cbd4c2045979e51e94ca20486729c9837ea6f8b825e68f2e558932d532c672531e726a6f87d1530d16ea45547b45b912d0edc4264098422304801a0ed5383283a8d54cbce5688e524f3198ebe3038cf945bd7ea045979e2f489a29a88b062b6a8822f3a8a25a58ec245ba70299ea95245c97b6333924e51e95c657082d603bac55493c1125a582da49394ca4e097c66b8a851493d24e4cb94c6530a885493ca6203ba852b0a97b945ce9be0afab8145bcbd2268a6a22c1a8822f3a8a25a5ac3a5eb916ea6589fe5f58a625ed8ec245c524b19c838945cd3ae53497ce03882d6a14516fa2096965eba8a276397d65eda7565f051330a3824a0e24fe320b9f993aac9de97c41171c381165ea91321c491729e48fe22aa97aa5a58bc653497d65e997b63aa80ee75495cd045c1161c494cd045d1321c397aa5a586e22aa97d22c5916e57282d23f897a21e3811692f8fce4ea8fb60c880ee5eca4fa45c4fe318e8efea27a6da19c8fe145bc70e5ea8306493924a5a5ac824eaab2a03891720d482fa5a5a4a293b837ea20916e1a886127fe866aa13516f9a8a9522f4a882b0e96920449ec544cd1321c397a945ae68e0c7515f2688bd1454c0e20e4c34e0e451335fa8f425fb512f5fa97e63d497dd3f8c35e3f8aa1144ad1725ea507f2e38ba53aacbc65ed94d29c093ae0398a760d4a592952ac2aa1083813a8cd1e3908d9d337c8760774cd35ae969a3d396ad2fac94e942429331aa899002c29200284deab88d4612ea5a2949a22123acb021aca8f918ccc921168cdaab6a5110a6c45a32488960178c4eaf89152355aadd0a4cd46ab8a5a27f1808e00284de132a1ca31384ba6e0a2fa88aa2360a6a11601c8632880865287b8e820a4887a3b6ac690a4ceda3a080722a08c4e23a8ea2225916e7ad8f6e09182920c1811118ce2362a08ee223a887a2259eb6091863123ac072313a60254aac6a4208d522fa912e334463388d8ee2042811202e9ce685d84565d8429b13784ca872a2fa88d84ba023a5522fd9b8288a866a197a20287b829a21e88967ad82460ac81110a6ce823b884de0a69eb618c8e12337845698ba17518cce823b88c4e4499132b03429b3b88c4e01784820a6883a3568d563a7a5b2337429b41f908245a912e3a78d52337400bab88d4612ea1460a6887ab3fa1aa002a19e7f1a1a213da1963aa866a843400b351aae2851829a21eacfe86a8c4eb40a1be12e9fc6868808e6e084f63c7a55286ca1962fd8ee23aaa10e197a19a3a08e9e457916e3fd902e42088ea859912a20e800a0178632))) (q (q (ReplayFast.packedGroup 6 0xe907e4b49ae635f81d6aa391cd41fc34eac1907e47390fe9f8a9992abe9a6181986e6cf8eee20492d247387822ab52673cf93253a4ce920e68c263009ae2a20a86a48292663af927a8975267a20926649ed27a3308cce48c527b4ac8cc64875267192839a6b883a6a20a86a482838e4b7804600ea25e4999282075a09e06c81ba467526788a8722196a73619ca1f66cb838a1cba64e86c520b2f4a88200a803a3a58eda0439ec64828f2a3cd8b820e089526d28a4d482cac63ce91f64ae80ee48f4ac74b98e9a4c3439b192a7320e683a60e392de3078046304803a0758dce47381b26caa0a52a7c1b282a439b0e9864a4b7839a2a787166fb91cd2a7ca9e2c7881e4e98baa4bb927a4738ec20b69bda499860e4b48ac64af4a9f2f3a73246b439b2f393060e98de620793a60d3864a4b78b1eac1839a1e0aa650e6d2de271838eae390fea43839a4b043a748483a62958a9e36bd4e64c94a9f295864a1c892de00a8c1e0118c12300a4e612d8de22a793b236ba99aaee860e0c68116122a552480930626a92d1480e38e8d984e68a64daf4ec802a011a966790ac192a7cc12307864a378872201184b6939a9be29592de207802a2098dae93b83b22b6831a2a7a966480ab36b068606205866a14e520300aa4e6011a9663cd8c1e1c884b6a6f8a56292986e19d91ff5ec81152a7e4e60568c1e1c8804612dabca3048c026f68a3eaee824e045848a33e8c2630b8c123008e663c88a9ea60859e48a92224899ade4874daf011803a08d81d9295c03a29543a700e83a64848a579a88bd22b697c10e9c3a64808f5248243a747f97e6192a6b20d48bba304803aa2f84320e98daea6fa736939866a3008c1233c881e00a803a3cd9b4a040a9de29596aa3008c1233c8c1e367852e456abc136bc7225f543a73048c0233c97e630983a66be8ebe88643a7192a6b22ee97e6a2f8dae0e9880d36bc64a4a08c1e3048dce4b783b20c691ce4c481b636ba0a55aacc2630b8c125aa57e71928722011803a2b6a4ee076abd60d48c2630097e63afa7364a057e70d4a7e63078c025f5abba3678f355f5c3522ee97b729aa8b549ae5525fb51ff192a7325ed464b47f864a49a8bc64c152eb93e881e00a882200e8b3e28d9e31483cf564c3464b19291ff4c4931e3d592a547ec81e2098c1e3008d966d29ba9192d2a679892be9c0a67a1928bce47e464b4b7864a483870647f89a64ba51ff46a912e47f52eb473886261a9211483c8624b291be48389a661a464b2ca92de5f9a6a22f4a8a22b689a293b81aa19292ca46f97d64ba464b218864a25d88f24b4464b1c190ba3ed91ce192927982dcd820455ffb3d09325798d2a67989fe33d69305798d26a4be5e3304088d9454cb2e1c29151759c0ee7e65cef03b9ec5739ce9a4a45bb771286766ed5ce30d3a92d6b8cb326be586f2078826068ab9161ac34e0b49d65618e6b2638585b887a1a687c58330d3a26d600c31a20457fb8f8872e8f057ef04583df0f79fe15edc2e25ed4aaf2e388f22718baa0d381b29f5ab062ab90e55fad09e432891e3c48a855f9c2fa5edc04600e97b54abd096228439b4b7804600e81ea27181b20e681d6a43a09a4ab8a224b9507f26a907d5f5c0e653657d3207882625657cf2ec835ea4757c72ec97955f0e4e693b8236a7e57bb304803a10a57b7076a4ed5ececfa96857af3098c2e3008c1e30491615e9cd0a3148d62948aaad5e8cd2a98a57639c2950d3c9ea2e2e94dc36698dae60a4dbfa91946d2f9cdbe2f98dc1103c40e97e9ab5103c40e6728f3e66d4a9f3c98a9e2078c315aacbd65aa8d8a3a4ce924c456ab9fa9ac63d49ab920ac2d220a54e73cf930549bd06a405516b30f8896980431b0c6988e45a98823d4989545ae88261198960c6988e49b93ce45a96aa6158bce53980e6b249ced5aad6aa2f394e55aac7b66008ec20c6988e330926e4f389ee45a8b0e29882d6039a85261a94e327f8bd145ae8a261c506f2c3916a2a2431b0c6a9520d4906d535c1f2798506f0c6906eb2c83a941bc31a45794e249b81aa0c68bce1b8a8a299e8bc61eda6a20df94d62c1828e615906e5a9d4964f3506f5d896a65fe983261696aa0b58cce41b56a761194da72a8cce5a9579f7a99eae1cb9eb55d8d83e61b98622c394d9538c31a99e926e9a88ada92a9171537c1329f1a9f9536c86220b88f2228a79625d54d753594da53894de2e588f2218ac2d525d76252580e65a7576303880ea53555c77b28f127b4431b0c691070b8a4ee0acaac21c69e0a9a28b4673d42bb0aea7590c6c31a438d762620431b620a9be0a3926e1ed98024f398965398b1e1be82d60c68fb23ed8ce24418bc2615abd635f9872acf8f352b1c9a62188a622e5882e43890de2b190a242290be571579b19ba78295443ff9df83fd5d8d8963cf98990f0c3c2326911d5a4dee6112a27549bd27249bac81573cf3a62354d39a88ada9ba50cf2e1893ea154b273aba0b525fc82e9b048071c38805) (ReplayFast.packedGroup 6 0xa249cd9948e98a9e88f29944cc4e01a883993dc14607656c75b182020849e795b1deaa07fa0891bac6ea52786ee52d46eb1ba96c61be97051bac6ea1bb96cd92fc52a94963c331184729274497344857a1254b632fd8b618dbcf2e103636708ca9f91a9c6a62c06323030a5c18c3eac29145c7b13281fa15483f695b85f1222dc7a2228b0a2c595791e5c79655e55db1e795d98c1e22e3c4a2358bfdf863c49f7d8b1ec0a87b629b11ca1515a1ebea5a16273008810989bc60a045623f15d85868d1621f14da1f39d8811586fc53a71f811578bdf3e116a3d96dedb7a06257d727f88f6a18a7d15f1d7c65f59e2d86ac8be96161a7302a51d85ec56e17c610f13e9de9833de3a7958ee276c60c3147811582fcdf6342891a35960ab3c48d61829dc821199de1791cf1e79160832db8a669da8faa22e89615f1c9125f1603f1a89025445db0a445848d802d00e40d9b097fec4524e15fe33c79b0d325c55632550874218f8e05c4cdbac78cd9790cf164bf5e336f18562112a5c9784c4461a496c576fca662b78aca23888e6253a769743cb760e15c6b021aae96fbcc461108c923365bdb2dd837d6f2c87a0445bc7158a78929acc9e29a5bab2b2a6a16d4c6a27975b4b2b2a93129aca6e29a8c62a3f5b2b14d8115375ce423478dd56bec0a607e80f16b9cb760e0569714d9695652c07a29a8a7204c99496b7dade72584de71a5adf14084ce74359d72b2a0c127dc1fe24389f564ecc9aad7836e36e586f130a05d619d86661ba00a137a02d61bc50a138a359619e03e8db84da8f757e75aa99995f5c91a78457cf2fdac5d5f1c91678649eb27a89f267557c32998b855ebc03a01181d15eacb0e9d057976b08f4a6b257375cd89e227694055cdd3fa27c99d15aae54a69455d33d09a51124cd1215e8491539c3be450a4494e1cd1215e938695c8495431c74664e49f74bb889294b90c627d54c3818a2e2141a4713b1cec698546971a5a3fa384a3fd4ecd86606bab254a5ce9aa8d52630399f99497ccc27b1519f467929649785be468519f467926216d91b1467c5ba179919d4c9ce56833530f393a9b52bfcafea0247371e18735499c9d249942c321882c1478c07647852ff315accd18fcb9618f51d32ca91d13aacb8e3aa52ef313ac71010c046010522701192250fdc4ca0fd52eb147a5c54b8c71a5304dc708ba7b123fc8fe37152df315a601488c82648852c36d481894afc5266e052bb14c9bc54aac152a584d3f0548d3d4a1dbca0625283574818949fc5b616997a949ee51e302a6291b2c6ca95e526b34da921499cb129ad50af17590ad39ec50239e510b2e391090b0cb0e0b04043010a6bd494cb96a4f5227010a539488eb66062521f2c8a771484c2c676f520b7f9854604551fb1fba5d10f8cc4601ba9f60f851e7048a531478cc5ea7283bd477c9d627b8d6546ac7c20c687d1466c0921dd8956a7fa8f1450cc5292743f715481260fd4e938b1845a89c4a9f26a9435295cc52aab4807a9a869637d8e0289546978778dea876464baf0977d0e6e23e87ea1b61a5a1890e3c7b2071a9e10dac64a4bf418b3a4931e0628a56499418b4c18bce2958c264c78c026b88ebe0e68bb20da838e30488063b3818a2cf8a9e9c09d9aa9891faa1a925249ea2552a7c36a0e3931e0e68c263048a563009ae23af835e2018ece2ec818a2cf8382056a7264b7802a011803a0418a9e242919a0698bd22938cfa10c9142181a4aa19a91592a7c03a0da838e01181d64c7839a3098c122958c026b88ebe2018ece2ec818a2cf8b069c9828e4b791aa99ea86aa67920a2a751ab46a91e24aa91d326fa8953a4d2a62959ffa4c74a570e68a563a491a7b2781153a4ce92295839a46984ba00a80469ab81a6a8251a7a5792a53a4c39a3bf97ce7f8931d295d3125eb97c60e6c39a4a1436b484839a3a4836a295927d0dace924c1acb20da507f3ce92950dad2120daa6ea4a9436b4c792120da907e7fe4e93484839a4a1931e3cf8bba3a4519b26c89a6469507f2ec882629a97353a4d7964c94b1f4a98f4e4c94aaf038acc10e6c39a4c7464b3a692e10e9e082821857a829439b19287224b78c263048c020e9839a3a48b1e2ab92ea6b8a67a9c08bd23af89a241f815ab06860692a88121b88cfa4508782466507f2f489a23098c026b88ebe4ba9c669c08c1200e91d2205838a19a8cfa1c395b610c907d474cbd200a8c1e0118c021818e5a12c9269466d19a47491de46991d70b4a4bd474c86233391d247d92ce61a91c5474ce9a897519b51291e606c9151450d21e4899222450923d41fc02a00e81061a1915a0a3921e474a8964664b1f1928e920e6872200a8c1e0118c123008aae4ba8bd212d8de22c78606396811695497b12c7cc123008fa60458cfa3608e652abd3063a4839a0e9838e19287224b78c1e011803a2c792662ab84b2045907e0799282475507f192872230780464b78aae12c800a41f528306e848a821507f192838e4b78046)) (q (ReplayFast.packedGroup 6 0x1f585aa177581712e81a5575c07a914462712e862534ecd3aafb49d372699e62749a21520c9d2507547765798de1e798814f9d3e652080ea51d55a306b94954f9c0e256853574d5981606b81ba4f953574d5961a06d95d56aad646599882e58d4a9334a8a9299184b568edd2212d57db9a9a732ab09e0a2e0807aa154baf23c8bad14ec53a5f297bf2a4a5b9353cd4e6aaa74268e4d4fa4797da35397bd847cd523569a490e6c00a0e650e7002a11d42dd8fe6408e9a6414baf2eb90e63f290b6a2c5b9f3778d360539b9da4cc00a88b692f13aa1514ebe22e4eba151a48e2c2141a415a47cd523569a35a45cbfeaf769132549b2da43e2e281884d28e6690b16f85ae5db68ff06bab9da3cccca7b168ef88c857a86868d398b82599f8ccfa39a5b5f9f89455071c18a0719b5e4b068c37cf81ee83468bf34480aa326857aa2dc412a25c36e36d54f73b8a3d953cd4f220b94f5a24ccfe8f6660f16d96b1794ce9679450030f0900142fd0be3f453ef03980ea52f4d87361a60d3f1cb8e3f145bb16e93eda21cc9ab2149038a289011bbc7d61bb49f701789f54c3c2424c364b337fa4b12bfcae62bf540301494018f0c05a8f06513246a5114bbc05e4bb522700b92252fac0922fa49232e58921a1ac17eb3668639ddac7da13c87ab0a42df2bc82dda12cefeaf3586b26c986992cc58692c66ff1e3acb97ebccc68af54d77eba6fe07e94d564ee606239564f25b859264e50bf42fa815578eb9a57881b65934647191a78d9e1e8169e1acc9a11cbb63b2aaf5a05c8f2a056677685a67669366bf20888269af683b906a376161a0dda0bc0e27ac6817269a839a02d0b2a3a67e317697759f5c0e21bf83215f7d95e620848a5f767d33618115536cb0e26994d99f1cbaaa3467bb3519b2d23fca0e23faa8aa62670f21889a69c353af1419fd1168eb2a4eb85a24f367b3915a2d6110a3394edd3b62935e4b2c08cb2b1853ab15089662588a1e3ea501310e9779014c0527929011174c5d217993a916ec5baaa65ca321889a67284f4f3d394515ade7b216d85da5ad67b34f185aa4e345bb16e85e64f1623727fa7d140ed03a12b6117845a2222a0a2359e5c55e85d52df888a1164b7a2359b4e0d29b4a3599e4c53e045678b85aa1da1169ea95f8d7e285d67839e0a201752c53a75267831ffa1c99dcea7a86f41cfa3b81ce013422703989be089675b3d0956d9d5e76608665fb97e9a8d426c4368b54fc33f090999d0cd56045670b3e78229773ddce29466f32de8f2920ac9ee2ca80e606c882a37e89ee218a90a42e90c24248fa22298e2e089658739d895a96189619b7c48a86d66c3081a1c59afc99e0626603253854597ed9b23d69aa195cc52e18655cb26f95c98afe5725e262b38aca2be8b6850a7fd62bf140850681662b381ca2f213fa4657c0c4427c060674aa90c55a5e7625a551973729195810e37615da0dd800d70e5e48f4e5de531b6208f5a62553034c08f5a4c65cf373ca00213984ea8196003810a3e573ce2e68af84f280052034809cf2133a60173ce2b28b5497b73ca5fa36089799a2d026797825597ee68a97e808e9f2a5519a2dcf2183a68a87c66b78e6856e8315fbb7ee9e6a0c3a0299a3cefe1d85b5f2099b5d9a2e7ca8d8dd3695460378f4a036136a3618acd202130a2b1980e38e12fa3d597ec60e73c81168ae8116980860e73ca5f9980c60e73ca601985e2ba97ea60313384e686565fb85284c285162bb854a1a212fa1c98a2c822209898e0625d4b0459c7f71f9d4a8a284c213da2a18a2e2ba137a289752dc7ea5f850275258676198115808e02297ea02a13da04997ec50a13ca3c9808e3c681184fa905560b04ea64e57cebd23cb55db95a95f2576960973cdb3ea57a02273c65f304e84b197bc98e7248d3e26465c771a88d5808db3e35b9c5e804c4ae05383815eacb965ea5cfb4629cf3aef8f2d2e8cc5e2e85b7339b8c9e39d5b5f208a5c60625b572deaa8a9e8586f61b9d326d784da73c586f61b9cfa13c9b5561bc4c61309b71619d866804a022131986d808e0128e584f2808601313d84fa132a011975ce763998bf62fe8a1a37865d3157a301972ca3e04365c72868991970c00a8844927274882e24961b7002a1b596cd9d69a865a31719ea9964e96a5a24ca73298cf9961c092b1d525323c9251893e256892888e893657f2fda84954ae57e54aa17195fe57e883843a857657f110845685357e35f884421169e9d95ee2027ad848288a4c4303886f2310525f95e860218197864e58bcea2094be497978d568c0e6568657b181abe5497c11233f925d95cd782330972995bea4e94ecb82a6e6383303a5d58b1c35e3bf8382144875d771d38a4de8d4e4e4585b616938a2769379616c9f227797395b5d85ab02a2c61caa19952cddc652c55ef5b596bd497d72e039925d1e1c71a04447371e1873657b879e1ea960157beb5257b46ef1ba86ee94e637b8e08eda8de653b1bf86e653e5cdb0d4a812) (ReplayFast.packedGroup 6 0x1a580b2482813a3dea7ad1a5c0527df80b248285ea39940f3014869603c4db7326856202a40f386fa7fa0f5920a2958fe60668db603ca3367c188be744a87936dcc52342a1be0f5920a29584ba04e83be3f58fea43c8f723588db67309f069eb835216e85393f9d20a04eaac6aa480c63dec1da26083520f5853a0dfa9f2431919ea194a576529b0d16ee9f216e46979fe8052399869629540ab34280aa3f54a574828bea066a1be04e83d62959f728cda7ae23380b2158a87a49c829ea6f4a5734284ba0ef8fd643c8a5636dcc9a1588db5295d20a7c188ce73d46973fb8e650fbc1a2045405301483ee242a2aa8f7a3e23428dee1a584ba74b9d323de4697314aaa229543ef0fb869672081162178f7b86f8857482813a0d14697045885e17ee1be482813a13b9dea0d143ef4618051029cc52abb4053014a1ca029a1510dbc87a21540a7045805b13ba22d014c052399920a12e80a6016a7fa06394660a4c212889405b01484ba0298e66016a2329fe80f315896b1029d20a8aaa3de8f8a3da1a58c525e98a563c48fea8f990f6703887a225ac128f4405b12e8052482805a88ca7fa029a2de83ca46685ea58a8f040a79fe8d0a029a2da82c8c8e15ba17a40680ab43c8db5029e7fa3148a563fa8fda43d901e85ea0ee6be9c0e21e8896b04a0e5016e2329fe84ba0148e66482a152016a4663118c8e8f08fea43d9c1299a887a225a476b04a449016e17648284ba5e98f0e08da1be04e80c60749c9a108a6b25c04053872920a0db80a60fb811602a8e6e9fe959e6f18ffe3de805a13b8d0a539a2d6593896a014a0b1016e45a8b7821201680f221e88920a4a449014dbc63fd901a1588116217920a86f84ee720a2d60849bba614acaa53785faa1ca4fa01443ef02a920a12e83ee8f5a2aa8f7a3e237c805a2958d0a3148c9a3f58fe63fa90f24208f7a3dc92eeb0fa3d20a4887a03c89b236c43ef02aa7fa0fba472917a2e2084805a2958fe64208f7a4bb80f2913887a0a443ef6f185623fc8ff63f6901a17c82128b58a5691640a7482836e036a1be0fba3d68aaa3de8f8a31202984ba49ea0d297889f68f440a7016a3d62958fe64208f7a4bba3d20a4887a3fba0d202981fe03c43ef482836e86f83ee045a0aa49e8ba29fe8e6e03682624e265e302482627c343ef9fe920a0db8e6e0fb8ba206393892e8c21207ea0e90fbd20a0db8e6e0fba1bd1b1c1ea07443ef9fe818e0fba33a08494650fbe28a04e83d632a80c697881d29ac8bd25ae94010dbe1ca0fb8bea1b1836e2e8559f91c84ee8b8436f9fe8bea1b1a1be0dba8b2045973aa7497810dbe1be08d813a379836e25a94dd2e8d59e83ca4728b7a44a0168ba1567c11613ba1510dbc11686f94e691c836e34184ad539c4ee8b88d0a0db46c712e94e638884ba1b194e791ca2de6f1805a98894e51b1c6c68b88d0a3269bc6158a8951b1c4ba01694e63f58ff66f1a2310fbe1be1b1959e04583ee8f7a3e237b973a356a8b25e043ef9fe959e045a0aa1b1a1be5ce83eea2ca2de356978182ae0aa89d559f1b184baa58959e12e8caaa4fa2aa8f7a3e237b97a63c4a65e8f9693f9fe8caa12e818e4e281fa82ca65e6be559f8c4a3428d18df6567691f21e8ced9fece22382a4715aee93a9e88f2d16ee50e16e46c786f86c6045a7fa8aaa2de8b8a27649ea0b215b96a2356a8b25ae67fb1b18116379a0aa87283ef045a1be49ea7fa2fa83ee04ea4ea6c59b1e6ee869e95743ef016811607e84ee905a47291287fe15b8c5e17e90223f783ed9fee0d213ba0f182ae31213ba3411b1cde612ea9621b1959f8c4a2768d0a34682e8a56962a1791b1c6c68aaa2e282c81fa15b818e4db46c712e8de601686c66c7959e30d8c66aab9afa3fa8fda3dc901ea47a0a9567db161ac8caa10a80ce9fe959e33e8a3e4e5559f07e959e74b88ad9fedbd26f388ad1b1cbeaa4f8c5e0ef8fea3dc86c63199afa9fea0ab8f7a3e28f98d0a82a5afb83ca95e3c4a0f91b1ccaa2faa93e0ef8fda40786c66bea96721e8cf96bec3be3f98f7a0169afa87246c732a842a0339b166f49bce834a0f647ea0e21b188ada58cfee85d67fb07ea7f9a57e0f65e9a0f1a4fc05a912a40e8f4a0e631487fea4f67fb0ef8fda4078c5e016a17a9fe87fe906693f07ea7f9a47e17a07ea43a1fba7f9a3dc07a091acdd96ecd369274cdb3368301927c512a4a516b02e85e9449c8ba95151233958c62a1a44133118c926fb91224498ff63f68412000a49d316cc5aa3d91692c0c6b22c048eb39788ce96e48b3b37810a22c88ca23a45eb01e824a17a51e324391e1276c9da27ac9de27a68b3a2796092a7ca9e508689b0f380c6978a887789804d0dbdbc60dba88585ec1fa85e5c0f37a9c0d9edcc7a14a915594cc50e7245da701aa53220e508701a84fa246908694449e7327a7b5276c9e62769da59d0ec4e04465bb0948a59059cc3a2468165279d42227993f9771cc76a265c9b6799dc616d85e65ac59e7))))) (q (q (q (ReplayFast.packedGroup 6 0x8dd43e30f98002023a9a29fe853a03c83e219b8f3615a8e661a593c203ca7fa07ea2fe62246977a2847e83b456b000808e0f983e219b853aa688c6e19aa5364848bde3cd856a17687ee5129cfe1a8871e2f385fe51a8f5a51545ff3d08f4d17ec1fa7ad45f383ca0e681ea0fa8368f124bf43e3023a9a214e80f29fe84126e085fa12e87d60f8a54240685f217d43e30f88476906a376402a0dd17cc5f27ad45fb9e0808ea68853a15a45f311da90117bca36103456b03c982914ee7fa15a866e80f8f363fb8e6614e881217b453b17687ee14e946117be7fa3fb8e66177d3ea16b85dd15acfee104c4127de8476904441311f847a7d643e7000808ea68a7fa0f98e6610480f25ac4413104866e80f8f365e0853a1fb88125c0453b90f8f1290d44134e288160fde60e5c043e7023a7fa6e0817e0f9a28a39ba89a4e282032e89e8a0809ec10f9db82023800e31ba9a20f38caa35083e66c58caa2bf86b222b43e7023a9a29fe83e63fb83bd0f9c08ea688fee03c87fe98243e37c99f7e0fd9e890efdf5a837a41671ea37503ce6b6155855283d40a78e49f7a9199c7a83b405b8f6846e8f14003872800201680a6854843603c9e1e82a40f311984ee91940a701680021a58462854405b48281160688116016a1529fe800286f920a119845e10d80a603ca0ba8cfa3268d0aa768cd83be39ba33a080890e06394210efc24a17a88ce02f81122f3832e0b2ca4a78d899d03ce1be48280029fe80a6117846601e80ba7878e6691aa0ee8299de690480aa915896e080818e042a4ce50d40ab02e807a09288b1029c45e119807a04e822e02c8102b128fee409aa9290486a20eb405b000805a8b884627e0405b000805201b8caa3fba7fa0168e6e029a2de8b59ee682c89f68b48c6a33c40a73fb84621179e8a7dd9f5a15b820225b9b1e7db87ee2f985ee17d406f01b9ee611fa2d901bc4661189f79016c002014a7fa482805a029806e8b79ee682c8d0a11f847607e856e8b6a2c22fa8caa6c7a2d28b38c4e1fb85f640790fa3588f12997a2e501bc05a00080521198462117806e7de40a70168002014a7fa4828e662fa8caa029a2de7b9a2d282c8d0a11d8c4e07e856e8b09b1e8b387ee17d901e43e8d623c38f128b98c6633e8a3e28d8dbd029ce6601680020148462117806f7d69b1e7a2856e7db87ee6c5870e60a405b000805286f920a04e8236aa49026031842a0be8c0a12d87ba2d340535a4846210d9f05000e1ca86f80020169c82014405b17e8001014c85e12e8855000d20a0fb8002016a151000e15288c805203c8ab2045920a06380a69fe83e2000a45a8d0a0f2326820257740033ff8d0a01b82caa9d8f7a02a914200085ba17c90224068f6643cab1636e896e82e42cb3428fe60b2a336593a0e501bcc523ffa33a83a8c9a02b80aa0ef9142910806ea9d85690f8c0a64828e6e9fea1be0f8a45a83c856e14e43e301e813a8a283d631483e2a9d8412295856e83b83e63238d0a3fa8fda3dc90f6407918e703a5be3d091de17f4a570f5813a8a2807a14e841116ec202824453b61493c226c89d6617a4ce60e441302ea45683a8c8e15b80aa450806e84f829e04043e378783e25ac856e83b8ff683943e3915a44283a8c8e0ef856e02a40a7482a1be0f58a5688c80b2482807a86f83d68a2a4da08b8e6e9fe80a614eaa7616e83e2919a342104887aa1ea626a3345bb158a1750f8cc52a9d8f7a08b80aa450800201b856a0f8985115ae4568cea13e335a4e23b6a46114ee22e3f982ca8cda44215883e32f490690b2c3be2438db68ce40a702c920a08b8e6e8a2a7fa86f813a3fb81da2f4896a5ac856a0b28db231783be0298fea916a46643d888e70442cb482a1be04e822eaa48bd201e83d602c804e0f882ca40aa42d0f8d20a86f813a08baa922f483d601e8fee02c804e9368bda045881688a8c8e0f889ba9e3a4e214e8f3616e90610f8c07a0eba866041a13a21e83e136cd02a91040a734283be3f58fea43c8f72029890e9158c8e36c4ab30149eb50b2c0c60f589ba1a8a78e10c82ca2ac506b4f089de61d502b616938aa4296b13fdc88e47840f3482a1be04e80f212e885e17e9c820d145fb21784ba17e483b317807620eab1e6fb40f348283ee03c4fe7029913644f8ff63f783be450a3360008562ac540f388c805248280f20929eb503cc05286f920a03c81167c3807a1a5dee613b9f7d03cc0f285445ef41a902903cc4ba9fe805248280f217b8e661a5a22e3ff8f7a02a8fe53ffc56215ba0b93f9c3be7ada22222fa8cea288a593decc8e326a33d1a5e1be48284ba17ba22e04e83d631484ba1a583be450806e5ac856e7a2a0e681e80ba22f881e0b2a8cd1a5cd0a3f58fea43c90f65ac856e83b8c8e704887a293896a36c45ef2fa85ee85d869683ca44aad7a6220ef46971588c9a2fa80aa0efa22117bcbea45a9f727a283be15b8fda40791fa17b9f6e1ff9b1e7d640f3014920a86f83d629580f277b9f7e) (ReplayFast.packedGroup 6 0xa7c835e17e85c233a9222ad38f0629b849e26285ba88945fb39182929c9832e7ad45c336f81120a49eb505cc13a06384ad01cc40e2f380721c78bc6482a8a286f8d3605c924e95f8e762848de10f9c5fa82441737898bc62f3a7020448bb204e83d62f48a12062aae605c86860af82fe013a6a22b28ad22b580d61b7a066abe417318e8ddd01cd20a103a8a286f813a34d807239d8a12241aae60f9813a1a2867e0dd82a6a56a6a22b58ada67586da05c43e795f8de105cc74e3a3864d01cce462f4405f9e5a091000c5c2000805e01c817293283e63cd8fea32087d90f9e4ca8f7a3e237b83e6a2445c305c807201780021708f3632083e21f6c08e068a551170c5c28f747c702087d905cc072017a3de8f88dee00081728f688ba2f383e6215a3c62058ee625a977d0f9cbce940a3e693f83e61f1896b3b999ba1bf958522ee3deb0185c221588151f1c66e8f145c38f88dee22c417301c805e8f7a3e237b800205c805e01c800231ba3e233c8caa8c49b82146a35a15ea3de8f88dee623453b0bf86d505ce02e692891a245a3d2449a3d501cc002399817201c8f4e3f540730008e6639b805e8f785c214ea5468f4866a01ca131170c81605cce6639b800205c8a2a3d38db505cc00239b805e05c866a84c8856103a70228d8bce95181128f49c4a19b9f3e4cf8a828f9453b19aa13222ea3d201ccc4e01c866e194a3e627da3bd05cce6631b8e6e8f7a3c605ca70228d8bce951a3d233e81123228caa7cfa31211486ea1a387c63fc9076170853a80b45c3246a51252980e64de453b8f8a31237b808ea68a8be8d641733998c6e39ba3de8f88d0a37b83ce1038f0e0f88f2e6e08bea3bd8efa12e818e146a3d214e8a4a8d68c4e33e896a92e8c8a32a91368c490f215e8db905acc9aa2d405f000805e3de85c231a8fd9001c16a00181713f6e7fa3f6a4caa288faaac2808e068818219b81165e6a5522fe84ae8e7a506171a99e5174fdb9fe8fda0f888b13f6c08e06881165e688ae171978531ac192b3c45c32058f7a0178fda170a4ca31a8feb3cdabb63cb8fe71e4a87d3f6c05e0008f7a17083e250045c306481a217042870a1864d3dec0023deacf23de8e6e0178a2a000881636d4f7b01780023998f4f0689b8102fc11636f85a6438405f0178e6602f80023f583e231ae7fa2f7d9be5e58f426b1405f02f80020178bde3f5a68233fac062348bd52f7c00201780be2f74c5f06c94d92f7cfd639b9a2a2338bde2909b3e1034bdf0448bce0ac8c69017c00202f8fd63d3805e07a800202fa7fa0e2866a0b1a76a3178bde3de4f4f00080be3d38fd7b3c88153dee0468089f5a906a41654ba40e01581723138f8e3dca0bd3d3ce6e0178a4200080be3d3866a31a4f4f0178e6e28f800231b8cfa32aa54629081ea02f8c6a3d38db219d87fe11d8f365be82c61b492c53d3df5a811a022906952e8c980566f1a94605c4c6baed840d017c002017866a02f8389017c8160174bdf1ff84765c045ff3f587fe54b937a16a93bd017c00231b80be9fe85fe33f8cf232aac0631a8bde19b8f3601783e531ae76a22e8bc92f7cc5e3d38c6917fc00202fa7fa39b8f7a19a8fda3f9887a22e8a362f78f4eaed93f617f9b5e3d694692f7de727df9f822f79f729448d0a2468c4e41e4fe719aa5462929c4a19b8f363f9a1165124fe73d39e727df9f7215aa2fe24685da6654fdb28488561034f7b3de887a22e8fda2c58fee36c8206801a04611287fe5c34fdb3f687fe4fd4fdb811a416421a40d3f5d3724f8847654b4f7b31ba54633e8caa36c8f4e3de84761ff93713dee32654b844a4de4f674df933a03b93fd3d3c2067f44db70f8840d36cde727df9f067d69f7211187fe24696f9350de727df891a7dc4c8f79c820e7b04c6b50893ea1ff952d317de727df9f5a7dc87fe246998d2c5cb1679c81f27a24be7081a05114fc53e6194bdfb2f9e712e8cad22674b1707e82067ec43e33cd8676aed42cb2c58b96039932d02fc0020f880be2e8824a8a2822e399808e9fe83ce06381769f68bd29548bfa3208f3612b82c92e8c0be0f88002399a7fa2e888b22f6cbcea2081110b2cdc603c988661d8f3e62240bf0f8800268a818e0f880029fe80be39b82ca2e8db2e3cd8b4f19d837d0b2ccfea2088b102fc5ea23380be02c81122f382b20b243e300083e2295c08e063a5522fe818e045817612ba9310f9d7825c08f425df43e30f880020f98a562ac9f7a1139f052acc47e112a33d295c0020f883e6023a7fa017a76a9428aaa39b8bca22c405f0179f067dc84467d6866e19a86528bf9f867a692fe7d4405f11284768d0a3368c9805e313866e19a86528d2a1228c789f72a08f12969485719b8f350f9e7fa0f98856399866e3cda3065e048b36b0a7ea6b148af518944e3cf945d215c3e631b866e19a921294d86973cda306845976515ade9a8bf9f867dc8a825d943e720583e514eca0e062ab4d0f9c08ea68970e9fe87fe7d6a41a8c9a8be)) (q (ReplayFast.packedGroup 4 0x49a43bfad583be2f690e204b85690efc08e0f383be9a88a122b48ada205881206289b6035a4da16c43bfad58dbe43883be07ea091170e74a0d485b220542933278e4601ca88236f90e216b8292080a62e15aab561579fb2083a0e915ac5c2831854a82e4293391829214f8172abe8146a7ca7ae323429331b8e4602388161c6a45219b866a484a5360a48569157c1f2157a005170c55297445bb7579b9a6f443bf7a285527c94173084820681540a710380020178bc601c8e762848bce9c081129518bb237980a614f8d364aaaae63788c0e05caafa12d9b9e2c5811a6db9dea7789dd20599b0d05cc172a8481de19a8b1617f8db1029c00201c840e2f38112951ab560ef85ba029871e19b866a19485f2a2287ca4d587ee5ada4323b6a43d16ec08e06283ceab381329d283529a8a8120df8ad6928866a19786d61f043bf0d7817207785b2029c4120ef80a61ff8ee65c141731038bce0ab871e104a7825c340733278c6e33e405f000a1be482813a01c805e34d8bb29a88acaa54881224184ae43197c9017e1be01c920a34d817220585ba39d85c2a7c90e29d2881226d805d170c13a37745bb86f920a04e8dde3918c9e86f920a34d807205c8dbe20583d6) (ReplayFast.packedGroup 2 0x28c82921578dbd02fc05e99e81a206480bd17ec40e28aa4ca6dc8bca96188f623e8de10a4e74aa7caaf9029c02e12b405f01780a60a48a563f54293029805e0a480010efe22a113a1750a4c29239d85c20ef853e17c8dbe438881620489b6157c55e82445f32eca6a22b2aa0a0e08b82))) (ReplayFast.packedGroup 1 0x2932c7930502fc51a36a405f017800202fab2e14faae634d85fa99e8de24389b72)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,32005775420),(1,18427031855117),(2,44620333),(3,114349),(4,114353),(16,74379),(20,5851894030295593),(22,4185826481357738533),(23,8883054881830961),(27,8174062588158505),(28,32139219109),(40,52265625),(41,31452124807),(42,4006599574488423049),(47,32122948237),(60,8385581942858287),(62,3754080304005456524),(68,26883465353),(69,88108),(74,62738054),(75,62738057),(77,17209720642187),(79,2127673134846066202),(80,14177053777542),(88,9432438199556618),(89,1967268540397655049),(90,2021525388812897798),(92,7327978187137545),(94,3500891359399975558),(98,105667),(101,13215362743867),(111,41755271),(113,51199633),(115,1912738515754624294532),(119,27690344591),(120,211743),(128,7328125829538321),(137,4902700982944932366),(154,20080728492548),(158,9857678891561489),(159,9856648229432337),(161,16655125669527),(162,12252776573075),(164,33881687744),(166,1967268544432590345),(167,6836921314907270),(168,49099411),(170,14663329325702),(171,49114783),(173,55932569),(174,28636689046),(176,3981685824983572),(178,1534008739905151500),(183,4510436548685929092),(185,27824829063),(188,24602290323),(191,6838365632402564),(192,22279223282185),(196,1533938094001367048),(198,25954172462),(201,31854777994),(205,24736245896),(208,4186426006743361672),(209,15283954734730),(216,21380015758),(217,21380013195),(218,4547524318470662752),(219,15695472822345),(220,6838640511356036),(222,7047477656097414),(227,14250884808337),(228,1587346799245663240),(229,19662099985430),(230,2180145093238617361453),(231,7261199774809631),(232,1043666890904255083542),(233,8385585185578510),(234,21381065870),(235,49888921),(236,49888910),(237,41753735),(238,13081841052814),(239,15965214499369),(240,7335878853892539431),(247,16240656586797),(248,34019035788),(249,9776435061265),(250,25009673871),(251,53811756),(252,20079520532996),(253,8457458486104081),(254,30917873289),(255,16798202291372),(258,31320526473),(259,66175168),(260,8175436977693225),(261,10351222039006726),(262,10351222040579590),(264,47795846),(265,60386471),(266,60378758),(267,52260007),(268,30917873286),(291,10488934797694474),(292,10492578540574247),(293,10492576661261834),(294,10492234943190538),(295,114340),(296,6555170230271504),(297,25009673866),(298,31455795371),(299,31452124810),(300,16105367230090),(301,31455794826),(334,1163494810061402775557252),(335,31721608332),(342,114368),(346,5992769762910767),(360,23123231281),(364,48581274),(366,2328693585379048054289),(368,4312808064057417871),(370,16518879699009),(372,6061623739712049),(375,4330220952370569769),(378,16039726617222),(379,17349709501120),(380,32137107084),(393,16518490693677),(394,21035958691346),(395,21043475934259),(396,1034912703362023300617),(397,21043475932690),(399,4088545417140809),(400,4204687316761254025),(401,25140471955),(402,32271032360),(403,16655125669522),(421,4403831343001139240),(422,5588619561984085017),(425,2272956331817466426039),(433,10876906703889),(434,586227236880787430946968708),(435,5588619149530911263),(436,8881056095961128),(442,13218607034920),(443,24467505721),(448,6767926818665001),(460,27690343953),(461,13219151821887),(468,25550480554),(469,147225),(477,31865277069),(481,13769847939209),(484,32935873173),(485,8459662898032664),(497,11498338459785),(499,13219822906510),(503,2021521471400058893),(513,16386971754609),(522,3981272690733585),(526,2021312224493325861),(527,11406619797654020),(528,51726893),(529,8318177032639689),(530,55939717),(531,15696548434117),(532,14595962014340),(534,15696547383940),(535,16247773284397),(541,4294759446736347274),(544,293118359199224309131521044),(546,30120423513),(551,7895474917122637),(552,5911824375046506504),(554,1118066216630608997393),(555,8882984543379472),(556,33885896816),(567,15970888681608),(570,8213379964560009),(575,2337935146644851229858),(576,4294759441364491396),(584,7517428423668831305),(585,5984763572326273548),(587,6146716136465008652),(588,23667754636),(593,4511953607518925965),(604,3876132708717076),(605,11757088458443790),(606,34020360849),(607,1549749397164411139404305),(611,16383207118022),(612,14321487285390),(613,16383207117966),(614,16383207115918),(615,16383071587470),(621,32128201383),(622,25682597543),(628,4042487292420735057),(630,8458294955917905),(633,16524813635749),(634,8458294943588881),(638,34011454125),(642,59088585),(657,16247770126381),(666,16455825729186),(673,11970670340647492),(674,23376050819604),(675,11970670340647444),(676,8812409389675691),(678,59088529),(679,2217327442460668109328),(680,29046966420),(681,66437845),(682,129749),(683,4902735616621683214),(684,8174189823676937),(687,17418428455586),(689,4548087268424084080),(698,14041896524423),(699,16105368540813),(703,15835324567191),(704,2051487104609281724054),(709,5005819832721937),(713,66447031),(723,64309914),(724,16311525660298),(727,6039122466071680026),(728,16524544678060),(744,16384415077518),(745,24202299093072),(747,576978741138354081641489),(752,24202295128593),(753,63292105),(754,59091664),(755,115353),(756,115408),(757,59093200),(758,59056265),(759,33885880432),(760,4548159153722423342),(761,3535752600941240841),(762,31327619725),(764,1145755686969908156450),(784,3321056666548974097),(790,2111383731701033481),(791,1534008739906724360),(803,3751930055979442696),(805,10492577332614666),(809,4205392174315573398),(812,8142874722520726),(820,17347423263784),(821,1108825958292836601350),(822,529875341137587553456137),(823,4294759097229713034),(824,213845),(831,63034056),(832,16519559434782),(846,33737496207),(847,53303467),(848,4258303824167729160),(851,4548088094279129696),(858,45429905),(865,17281535285933),(866,4566173758384342178),(872,17349582624940),(874,32123213453),(875,33881687673),(877,16247911697036),(879,33881661456),(880,14182011690560),(881,21243959945),(885,16455824940209),(886,63037134),(887,32126883466),(926,4221926203455461925),(930,6556962062936210),(932,2143142813759340562441),(936,8425382100427436),(938,3418182885061137),(942,60141781),(945,4457805617201508002),(961,8847113526539938),(969,896327513966534466572),(984,63029294),(985,3718013432079327241),(986,204595),(987,207637),(988,208749),(989,221977),(993,62745767),(994,207629),(999,217873),(1000,221969),(1001,46224429),(1002,28506688165),(1005,215833),(1007,219929),(1008,11581713253936136),(1009,1750498179494460945),(1013,25950243468),(1015,203557),(1016,2143357926891024847368),(1017,4530250442405390988),(1018,17417756840076),(1019,61165199),(1024,5318266220830557223),(1025,2805924862007210170408),(1026,20493313791503),(1028,15406062652965),(1033,47795855),(1035,199475),(1036,17415879103675),(1037,203571),(1038,16111004374693),(1041,211767),(1043,7588217796536585238),(1047,187197),(1051,785376304128700459016),(1055,8457675401916992),(1056,207685),(1057,3840053633884173),(1060,215881),(1061,217929),(1062,3752770632618889767),(1064,213837),(1066,217933),(1067,2038869295147262478),(1068,211791),(1069,4547100730407026746),(1071,19733113246222),(1073,7825388855981739),(1075,1182642999698654278785668),(1076,215893),(1079,7444104811786046486),(1080,66175022),(1081,16240652343828),(1082,25952603785),(1083,7570346339377648666),(1084,199535),(1089,50675353),(1090,1948973774624793100),(1091,61689481),(1093,1080181160995548047882),(1094,7155734524663464994),(1095,7335878509758284834),(1096,2190144352976411892363),(1098,7261470911924238),(1099,2784589441151505),(1100,28089586197),(1102,23130361477),(1106,25012295335),(1107,13694218962229291),(1108,2181820919266419214),(1109,30646815369),(1110,8174891275718697),(1111,115281),(1112,4367733418503521393),(1113,203637),(1115,3212767088782106662),(1116,14041900461200),(1117,1587452352362197524),(1118,2093088959872381460),(1119,34021169307),(1122,31858448555),(1123,12815647582245420),(1124,16311526971047),(1125,16592452526734),(1126,4277589541349825160),(1129,34020357676),(1130,25684438062),(1140,2784586084132881),(1141,785105595571998831121),(1145,11440149525961220),(1151,31720559780),(1152,7330466882428973),(1154,31721605260),(1155,8882980645827137),(1159,9858297498448404),(1160,27968486544),(1161,53815435),(1168,8458294292183661),(1169,75789),(1170,64320140),(1171,17350252669128),(1172,1948551218833166868),(1173,5851882348366857),(1174,8174203782320678),(1175,25950509608),(1176,2143357926889411850769),(1177,5912987796862439944),(1178,8812546828629163),(1179,188203),(1182,23130361487),(1183,13217237851665),(1184,34020367043),(1185,31734471363),(1189,11971292707461705),(1194,27702433451),(1195,7659221030466258952),(1198,62212749),(1199,31319214733),(1200,63014542),(1206,8809312305101978),(1207,11416530454614076),(1208,50677401),(1210,17349582608037),(1216,58803777),(1219,8424486197093007),(1222,58753582),(1225,8882779608670861),(1227,850138490570293909512),(1231,7472851217065993),(1237,7261196034015247),(1248,16593392080073),(1249,2001149307240846345),(1254,4295601049061874729),(1255,10765),(1256,17209720673439),(1257,55937177),(1258,2180776513563893519500),(1259,16239844948013),(1260,8880637338467855),(1261,1135567359184715451539598),(1266,8882973800694321),(1273,7047752504058377),(1275,20420239881),(1280,33885896896),(1297,2328115997146575047184),(1309,15418175045695),(1310,3176526907431739439),(1312,2069715347879191941648),(1317,13764308509193),(1318,147217),(1320,7047336048251416),(1324,4330502981410639881),(1328,4295741645883209773),(1329,50162836),(1330,2996169743513440806),(1331,25953136823),(1332,30249678495),(1333,12113723592721),(1334,2996110820121608),(1336,59088589),(1339,25166254494254),(1340,1885177189232777915416),(1341,4185541234463371824),(1354,15967658264617),(1355,4258306848361576504),(1368,9856644067895313),(1384,7047323943443977),(1386,7258844646351375),(1389,48588428),(1392,3608237633487278600),(1393,16799263422984),(1394,4262747667444241),(1395,32245084718),(1396,27413223489),(1397,10464725375625),(1398,7894105639665727),(1400,14177450074639),(1403,24469077544),(1404,8917888944658058),(1407,64073941),(1410,17411037288077),(1419,16589356606094),(1427,2021525393510518287),(1428,2328006287038678049295),(1441,8882975679758878),(1445,12117487982632),(1449,13764334214153),(1450,53516353),(1454,8917895268107426),(1457,12113722515985),(1461,25548117051),(1479,4042487292412334120),(1485,4042416641282449992),(1491,16661580728487),(1496,7049676656747017),(1509,33885843521),(1510,17410903067268),(1511,12254919554568),(1512,31854777999),(1514,23380213668425),(1515,26213949583),(1516,31720032301),(1517,17347155686554),(1518,100007),(1519,8283611399280282),(1520,17209721459866),(1521,8318039591262733),(1522,8319617181244068),(1523,63037157),(1524,31730014915),(1525,4259435575464794824),(1526,7825389124933785),(1527,15418172424235),(1528,8174203805136937),(1529,53575756),(1530,1946769572873640204342340),(1531,16240926607500),(1532,17349582638764),(1533,2310066203854308979853),(1534,4293701772895871019),(1536,25950240302),(1537,3607954513008546320),(1538,2093475990794936844),(1541,7187526471714861),(1544,13766348841097),(1548,10068167183053329),(1560,16518620176438),(1562,1425851497190273553),(1563,15348110268461),(1567,8881871199191086),(1572,17333443936814),(1579,7046786292437520),(1588,4548088091312963638),(1605,4330505314784022586),(1607,2328115997152212191802),(1614,1097585026463819270525060),(1629,17347421729338),(1651,7262026296771153),(1653,33611420826),(1657,16512018833961),(1674,31317904009),(1678,31455795883),(1706,7473132541086238),(1717,128660),(1718,2237519157361923594),(1719,8318034482592301),(1720,59091651),(1721,108172),(1722,19662107328025),(1724,58753576),(1725,896327230841352891409),(1728,15348108695597),(1730,21043878585877),(1733,61172903),(1735,31322895015),(1736,13219823701662),(1738,12117487982636),(1739,66443419),(1741,15418159039034),(1742,66443404),(1744,16593262576312),(1746,16593262585521),(1748,25684168329),(1749,2338043234479824012450),(1754,2199422119911302156368),(1756,16593129939120),(1757,30646815373),(1758,66422459),(1760,31317904013),(1762,65631907),(1764,66443477),(1769,29980982966),(1770,115411),(1772,16522926196369),(1773,30254925989),(1774,25009673869),(1775,31586339460),(1778,20438913609),(1781,13286521514633),(1782,108180),(1783,26678876468268),(1784,3356741605425482884),(1786,16243745966225),(1788,7857544456337449),(1789,25009673893),(1790,8882776784849044),(1791,7859334262645927),(1792,31049471626),(1793,12185801661065),(1794,16524545215688),(1799,1016519721563463126084),(1801,8670639898856598),(1809,66431675),(1814,25953123993),(1815,62215821),(1816,8351982845512337),(1817,14595412521561),(1818,16315023723145),(1819,62773993),(1821,19661164658193),(1823,16241463478317),(1826,7984500744212),(1828,32123213455),(1831,8458432946422353),(1832,3665026476184084),(1833,3807524265697766960),(1834,1876493624525727752),(1836,9859944751049745),(1838,16661581514919),(1841,64078549),(1843,109210),(1845,109243),(1846,7296518385898628),(1848,2038411621419466262),(1849,3825926647516031552),(1851,8172134151246361),(1852,8597103466047533),(1853,26881104521),(1854,34005932203),(1856,16929735394966),(1857,61723336),(1858,50687664),(1859,55388300),(1861,16524545202348),(1862,2254762350482360162346),(1864,88715),(1866,4257390680574286350),(1869,74373),(1871,88709),(1872,4403828452479785005),(1874,31721608356),(1876,4261783715721736),(1877,53828244),(1881,2143357926889411858969),(1883,10103418794548232),(1885,30097572398),(1888,21244223109),(1891,28507738309),(1894,49109649),(1895,26080780934),(1897,1804118820301838858),(1899,48318100),(1901,8918851957109389),(1903,8177301155289736),(1905,16313948932749),(1907,2217904611379554885774),(1919,61165190),(1920,13766347526788),(1921,25953922713),(1922,50672264),(1923,4565997489972648584),(1924,3465172475251024423),(1927,61165193),(1929,93843),(1930,2327899046457281884681),(1931,4185542257601958439),(1932,2001853407536357385),(1936,8049455818261),(1937,4403690527253647421),(1938,8670640303853206),(1940,4421872182921302540),(1942,1117092803933618056209),(1943,47795849),(1944,58820288),(1952,4294123577359228424),(1955,6556411099160204),(1957,8597649458778632),(1981,312503075358306537358884088849),(1983,17350255041236),(1984,1700095637231528856072),(1987,7189454645172868),(1989,144145),(1998,8811376976942746),(2010,33611404939),(2025,8883330312677580),(2027,4548086434260902505),(2030,1700276205845009674764),(2033,31720020013),(2040,7433265167522312),(2041,16241461893165),(2046,2001606773200131081),(2048,33881686056),(2050,20562842248725),(2052,31452124812),(2061,3537026258465480749),(2063,25684168335),(2064,3320640435233250855),(2073,4006599370886444715),(2080,8319551822711436),(2093,34020383276),(2095,3359310861627470141453),(2096,31854512684),(2099,4403832719413408364),(2115,8318019688487437),(2119,16520087657005),(2153,61689487),(2154,14596634151561),(2157,31719971370),(2159,16241463478332),(2172,12117758003340),(2178,7331008973926449),(2182,32810037369),(2183,23666968716),(2189,16248049867404),(2191,8385296055686671),(2195,8319482700290121),(2196,32005791857),(2200,33881611304),(2203,32392946220),(2204,13763663172230),(2207,16864779537037),(2209,7189798242556548),(2210,62496963),(2214,11284102795785),(2219,3428939870628241453),(2220,8319476780027949),(2221,2180901626364667392041),(2222,12117487941677),(2223,8882981316907560),(2225,17411578094253),(2237,30648126093),(2238,32929827469),(2241,32811055676),(2243,9914834555524),(2245,16517133823600),(2248,13145724755594),(2260,33887213268),(2264,30646815377),(2265,14180006304390),(2267,33616412864),(2270,4403688677870694442),(2272,63824111),(2279,4403828865601927213),(2313,7473132539513368),(2324,10464725373572),(2331,16798722586681),(2338,8248633055847050),(2339,17351061132474),(2343,31453435533),(2344,49888918),(2345,4566173758381447842),(2346,32397160621),(2347,16524544647821),(2348,12885122160547343),(2349,17349582638796),(2350,6561611630827821099),(2351,31861334693),(2352,2182033468607962120),(2353,16593123646148),(2354,59087561),(2355,16383207117454),(2356,5984022775561750540),(2357,181077),(2358,13353362459780),(2359,28672830777876),(2360,32936921749),(2361,81548),(2362,33733826186),(2363,41757838),(2364,15489719176334),(2365,14179201261190),(2366,59085457),(2371,32262650489),(2372,22279759104525),(2373,10525355843785732),(2374,27295045803),(2375,60378767),(2376,8917757425976482),(2377,51730597),(2378,9436912354597380),(2379,203589),(2380,16447756389007),(2382,34010913435),(2383,23801450149),(2384,199467),(2385,27432946341),(2386,27412174913),(2387,16317162804901),(2388,30646815364),(2389,8172134142849553),(2390,6026877271229082641),(2391,33604335282),(2392,14936870577318),(2393,191283),(2394,7894105623395871),(2395,66427565),(2396,16524530491533),(2397,16731107334316),(2398,15967650347049),(2399,33887211220),(2400,16318115456154),(2403,187185),(2404,32253723166),(2405,32275026660),(2406,16524813650120),(2407,32275027177),(2408,6201801387024904),(2410,17280318675596),(2411,4511953607518947994),(2412,33613517978),(2413,2092913037880341012),(2414,32124524173),(2416,16242537164845),(2417,1121344577336142238944393),(2418,4348834039409740932),(2419,10774465837557287),(2421,8495682668552337),(2422,26671762928684),(2423,4114897349886708361),(2425,8882986581084332),(2426,8811376984795789),(2427,7332601490135211),(2428,16105367230093),(2429,16524537583779),(2430,30120443988),(2431,4902736169602916878),(2432,4258765695984163492),(2433,7085755747341444),(2436,16518358590096),(2437,23666968621),(2438,6561611423455139883),(2439,4566349675407170210),(2442,31452124815),(2443,60378761),(2444,30920238759),(2445,32273451175),(2446,1163753641890538370178698),(2447,31870771879),(2448,17411578094746),(2449,8811376984807051),(2450,32275027111),(2451,31858448013),(2452,33888783034),(2453,3027448872040131490312),(2454,8354807868908204),(2455,32946377446),(2456,31870799025),(2457,10877042236038),(2459,32275025067),(2460,8601641915870372),(2461,4547132882801432648),(2462,63292109),(2463,25543126155),(2464,32273441417),(2465,4902736579635454472),(2466,12530610938508),(2467,17411173078170),(2468,2092913038010362900),(2469,261619953289292855430646852),(2470,63035113),(2471,812721562863855481364),(2472,115416),(2473,79001),(2474,34022744781),(2475,34020367035),(2476,50687647),(2478,1749476389053805076),(2479,62490254),(2480,6486026612906505),(2481,8882986311865004),(2482,14252497773196),(2483,15489718362759),(2484,4293630996130062383),(2485,11161983304131684),(2486,66447547),(2487,16240629014061),(2488,17414535352517),(2489,66447515),(2490,25953123990),(2491,33202468511),(2492,66447563),(2493,59089097),(2494,66447603),(2495,1533514917451936273),(2496,63292049),(2497,50684057),(2498,14958862142806024),(2499,2996110820124686),(2500,9856649445257748),(2501,1155104489637404748820),(2502,78869),(2503,7444104398663094806),(2504,8172134151238161),(2505,95892),(2506,95897),(2507,31858448010),(2508,50672273),(2509,64320154),(2510,66418361),(2511,7189451020506249),(2512,13768763447433),(2513,32397160593),(2514,16452047937679),(2515,29039342230),(2516,56716953),(2517,738879450250890188808),(2518,4547097972895154712),(2519,28639063705),(2520,12117487982637),(2521,18767939905544),(2522,28507736741),(2523,6486026619211301),(2524,8319617181239356),(2525,49903267),(2526,3027305320353377849926),(2527,32797451427),(2529,1425851698781625356),(2530,8174891268333609),(2532,16241463466028),(2534,3066725961484656219148),(2535,4566174034208326818),(2536,8918925657080994),(2537,14818675486108680),(2538,2143357926889411858961),(2539,10877042234505),(2540,4186670233060145193),(2541,31856085641),(2542,66401901),(2543,4185190698962670092),(2544,6836922119430797),(2545,7444245411029359130),(2546,66446053),(2547,10464724849286),(2548,32408705580),(2549,5047132279674252305),(2551,4169151857939541654),(2552,2227128407075206566064),(2553,53818513),(2555,1922161172281818157702),(2556,1587346802468467220),(2557,63034019),(2559,16383207119558),(2560,2182738192483231761),(2561,8316995348240969),(2562,14536584864473614),(2563,15969244444681),(2564,6836922120737924),(2565,22962928652814),(2566,29046938245),(2567,17350255036565),(2568,11757019470249489),(2569,6146716136868451396),(2570,13287871835294),(2571,6483277840134673),(2572,8918854515395213),(2573,32002907853),(2574,4293912471106777135),(2575,14321487286926),(2576,3681986010541005449),(2577,8142461599575702),(2578,34019309234),(2579,9357277565448),(2580,558200063828146558086152),(2581,2309849608442834131588),(2582,8599510254410288),(2583,14113043211405),(2584,13357128957589),(2585,6838846670842509),(2586,2217886738612692785803),(2587,4276777819628180612),(2588,4566102356163393196),(2589,1425851497592925201),(2590,7047339143139972),(2591,17280317884556),(2592,115401),(2593,6838365628992644),(2595,7189451021032068),(2599,66443451),(2600,115413),(2601,8460705125734572),(2602,14538925758234129),(2603,38401764895),(2604,17417748174477),(2606,24202298038801),(2608,3175539672419934733),(2609,8601235772994156),(2610,16245767616140),(2612,4150642123655683212),(2613,16383207118025),(2614,63034051),(2615,16864779538629),(2616,1071499419523797518348),(2617,2093475991198667276),(2618,11757019469455886),(2619,16378068229671),(2620,8172135359205896),(2621,12736899390089),(2622,4006810749037784198),(2623,27656987151),(2625,65874060),(2626,8459655361879569),(2627,4293419477325346861),(2628,17414132938381),(2629,17349985278124),(2630,8883120382239892),(2631,16524007557193),(2632,4257883250764044813),(2633,159513),(2634,31452124813),(2635,11278060116493),(2636,31719979053),(2637,32123213450),(2638,66441957),(2640,7047339142091398),(2642,3753900662279150140),(2643,5984022706571452940),(2644,63292111),(2645,1071499419523797520908),(2649,31333140553),(2651,32405564111),(2652,10492441507945515),(2653,11970669802986004),(2654,10878109904407),(2656,4403688128114876458),(2657,8594760537481737),(2658,8918513877615778),(2659,812721562863855217672),(2660,2309849608439075244077),(2661,59087505),(2662,32397163665),(2663,17349558202896),(2665,34022744749),(2666,16513107280408),(2667,4548083135726010904),(2668,3175464079249908236),(2670,34022726317),(2671,81556),(2672,16524276779208),(2673,4331347403793023000),(2675,50683967),(2677,45426833),(2678,11971017158466116),(2681,17280318675652),(2682,6204140001453616),(2683,12255733773872),(2684,25953132703),(2686,14175577119366),(2688,16314218419850),(2689,4566455576955542178),(2690,95884),(2691,9859946764315668),(2692,49096844),(2694,32126884011),(2695,20438914697),(2696,5992632055781900),(2697,34020119270),(2698,30255718093),(2700,6483561458989068),(2702,41759374),(2703,6203733590430247),(2704,7297072978272909),(2707,53828250),(2708,8174891000975405),(2709,8174891812573229),(2710,4185825804378198565),(2711,4185825808144715817),(2712,53835409),(2715,7895059513266784),(2716,16524537583269),(2717,31326309001),(2719,15967660886057),(2720,27560064148),(2721,8458294949892684),(2722,16592452820682),(2724,11497396838026),(2725,978832084474884268047),(2727,14389802781321),(2729,31856088719),(2730,14321487269511),(2732,44911245),(2733,8882986310260899),(2734,104076),(2735,14179207298191),(2736,78476),(2738,53835437),(2739,62738063),(2741,7258857692533897),(2745,32132126375),(2748,8174470610318899),(2751,8495335842613384),(2752,13210396684825),(2754,31729223820),(2755,7258857692535430),(2756,24202297252425),(2758,4903334301642531342),(2760,2217218372426014990377),(2763,16593123646092),(2764,17419646114477),(2766,6561189211801680428),(2768,3500680253165605508),(2769,4902735617156455436),(2770,8915756895520908),(2771,4367979984651125922),(2773,14041767813261),(2774,19662099984910),(2776,14536653850295825),(2779,17345793802845),(2780,33885843553),(2781,8882973799662096),(2783,7046786139042313),(2785,27563743892),(2786,8493548330900108),(2789,32274994855),(2792,34021124236),(2793,8457047932715578),(2794,10915477798539807),(2796,7442766772962079761),(2797,34019027084),(2799,33737496747),(2801,3500503851211758212),(2804,17273598334602),(2805,109215),(2806,81561),(2809,63029288),(2811,31455794831),(2812,8882984547053598),(2813,4548088088091738142),(2814,4331349740255232058),(2815,33885831720),(2816,8882975678710302),(2817,63029440),(2821,14041901506701),(2822,14044990873741),(2823,8178677567555720),(2824,45429893),(2825,15966576632328),(2828,14175577119369),(2829,53828255),(2830,32273445585),(2832,3537025986808805417),(2833,33862763032),(2834,12116923798053),(2835,24870459529),(2836,26881365641),(2838,10492441101620746),(2841,30918665895),(2843,8460567284127789),(2845,16040144767620),(2846,25953136799),(2848,26080788113),(2850,1071787896534285455880),(2851,5851883828957705),(2853,27691655311),(2854,4511953607513954475),(2856,23666956333),(2857,4185333223974271023),(2859,32275014287),(2860,115351),(2861,8172136432947720),(2865,595841864647958121852769412),(2868,31721608237),(2869,12117488245293),(2871,12733407892100),(2872,5357938585176137),(2873,15965762902541),(2874,8319481066590729),(2875,30646815372),(2876,48581260),(2877,22860028429)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33382,get4 s33382 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33382 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243a39683ca34218c9f7d36ce4462269f71314cdb29128db241e457315c8c513b1d71e350c88e2249f7927dc89627d4d3b919890e9114ca7810a32517ec00201983f218185fa1508d3612b802e04a85fa18181161508d3612b8e4a8ac860e34e8606045860e39393965d18ca6057a05534ed7e22c7ac4ea8745fb18185f9329d74627797790fcc0020fc8065311cdba31181f683b844282c4c477fb84428164c3b30e8c468b746971a5a465162e4568b584727dd457f854a176110a2290fcc40e074cf360fc81d115cc57e82e8572831457f162857e8c041d33cb8b662dca89e074860e1818116a8683de2ba812a181860e045aa1a39380ca39281160f78a963fd8aea329807a5f68101329d7e24e581fe2d2dee67df84d67c941d36cb83823cb8d2e2de8e4e07485fa066860a3928b4a33e97e2371abda9144b4b96ea89e6cb8e4a2d24c53838a33215da3852d2ccfa1f697e2b298b1e2d2a8f6110a30282e857e8cc83aa1f24b4b8a4a27615da0b12c7d07633a45fb96e85f9074ccae378aaaa10a406700081d23cd80660fce2fa0f840670748f2ea27800201986060fc81152bdc70e2034a972ba813299981a6022a9bd0fcebbea4c40cb2c7a459019c1d26cb8002019838239891421828f2e3bea89e2bb819a05f80c9046c11a8b69ee6120a2c1046ca9611a846e7de40cb7988cfa1f680ca0f483f23d381192a5e41211c9f59046c7da046906a20ce46a8e4858683b43f32d98b727019e5e98b80ba04282ea232a7dd046c3d2798855e1f240cb5f88e22323406700081d2450860a12e8f2e3bd8efa2de8b662dca89e3cd9b2ea4e8e5e72ea28a2bdabb615083d612d8d3aad3811ab1487da0328a9641886720198cfa3cdabb69388b4a678816e3e08fde2aa9a320fc8c5220ca4492d2cd42b23952d2a5c7c21f282faa8e8ca62a58b492bdce5e1828aee05f87da3238a4a1f0a3220df86662bda7361b54af78a28af63b1898eb255143a27914273e8541450cf2e3bd8efaa27960a184824e08c8e62a4e9cba32387d939ee2c239ea41544fe3868b384d690d507711584428b04cfb6bc970d074c0020749076103860633e8c6eb3b4cfb00081d241d840e181acf21838cfa94f9bf6b1e913e45a914236f516b4558bfaab0aa1e12b514304590e2032815e5d1acf295e40cb032a00544fe62a7609bbd33eccfa00051279479d822fda55143ec4261088bf6006a55143dc0828c3507b244a05d41dc1d200092be149808e398824e8a18aea06981329548bf610a896f32390e1074c002074896e181840d41ad06211c9f827a285967db50638b8a0b2165a2cd3a3ce8e110a46a164a0ed141e0f27ec850682c502b8b3a436141a04d408c422109802e700501f0328e8e141a472164a0f139dce768d04a2b28aa3411a5e2da135a391074c69607485f93ffd3b25794ff783c8f7b82c84d683141d3000869607486060a4a1a2824858688c4cd37c99f821619e890a4d82a75d9899074c1d2398824e388817e06686060a48f7a3f68cd13fce4467dc845a8cd4fdba3ba175334d7e23344a4b3f68a4a8d185728e64fdb8e1a43a15ea3313dec3d23d3d026031a885388dcf6283ac3133ae33e89d846e8c94a4b16385828c0469700085126eea49e04ea4ea34f81d2398824e8a1913a000824e0d7a286093809201e808a33a8a4a212869533acbb65f086978d497e21a5496f4eb8115074c1d2183840d074ccea1508e5e103860634f80c226581d283ca472916a05e07d896e50c943e3cf9439074c60639780c204581d23884e8f8b8859282c4e77801850689d41d336f90e20749fb203281fe8019e1e79c41d314181f682c40cb81885927ec40c334f83ea05181d203080ca263a6ea077454315097ed388e2d6141a05536ee00607da0b936ce94a245890e8144ceb33a8cfb103860617e4ceb397813a144a2862ba807a33a913a6ee8d3e0748dbe4388db22958cfa83d81fe7e04db38ce9f0607fa0b933ec59282441d393d81d22638afa9ba4ceb1448611323cc8e8d1a302161a0b9323cc8e88f857a83d4c8f8e685928314c6b61293be271984d303e2d2135a3892c7e38e135a2d5295e45e164a0e928ae276135a30127dceda3c49a15262d4da69d41674fd946e3d09471047c11e07b816525ac91a769490706b93e523ec43e7cf48bba30a02d000c00287247ef07fa0d105cd9d26768f3e677405f05c8c8d000c0021fb805d215c85610d844e8b6485789d84668cf47ef3cd8f2e34ba89e9dc9b2e2d347db4c69829177d7c221643f70fd99e617743f70fd938917cc18e04540bf12e84a9017c05e00080be14f920a17087ee17c88b102fc05e02f8001170cc6e96540bf5f387da02380be965a5521fb818e2f788b220588122f4866a26d870e170a72615a91a91f6e1be36aa66e0638c9e1f687ee2f6806e5e147ef3888e2e91947db22c90e216f8dbd1d3e55294986db2fd8bfa9318de1168c5a24fd927e60a45ff2eeacc517ee932045455fa04a4ed) (ReplayFast.packedGroup 6 0x91823223a40a302880c23fb8505280c0660328a0228accae17788b1280e28a03281d227dc3d20198002186817e06689ba23a9c0602e9e5e0428b460a787160bf833d23ac06623a88b126ed0269acaa9123ac066000988e23a864a253c172200811923ac3d232a96b91d3c24601e9e01177cf2e34b8dd1141cc9e3768dd25f38d32a0fa5990ebe37690584d68b040cb074806600085061d3894e211824e0eb861a23a8512032930e1778571032c0ca497496faff9779253c74e02880c201997ce965493785d9eb610fa151219c8663d48f3a5154867add9451211c8466249879211cf5261f45df20085dd1d3c5061b6c06622c43af18685120eb450700080660748f2e3be86da1d38f366cba89e2bb8b7a2d98b7214196be211a7362c74847019800223aa93a96580c91d3c0a296780c11b6c002a278f2e3be8aee2de8b662dc8f3607480661b6988e141c24e2948a5a219861a0eb817e06688c6a4ea7f6997a8da9658ca21419dcd1b6c002a278f2e3be8aee1b6818e47f46db000a89e3cb8efa2bb81d2019988e1b683af186817e066874eaf985725f880b204083ae9eb474f2008b1e49746db2dea93a1868cfe965a8d62928c8e200ac32177c11e49741d301981d2000450717fa6390c0c9ee5cd41d3185818e188411f04794ca8c9411f047843eb23a2c1047dee610e9f59032c0ca37ba2de8d0843e7df40cb8d1a2e210f9f81030c0c29168e1291540c33878e2a91940a3028a45e37ba459028ce06387a471019c00201980a2030830204780c30308066028ab2e0008542032860e181a4e6408811634f8a4625881d23978a226088fea150aae653085ba14190e236f859656a902a1a88119074c3864898b760d140cb01980a2acb80c2150800203281d228c85ba2888fea393a0020a4ab0a24d85de0219e01177c11a05c86a226e9b2245284221099bfe0d487460068bf617745bb031a4f5074eb2eab98e61030c0c201980a200081d20c0c606949ab09074c0c2047c0a236d40c301980a2000854203086060458d3e39d89623938a220748fea43840c302880660308a2204740c3000806602880ca3fa811e28c80c1074d01ea8283e9030c0c2800411faae8961032ce5e2588b7a8db40c35f8a7422c740a301981a20288a2203080ca28a9b829498e6204b88dd032c0c201980a22888a5606081920688daaa2c84ae34f9bba408927a2fe8c1a21187ae3af90e236f85ba0d19df26f3859677240c301980a228881a206780c26e0a52695486da39840c301980a22888a560688116060819228aa936a2c84ae34f80c23988bfa30688462568ebe23090e236f85ba30381d207f9bce0d140a30008a560198182064819e068874e78080a26e090fa94fa2fa949a5529aca4c62fd8bfa782aa923788f3636f90e23348906839a0ee83e89f683c40a30198002295874e068896e0289bba40887ae18ea85d028c1a2060811606781927808c0e1a580a23938cae3e1aace032842a9ac8ff622681fe04793ba4ff81ba4d6411f23daaa9028c69630e890a3798e62280894e04780a23fd8302225907242090f24518c520468472200a2de8b8906230d8d4a53b4c535a7971606d937530de2de8a48d0e357496f01981a206081160678192000874e7808c0e0f48e5e32a8fee5f496ba25b9d0612b496f0328ff607f8dbd1d3c06606781a225b874e000896e96e8a2b01981a247f496f0008a56019819206781a228a896e6e0a5269548e62438a4c62fe8bfe004893e9278c8e29281de1ec83523c28b8672f9c2215e9df125bc0020198a5628a81a204581820648de63148e622538c360449cf625ba72a6ee4c372428c0e30d8cd60d19cc27219dd63299de5335dcbe7209dd27788ca72258839314c1a204581920678de63978c5204497b234f9bba25682b6b1d4c530688116060819206797b212b8d3e6eea4ea0308d06256835eb1d97c27309bf277d9dde5939bd128ac1a204581820648de6a2c8f366cba2fa3148e622538c360449cf60df832e2c78a2930dc90a5f88c363034c533cda6aa2de9b2e397895a1e4837d28ac1a2045a8b23148ff602b8a29314c1a20458de69aaa6aea2c8efa39e869628a8c8e3b98c3a3354c371a58a2a0288c3a32488963364b1f33a8b1e904843a8b64c0f6c49b0e0d18b49295c06600081a2064861117ee2c210fa3250fcd37a5c480e652941f77dd9e7207d9e89074ca568ce417341aa46a83b859690c411f031a365028cc0e912406737980020198e4e39281d217e83f21838606045a5260288172915a45a815a442138a38e94c916a83a811e7b041731818de63938e4a074860e028acf29498c5205c90f645a812e39286060458c3618381d236f90e25d18dba1158ca530de4668e484e2816417394988de05c86333508db1028e526045a5ba0238aea069a55204c8bf630d842a02886329159ec2916a33a8e3a0ea91085760a640a3040810a2d180a2235463323786328e2a3363fca0e615da26118ccd4205c8d3a)) (q (ReplayFast.packedGroup 6 0xd885a21b6cc7a45545f7057a9b1168c116379a21ea95920204c822e01e81a6168890a255a3128aaa3d222388390d8c0520d88001147dad63ca43633908e3a0b78cf90a4c0020148e4217d8292360851e22b429300085f631e80523908d1e0d8829240e85690d8c00217d836202086d90d8c00217d805238f8e3a39082de4ae88ba09693950bbc2ee0d845f7014800238e8e421aca00236085f604586b28009c5e26045f7000805238e8e421ac856a5af41d33cf9235014c0020748c4601485f61ac8856af945f734b81d2000aaa621580523509c62af98f622c785f63a388028cfa0ba8cc8dfa2954d43215ac0534bc0020748516215861933ac66e19aaba1215c0020748856311c51e31ea54d30dc02ea50485730d800221580521ac8d7e22c4c37000885635f8052074aaa630d860e80082923a3a17530dc1d2000aaa6396885635f805234a88b236fa7b29278c4527dc9f68724857215805230d8c8f1ac88b130dc0020748856145aaa6396805210388b218397e29ec89363118dbd260c8666c084ab34a898212a48570008d820749c5e21549833bf835e7ce48570008d4a074464340c89824aa405300081d20148c62000851e95341534fd946e3d69459014c1520008c360148d92028405300081d20148c363239c5ea9da68233aabe66928d2e2158912b10415330d800231881d234a8d9e0149c5e0c981521908cfd323cc3601480020748d2a145a65a3238d420948d3e25788c233f4d430748c3600085161864c8f717800130dc00230d8d823958c8e22c4c3730d800239481d23959c5e01483d68a28d423574d3b1eb84a930dc0023958d3a01481d27178c366f58389357c00234e805231881d234a8da625e8936352cd2a8044d43097a7e602ca7ed34ec002b018e563238cf934be02e80184367fb4c37a87832524dc13a9cf48677209d2e13a9b6d014c05224dabe5014c002395805221981d222c897a360939634a9c5e12b814622e4867000ac06395805233e47ef1fb88652acc53204ca86d22bc56a0a446db31e8d8295442df1b682de8c441d330d81d23508002082c20ab0148678f88dfa8f647ef3828e2e91a42df1b682dd141c86622b42df2ac9f05082d2ba3f541d30b78d42082897a34b850639c823e07488b1141cd420b7800230d8fd614c9b81082c7ee3508c3600085060828d3a22c8dbe43d86da9ef9f06081a31134ecc360008c7a360a55202587ee0e2420b0008c3635085061fb82de3948d3a36f805e020a706914405f0179f3e80b820a8f54d3b0008e528a28c3635085061fb8c7a0f38d6e360a552006809634e450715a8d2e5af93ce36085051fbc0024ae8c351b0c7ee7cf45074ae8c7a045a55217180828c49f3e80b86da0828e528f542df3508c36000840e360811631e92ba9548cfa02580820b7866eae842df1b082de14184c68c44d430008c364ae852a31eaced34ee5220e18b7eaa2814134cc18e3684d2f15a90e133ccca25164ceb33a8e0638da3e133ae3d6382a45d30dcc363f696bd134e2da81684d28e44cdb8b3a386134a04d335ecf67f446439a0864130dcc363f68f61329e9aa5654ca35198f5251b4c3730d8c8fb12a151215e3d6426a3391acc8568c4aa3e8f640531ac80528c44c3b14b82321844c370008e5615f4c0f5c397863d7977907fc1fe7ad45f78d1a46a110a2e107ccc4e15b8df613e81f282fa58e17d4bb731ba6352c5c51a6ee4a4732aaa2503cc0f29b4464b623864a51985ae9b44413104a3da8f184827cf496f02e8a469f3405b623864a51985ae016a2a901bc06e8aa9f3e11ca3d9165c5968f347ef8f488968f6420308087ee7cf48fb25b9eb507dc8fa07d4a57165988d046c11a1a88171029cbf62fe80a610a4a4b4558bf698b4a471c59e5d28aca2a7ad41ff82481fe8894a2b8a6a229280d26e92c48bb2c588b927dc1f282449bb0399eb51fbc7ee8f543e70f9a1c925bdfd207ba09123ec8fa81581ee83a48fb08281fe7ec48eb07eaa9515ac56a51e48b35e4978e3cf9779211c58e05a46db78b844e1129f791b0c6c211284467d646c37cf84528f146b301488fa8aa41d3074a175177e87e3cb4507801a0461149e710b7e3028dd84527c941d388a845a7ad40a302888b1033cc6e180a361019ea0a074400301980ce00080a1074dd2237740cf01988b2000c0026ce40cb561958a3cf9575028c0a2adc9ab5028cf523ce9ab9000c0020288192068806618640c372f9d961a49d69028c06600080a24af85268be861a3cd824e03088b1028c0ca02881d232b8066177812e32b8f865f3896e33c870e04640a31418002028824e0198a522ed8a5a07480ca186817e06689ba773a6be2db8b7a3cb82de03388450b7c3d27019e5e98b88ca0b7a845033c96e033811a9848171033ccaa77f9b16231a65e0339e4a1ac86c219f450701980ca1418cae17786d9141c002028824e01981d2032861a05f89ba9af89f5028c0ca01980a228a800201980ca07480a228097ba) (ReplayFast.packedGroup 6 0x76c05201680a6046823a02880021868d92af980c679781e698ba7b63fb8a5229688caa11870e07641e70be82ea7608101076dde2720846e765411b046840e04681e60168002029aaa607d8d820458c3a335411b01680020298052031811a07f860e3908e5a181a51e4098bf63028cb6369a7fe07781da0be87b699f41ff028811b079805a00080a6aa981f6183860635f81160468cd507dc1e601680523fb8a2aaf941e7014805a0298002079852a1848c7a8d841e714a90fa9478c7a954801e4aea52603181e6183a6b244941e71868b629b2a6b207940a7014805a0318002ab381fe77f81f608282de5008e7208f8e22029a21d0b7c002014805a07f81f608280c677faace0b78e72360823e49e8e2288742df014805a07dac05082e51e2fd91561038d82b0141ff08281fe103420b014805a0319dfe07f800208292ba20e420b014805a0319dfe07f8002082a21e01b97a23608c0d082ccea07f80021048c0e3608c8d07fc05201681f7205a03e204411b3608a9503cc8962f940a70d897a101fc6320b7405b016840e046805201f9e5e44380029ed805a02e80a602890e222c860603c8d3a44e9e0604040f302e9dfe04b820a161883225b846ea0e407f014811a98b8cae01680a600090e222c8dbe03c85ae71789f680b405b014811a02e80a6000805a9eda62e7979dfe32d807e35f8d82396861207d820a464875a53341f7701874e9d78b46971407f014811a016812e02e9dfe79780029ed80a6188861a14b8516af98f62161883211ba83a1c5810201f8389016c05204680ba029800298b9dfe32b805a35f8d8204581f698b8bf64559e5e44380ba07fa21e260913a202871604041ff25b8815016c7eeaf9864a3d88c46159805907dc1525f987da03c9c5e17d411b029800204681f636f80a239681fd07dc002029811a07d90e21ab8dbd15bcbf634b41f704680a6014800232b81f63908506186852e23e42030d7875d07dcd1e3748dbe38f8201046c0a6014800215b8d7e36085963958e421848e5a07d9c5e4ae8aea10a84229ac8cb6266919a237859e162811a22b95aa3b1a0e9162ce5639688de5af858a18c8d3231a459f4e5811a4f341f7000856e014859639680a636086123908e5604581f64e593ce253a53e2958a05165c00215b8d8235f80a6014859616792ba2ba9dfe20ec06e33e459f16580a622e8151165c00215b8d8235f80a6014859671792ba2ba9dfe10a806e32b80f25af4597000856e360811635b8d7a029805222e89364e593ce16780f2834a3e2260859515bc0a60008cf223ea57200080a60148a4633c856eaf946af22e9c5e03c460b1ab8b0115bc8ba4ae806d05cca9e51340a7014800202992ba05c8246717a63e15b8e4218387da1618832334847233e456f00080520298172091a63e14b92ba185856eaf9894e3d8417300080a64ae817220e9c5e03c860a39c824a01b96bd182c05205c80023948caa182485733e897a22c483b000817238f805232b860b98b826105cc0a60009c5e01492c220e80f23d840a7274840e05c80a618280020148b1e215875b46490220c98efe1a8869e0538759215c85605c89d2029860a292820934cd83626a982d2c7c00205c8d6e21589d2029860a0458e5601487da33ea0122814a4b10380020148cea94f811639587da2818cf9029c17221580020148a4a39c8a322748b1e0458d3288788666c08d2a029918a34f90323694d330008c4603c87d934bcc0a3694c8f0008c7a95480821048cf92c7c9d205c836200049d305c860e01489d29a286a22044a4b32a8e52a3449d39d18173b018a4a27488560148002180880298fabe63d88a5643a8171295c70e43e4a4b292ac05161c5868b84a4b27488560148002180811698fabe63d88a0646494ce4084a0720ca83a120846e3348a4aa43858782c85868a449d3b0188162158052000abe63d880f231180a229185671fb806e79786a24188566834846683b498334e9021215c0520008cae2158e4238fa8d124dccae3e18b265d348af913a0e6161a389215c052000856f347a649159c5668f88a568f3456715b856690e483b0f48d1e32b97ce8e08c311b6cd7ea1546b30648d31168c52224d457f7279a0268d89a669942df9159f76225a4410a4d9ce274420b3358115014c0020149c6e0a4abe60b7820a1ac42dfaf9ac0671b8d1e0b786023768dd221c8b6228188f6264aa4208ea6ca94997e10b7ebe671b861a14a857d0a4c0020a48d820148e3a39088b20efa1c90a4c0020a486da0b7456b91ba3750b7c2de014800238e8e4232342df000805239081160b788666c0a76212a80010b7c0020148e420459c5e8ae429300080520a48c7a3908e3e38e92ba01782de9549d364e54293014800238e8e420b788b2014800238e8e420b7829238f897a15a805e4e5456b0a4897a0008d7e0148e3a39082de0458e3e2a59c5e15a92025ab96a2277936d0a4c0020a48363360840d0a4c292000805238f8e3a3909c92))) (q (q (ReplayFast.packedGroup 6 0x36c9d563344db35189a966598cea5e04cd31c685061928cd25dd93929a88bd2a208bdab0e9fae9c89729334c71a141864a07186e23318db23349a8936ce6a22f4a8822f6ac3a763a5565119d665044cd33348cea5154dab3ce871a1419d56350976e5d7973aa208bda357d4b2a139721350cf3a1c685061928d426a0944a9a88bd2a208bda038ac3ab2d99f5350cf3a1c6850619281c61b88e9a3508bd2a208bda2688d4a0389ed27ad9fa60ad4d4b508940a33380ee26b4d433348cea5134d2f03a89ad141c71a0718d2e1418d33180818ea75866a6fa853634a9a39141eb6e2ef888aaff88a20ee8506032a8aeb0040cb2ef8fce0788fb643f827a2e989f20324d2f2ef871a07186e234ba9d60a38f3e22883ba3d480ca9ae968534bcbbeaff8f3e22883ba3d480ca14196866a58ceb1e891d5334d956afe995932dd3324ce863e4cd4c8f332983d2f9ccca7e388027d1479f1e795e527de31a3c5a3110d8c3622f99e9e11fa15d071c1c632389f61eb94c6a278666a124c8f9b681c531acca6560438f842844e84641c707194d20719d9a31a838e0d7837e0a386e2323939656f978e5af81ae0b4aa0e3eb88120788782ad64c8f2f394bd31ac35e0e0837e20085121b3c6561d4438f0719d9a0e3871aab2835e0df828e1b394726268c8e5a346cf4d2954a564a882a28953aa00956d0e3c6ce31a9d9a735944a038830661c838e5994c6b1b3a72a73595711b3c6ce071835e0df828eab29d9a1b88cb62f18c6a4da968a591a80258d4c6b0c18c6a51b9896016838d32dc61e0c18c6a51b9896323c0e20e34c6b0b48c432e6a7151b3c1c60d7837e0a3aaca766a72a4d3864a2f19596553a80254f45ff3ce97850e3c5ae06b9eaa310a0890dadf3e3c59f4d0bdc94a98042b73c69ec9071c2b69ac87b20bda6ea71681c6af585fe74f8c02309818a48a927647a92fa49c836a3af838e10191aeb3780e27c642b707189f61ebaaca9c9828e22c82b67359aba04b98de6a380023c5a5b50add6760a386e24389aba56098de6ad82b63b086ce6a3a4de4124c43a87a7ad2becb5663549f79c9aa0a19587521448811215ceaa69142cf63b9a563aa9471074c2d231041c71b88856b0da6ea0b381d227d85fe07191c64b38c4248f49f771691f617f41d327d88569ba82ceb0d86e217f81c607491ce3108f3e69449f72159c5a32da9f117fdd3e9ba8afa2b98ada9bb87b29dda86217f817e0e2485721587ae028860620448571b889f631a885657e96d20b4aaca6328c4276693d5310cb8e323485731a89f65a386e2310a9d60a3921e3eb904621590e2aea9ac9310cdbe4388c4222c4cb71818f465634c8f2779af527dcc6a1b889f6a759cd60a38f3e0008f162bf917a6a849f731a8f3eab289f531ac71ab114c4718180a1310cb2230edc761d58279303c44e7a84be70d884661189ec52d5c3ba634461f5a0861e5a24b1f5eb92c12c0ccce645403300ca2712bfd68a3cf968d2bceb1293597a92b3c5e216f96992acc9c606d85ae3c94a9706d8f25296c3da9df48a32968f3e2284a5bae9996d0eed8e23d183b9295cbbe292d97665c42bb0ae833629280323a291562ff864ea464a5362b9805292c33e2d1810a00880823a24a4737aa3f128ac3da30183ce30a8ebe19f4a076388f5263a48fb23e996927dd46e5e389d363a8eaa69448ab27788a920ecace20e49af2e5ac89202c9ae202475b26c8759162c4ba1624857215abe5266cb0e9de4717977a1a915fc9a61c5423b1be8239159c6fe15942930a4857d0c0c1ea0c0498f08d8ab108bc22e57549832bc8afd25bc956771494f1a38c4124dc4e2479491f060a86923ecf5265c43bb3d498e50ece7622d49fe50bdd02610882f60ee41f793b81f60ec48af2a0a1d122acb8e0578f25228cf52659483b2b28346aef9f6920ccede22a480b175815e06c88f208890ae3e48b56aec469b66093f21a695211c5c82e2e587151fbcf4255147b73d096411d7c8f221889a6437909e247474f1bf80ee1d341db2c381d91d6c1b2ad88f92057ab451d3cb2a3f088a11c5c86270746af3d586ad1c0cac209f46af3ce99c9192c64a56546ab5228f4252346a737999ca94399c51a6d9c266895ca588464b5668f3a563463369f8f3a69c461f3ce968d17dcf3a687412f2e6812d174d8325268585167ccca72a4597740ab4214e458b17485ce517437b0d4858a00e8379162c3520de8c36006803602c855d161c9ca9a145670c187021bc98b5145cbfaa70441303b906d0d8deaa876847285242df7aca6c27f3423b3b08699082ce9a68c41ff27b80e61879f4107dc2fa1f041e71aa86a5076cb964cb414b7aaa1d2225a1d904bcb9e68c411b1c086e9029c00a7b2405b01680e203a9535016d40e03b9345014d3ee5cb4003000805a029811a08e80521848362188405301480a6046805a98b8cb6797800204b823a0768e5a05241db014805a029811a08ea62e32d9e5e04b81da052e6b2077aa92052898d) (ReplayFast.packedGroup 6 0x99c430327a83010b3c00e0daa4aa0b3823a2f3a8820718bda1928cfea0b80e21c29ec66af857b3329a150b3c00e15e836a92aa6b218782ce08e8bce2f48816071880e06b864a268859a038878216fdd6ead643030c09a022759a3515ec00e0daa4aa15e98e216f8306a2081c62f68cfe1bc98be016a8f11bccf3a1c28cc678a9f6115ec00e0da857a16f81c62f686f2a0b4607249939e2a2459f6b09a526a89a1a167978d17ed586016875516fc00e0daa4aa2f3864915ec00e92a8239151c00e92a43930b183890dacc46032431f5ef84b50b6d3da4da87aa4f342cf573989509ec5fa7d6423ba67946d071d25e032c816003c2da00380ca0d481c6360a7363cd41c700380caa6f828e939819a748ac369ac81c61b8827a1c6abd619c865619a8f3614ba64e20487820c6823a9a88bd2a208bda2b6ac3a293a4ee261902645694be0b3831e0da938eadf85be7aa436b4e585bea60916e15e97f90c7d22e48c9cd90b3d2164869cd908ec88a31a945aa42abe608e995663592fa4bd8406157902645b423b03898de0b584060c7a92608e427b032800e939a9be0718bbe19c86563cd852e99388120c68ca200082ce09e88f90b3c5aeaf940cb032800ea698d823cd8efa18181c619b97c9074e59259d40cb1c6800e0b380ca074a8a29a88bd22cfac3a2f6a6e2340936a4f99aaa7e641d3032967696480cb0b3871a071836a074a8a29a88bd22c18b3eb0e8bda032839249785465d78d5e5ce4547014ac250e4c00e9b886e2151805a0e49a426a4a84e68243931d583927b181ae3234757551956a54d8cca3f8454715185fe0389a12692a84e6a645ff550956654c80ea3338fe1151ccc695583bb909a7aa54f40cb5bd80ca2c097627b141d3af9871a0da81d26ad871a0da81c607381d20d383ba31a41d30b386e2af9854656581d269445473d48ca60749a490dac71a0038cf2a28a6a22f482ce5128b3eb0e89a22f6a6e24e5836a14dd39615193425088d4a5028eda14d45474e58a524d3942e505853703b8fe10dad45e016879d0b3e56e003427ba7aa1c1073c8fa657400f071800e181827a073818ea7581be1c69d3619a9e8e58ba5ca09541cf0739792073827a003ac369ac871aaf582ce56694726959aa66ae80e2a548bc69399a7e0da9a1d073c27a003ac361c6abd6073978e3cf93965de976a5d1a9522f1a4e65d680525cb836b05681d9073c00e181827ab0da6b21c683520738536151980263793da2f680e216b8369151c00e181827ab0d871a07385360d488120c6854651b80e216b9ab62f6836b9cd8369151c27a0038606b0d871a0738536204831a101a9ce0b5abd60d486e22cb823a41290523388fbe15180e29c6831d151d44a36f942e4a58bc650545379ac934e540a6b20d495829a888129cd8ada0c6a4ee10185ae40989f5073e6b22ef8dbe3cf81cd141c2d226cab62a1d8fae2ad83210b3c2ce56643bb1c3a56a04f427b0038606204870e07187d1073c9d2b11413f0b49cb21d58395032d9460168785003c00e0d4813e028a4e60df818e19a978e2f3a6b2032413f0038352b0d8bba071813e028a4e60df97b6063819a0a98bd29a8a8822b68a4e93b9322073413f17f800e0d4a6b2028a4e60df818e2f3866a032e6a2a208ada928a4ee2009026ac8400f1c3800e14d850600380ca0eea8a263540cb003a8a2141abf2071871a1418546a5e800e1b880ca6ac996e51aa6baa2b828e3f381e23ed90fe09f8bc299d40cb071871a14185461b887960d3a8ae3f38fb603294525dc827a2ae813e61e40cba2b8b222e4abfe032ab751e5c8a265545471e59591141c00e14185370b1a9d5141c00ea288b56003a8a214dabf614d85060b581c61518f3a513976e7969951151c2d65159ef66564537141800e0b19d56aff8f3e3d4885651845071c68506a71957d141cf3ea6b400f0718d32003871a14181c61b893d253e98ce62996ce57d91d61e997fd141c00e141871a07186e2a5e85365a281c61b88afa2f4a6a2b0e8b062f6a88207186e21518be6497ab7eb094be7016a98e2f9479f1e794492f9e8f2646454754287a21514afb517977e561996233a9a911e7d4265038a523f84787646a84e64a454752d934617887860168cfe2f9953514dd45255e9a865dc995633a966d003c00e0b6e9d619a9bea180818e14d8d2a0719a39003c5061c6800e2be98e29a88bd2a208bda3ceac3a7eb98c25b49cee53f400f141871a071800e0b69672583936656e967e523a6a22f48bda03885e2331ac3a7d188021e79f8d0b6cf3a4d7965a59a95b252180e23a6a6a22f4a8822f6ac3a2688d0258a9faa26b86727559639003c6e2071871a19282da36c8daa19a828e0038cd2068aa4e2dd8b82310925e5a58a921514c43a93834a1b881c62cb8ec245d813e1e8980d0b6cdaa0a3871a1928b2e07186e23ce82da9fc96e90b6cf3a36a828e1c6864a2cb81c61b88d42a93834a0b6a69e65042db0b68c4136ac6e2071871a1928daa)) (q (ReplayFast.packedGroup 6 0x2239ac5104c00e045a8a29c0a9966a6841204b8e9a692889f23c97aa20b8d5aa09488fa65a7022ec800e045a6a22b2a872223838a0e08b829b99b2e19dac9a032488f9c0800ea658bb29a88acaa1ca4fa33f8bd2268a8a2045815a061824e58288165e69c7ea958d46333aa863b6a8e65d7470b939a6a22f48ada08da4ed104c02a9c08a9a4b58412b209649104e702a65888e2a69a26a289a5a20b9a6e9cc955293e9d8e0b48bd233f975203b870a333841244c9f99223e4fa2a699e9222e8365f3a5e65f5457b15e9abe3339a0d15eccc615e48571309d19180e3f6180a3c9212cc06aad48277b6a26a114a28d208c5022089f6610e9f11208c46a10fa32d207dee27d684ce13f85027c89e6e717a2b51ffdfa27de850a1379e769279f311f7c7de8bc84ce8ec47df14084de8a747d72c0991a33299611f4c73a19f47ab003a9291e7c5021429fe9083c20e1f74797060819e1e3c02aa04a4a11e2ccae37547878a984fe809427b09e93ad1dfd8e23558d5263241731e1877e05c89b22719a3505cc1721e1c89e1e189c2272941d1e1c89e50689f2688477f6998a9e2779a2517ee6a22e885f91d5e36a80784f28e4470394e811517fce5a15045cb0f583ce24ca1f116fcefe6e243df7488115082e8427f5418b0b4ab5a16f8fce1ffa7a5041e9d604540473bfabbd00ec4fe8a7402b011803a00a931500ec03a36b802b2aa8029011cf0e4c78dae00edae200ac02a1d5803a3d285c900ec75600a803a483931500ac1060628a9a00e80464a7800e0458106062802a2098c1e2088c020828a1299ea5ee369ac1a95483dd082c04600e929e003810600a8c1e3008d9a4a1ac1a17f4047011877e1d587023ce800e04587023548c1e300803a3668106062881e304820a2859bb233ba24e4ad420b0419286082800e045ac1a46f815e3c5a05d1dfc04673992991d5c106a548189011c046041875600e8c1e30092a64b4800e36692851d5e67a4b440470418c26300803a3af818a00a88263078822242804628492a60038116369a5ee356a5527504047011907e4a64047300803a2428c1e3658c263af818a00a882620880460038116490a47612ba3ba13084da900a076a9081a5082c20a4b2470300e8ac64c246033b8a401041c03a041860236b9315180cf3e4c7410700e8dae4be404b1c3864d00ec106062a9527989b7a041928200a804a011803a003897a0699be2939818a2098822180410704193123048c2e3098c023079162062870253892ca3d5928d1c0c18a2a6802a3078046300800e2f489fe1df4107062802a3078c2630b80463048c0224287024588a0a33b8a9a2f38756041800e1dfcd9e0699b391d5cf564c7410700a803a041881e4a692924a291da4688cc220b92611c0c75606292f24b98a0a4ac882e3008c1233b930a2c4818a207802a00e8a9a2f391b204191ee27580e67e68eda3b9a9da43590da4258f761c0897d1d5cc1e3098c2e3048c022ef91624c4460b2239f8d180d2225eb899e38f8e4e14f45ff9548c1e01184ae150459f63f98f220b98f515ad812584879a64245471e3878a57a4537064ab090cfc2c62ce93a61c6aac24b8a81a207833eaf19ccd14bc84a9819c250c0c59a0c083b5101c4f61328569068c1a2ad240d303486090eec3ba8faa3f637ca3f90eec3ba3858dfe8ff43bb291a3ed0eddb6a3838e2692543033808e3292442cf137a0ad09ec27a14084fe7f7427b7ef850a858426b09a84e6140a1dd09ae14a13da161085c4da8d741d37f29fd21399fbd071e1c611f9eb1032ecf6a888cd5014c0524e5400f0038602032413f2fe84b501dd5a24f9405b0c089da5019482513400f003a4aa0b381d22f380762aa8bd2a2081c695b89a2016813ea6f828e167413f0b381d200388161e18eb23aba88233f8bce044a6a22b68ad62b49d3e7488bd21e5813e2c79e26740804e1bc841e035a74a32e41d3003a4aa01d800e33c81d29ac8f62071826a1e784062538c69074c1d233c82ce2aa800e20581c6203859a1e08f6206b826a31a888a0b4ab5a0388fce3f48fb63e783164e7821509ac5fe0b3413f003a82901dc5460b38f0e00384ba1f5813e2aa80762f38bd29a8a88220581c6203a56e2b69d8e33f81120ee870a09aa6b2939831a93b852e1499026b2ba2b64e6827a37b877e63890661018f72463a32909ac70aa0b936901dc2ce2aa813e1e58f0e00384ba1f5800233c81d21dfa6b2b0da4e6a6f905a20581c674f853614b852689f82b23f78c6a1c280e201d810291483b501ddee27d79f6601d826914dc7563cd413f0b3800e04f8bce2aa8bd2a2081c695b89a27638cfe04483ba1c2a82e14d944904fc2ce33c879600381c620387823d881ae04f8c6a17feac29a98b8276d413f04f915223e45fb2f4a88229343bb0448cfe4d385fa17f94a20ee413f04f834e65747a731389691e1cf369b987851e7ca0663547970d782cea27800e205878714b83811d5c52a0da46f39e8aa050dae6fa) (ReplayFast.packedGroup 6 0x12e86d912ac4ba12a4d3b12e8d39362c4ba6dd4d8712e90f9019c0660454d4f12e8d4d360c4ba5f74d774ea81150c9c4ba0c94d6ba6e8115357c4ba5824d4b12e9cf92d8c4ba2d84d43b08811534fea4e0454d3312eac99340c4ba9b14cf312e9bb933bc4ba49e4b5312e8b5133ac4ba5e84cd712ea659334c4baa294cbb12e8ea1329c4ba4554ca312e9171323cd860454c6b12eabd1311c4baaef43eb12e83e9310c4ba34f4c3312eac1530beb8604549fb27e8115309e9a60454c1f12e9f39304c4ba4624c0312ea5752f9c4ba97d4bc312e9f0d24cc9320454ba3766811505ec17a0454b5b12e9d152b5cd6a0454a8f12e9a292a1c4ba6e04a7f12e9bf524fc4baa864927aa08115248c4ba72443ff12e83fd222c4ba98a488358b81151bec4ba94646f312ea4e9181c606045463335d811514cc532045452b14a8115146c51a04545271498115148c522045419b0668115143c50e0454513144811505fc17e045461f12ea551184c4ba184461712e8615186c4ba18644a712e84a512cc4ba36844af12e8da5104c4ba12c439712e84ad0d1cd8e045431b12e8d990c2c4ba0d142d7acc811509fcd92045422b1bc8115087c8ee2dea799063c20a6ab99be5198bcea65a4faa288a9a5638bde6b097e62f49d8e6849a9a69c8706268818e20ba2069b9831a19c9245063c82e88889a20df83820a3818e093925204584f687441db269882e2e58a62076a4d242790a69c790d20c28a89082daae104821e08e821e6ab841200381162f3a8822f4a8a2192822a187827e27f8da276382d668389266a59a4620ba84e05782090b5da4a8479a12a019a9909fc6326b0422b9a88ada2f3864aa28a882104800e9ac9862a6f91720a3888a6b182d66b09a1269c9a9a1bea3162ea8e9a220421f6aba8826849aaea289a9a6ab9ac224f821e2f489a29a88aca104800e2ec822a07888a60b495ca09f834a2d6834e0e0837e0af828e43395623bf8fb264d892227f992509fcbd2268a8822f3800e04582d203983961e0880e20486e227d859a09f81127a78fba7ad84fe9c2422b24f821e2f489a29a88b064228fae08a88a60b480e6558827e29fa655229cbce563422b432a6a22c18bd22f3822a2298e963cda6e60e0837e254828e2a29541229d7aa2a395420a3837ea44838908ad0ca3eb8f924228bd2268a6a22c182d2039956209f828e1b88ede3b9838a2058a86229815a166822924fc412519421f10494662f489a29a88adaa20a8a22f3841200381160879172763963a521920659e965a58a815e20b80e60c683820df887ea10828e7cb9f7272a84de3b6a8e50c6db2e794a6e5087cbce5639ac29a88bd227f89a22c18ada2b58ad2a20841200381165a0a6b2618a4e6928835293ba3161be815a254893e0c699d606aacae3cda9fab2585a63be8e963ac80c62728cba32f8eea4608f9e08780e6684463318c95ca684492756280e66834887249a9bd21fd60aa27a6da2d8a57634a8c7215f43e3a9c83e108ac88621f8229068c1a204543670d9804d12fdc222e884c212f9c812e8dd2e1339c7127dc66a27d429b8cc9f6e90aa4320a6a4352e4dab21db9955012c35e0d580492d5c08a0dd8946a154b3b00381160568ab69d89fe634a8b23003a0112c7dfca13d9fdd2adc00e2ad867627d4afb2be8abb2ae84f21309e652becb1e13c84da2be4b1f7ee84c2803830e7ed4b032d495f12bee3560c3a1252b1e03a136a3692aede6a1369f1d2adc00e3cd8c7a95480964aeaba12a7e4163b8a465281ca9e281a3f52a7c4c213da3b1180c6022a784de8e794f68f14a9f8dca3563b8a369294c67632091560cd4a47921a3aa137a431281c4de8da41a7092aa1e06949f70e2837e4ae9b76320917d09ac26a88ba15213ba1c927cec4656049eb34d857d00ac02a9f046f300a86f1165c02a165453b00a8539157c02a15748ff00a88fd276c02a6d549d300a9cd9272c02a94849c300aa79d266c02aa62498700aa81125ac02ab2040fb00a80f9253c02a767493300aa61d249c02aa19417b00a81790bfc02a0bf437300a83710aac02a0aa48fb00aa7a10a7c02a0a746cb00a86c9228c02a936488f00a8f051c2c02a362460700aa4a515fc02a30c404f00a804d0e8c57ea659a520e89a563ce84110e8c4120e8857ea65870a591a73255382d29c08bb2003a6a22f48aca285a87268b9932738985515fc3a2104800e0458d562238606423857e330899a218a7322288a9a55748a30e884120038116355888e181908e15f8cc2266886249980ee2a6975915fc4120e8800e0458d5622386064238a9a69e857e2188dfa26646074288ce2181488fa289aa210483a21c2a9969c0a8a22eca732003957259982d23ce9aa69a88a9a2b29a62a1c994e73898710e8c3a2104a4fa17da4fa68643a3a65a4fa6788bd2285a4fa67c800e104a702a658bb29a88acaa1ca4fa1c2a732648963654f834e0b483a2611441393ea702684a7026b0888e4578411223e702)))) (q (q (q (ReplayFast.packedGroup 6 0x2f6800e27d8361075c00e99ea8a22f1803e9c0a9522f38bda2f489a21ba9c6651281d60a68d463968e52505944a7198cce17f9faa3a6857117fd44a03b8f664cd892a23c88622e5a69515cdd8e7e69f7a7d1944613989f67bb429b003a67a2f1a8a200fa7021baa9522f39c662f489a251281d62f69d8e3cd829a15c85fe4d2944603b9f9d17fccce3a695c603b8cb515ccbc69c094150a6cf360a6941235693f90a6cf360a6933650a80ee571429b3338a62356934a50f936603b863e0b48ed2a1441d7298932a4dd937e4de935220b8b960b481d63518d5a3cd9391075c86223ca6963b5875d00fc00e19b8bd2075803e0a68e5a3e942db0b6980a529973257295a50b6d4ae56b95ca5d2429b6cba735075e702a288bdaa5486ea2f1a67aa37866e003a57e8d4924e17fa7361c386729c9835a0e284122ba9d4a075843220082da37f85720a642db57b82da1e880ea33387fd1e8d92263187a258d45ff3679efd053c5fe887403f9a8a95299e8e164aa8df200f8f2205399d5387cd2a31e84ad2b1ce1e13c84da2b18ee68d54e1f387a02a130a00d387ce1e3b98e33130a0391e7e2b23b9879e81284fe8b24e2b8acaa323b9a921388ce2280384de8124e2338784de3b9a071387cee68074e170038bb2352a89e6d284a9384e46e9048eda9074e0b3108c4699184a5328c0ca34c827900ec03a807403f34a8ca1008c03e0089815381c4e68a54dff37f84de133a2ed37fe296140a3ad0cdc07a0228335011c0463cb4df77a984ce7a74df3003a89e35792090b2cc0a0b24deb228837d0b2cc1a0b24bc30df83820228bc1378d00210644032baa7cd0e9c4020e9457b15ea2bd083ce0e0834887221a4e5294c66e2944ddf2699251375c00e6e943bb0f583b934ecd3a003498f023898d328c396003475f2ea875d2ebc9b22eb46db1b6a0b503ec5ca03e4bf30609121270d0d64ab89bb43590aa43290b220b8b96a5381eea05497342fab5924ad44a4cd882e4cc45b736d94d90b2c9c223e8f2d088d5e250e936206e93c5076c6ea0b2a9be939815a0a3a8a29a88bd22f38ada268a4ee06a81da088944a16d95721bbc0e61c1a75516de8a20888bc667f422399e8bc608886ea0b2a9be939808a9a88ada93b8d92076941699e8f429528bce2f1953e2f1a95267c8b969a88ada93b81aa2c1a9be0a38706687a0b63cd8e96a5da6924328ac2a024223076a6a22b6a9be93b81aa2f18bce0dea9521ba82ca0a3822216d8a8a43290b2a058ca255745b799ea549088c1da99e86ea0b2a54a9a88ada93b81aaa6f828e2a290ca42ca816a549441076e67aa6fa4e6022a6a22b6a4ee36481aa2f18bce0de8bd22688b06a54a8a21ba82ca056828e1bb822216d892a509934650e91b646e882e0769ca24948972a388e7e2fc492b375954603989ba08687f69d945b72f19a19088e4e6056a8a22f3a6a22b6a4ee06a86ee0de8bd22688b06a6f828e04b8dde676940e67b88f224a8f9608885b660f492b4288ce224aa9763518e963c7a305377cdde509a70e50e4ddf5748dd72a290ca42ca8165558ca3039a84d1bbd44a55a99fa68ca78669746eb99e800eb2c8ca10b2c2caa2899b10b2d3f62f19986939815a99e8bcea54952666982ca666456765f80e6545411b04686ee15986e927ac9ea7a14dbb7088dba13084de7534dbb74b84ca77a45834e685827ba9f8e163c4427c2458316385827be4567159951d36dc1ea3ff93b25944daf035804d2fbd78a2e1d4ba56e95ca5d543af0eb8b868a385028df4b8713384de8b244ef13b9c7272584f672044ef13b84e61409d4d13bddea13b9d2d135dade7089dea1359c8127fdcde73a8f1e72f45772dc8b6e15d9e4677849035b1a1d682681fa7b04033933803224049eb1399e7d0a9c2be0a9804d162c58a830a7e1264c9ea27f89927b749ff13b84f67b949eb7d29ef21399f7d264c5027cf41d326481d213ca92d264c1d287284fe852462f7a89eaa10d9e9d18ac64e1a1458b31e8dad005e54240b862a18b80162fb8499161c3721d8457778f9e3a2e143bb32789e9001c00645141ff175887a07a830615d41e303982d207a858a0789a7a27b887a2ec81ea0c188f627fa836a8a81fe2b28ad230d903293c83ba189a87a020920115dc8f6a0daa2a27f8ad207f8992a1e8922189819e020a21d078c5863e481e242ca5590e9c3a615d859286e410f21e810d001cf8a0014db306585692eecbba4e84d3717ca26e099464717c936d0eecd3610443b7313a6190bcc6460bc87c10c0c3ba0c08e1a0ed4daf31b8e6936ae3ce81384c68e14da72548bd11e5e4e61ec879521fcbceb01a732003861a9c144bb12e887d27dc4ba27d4b5712e8b552c0c4ba2c04a5312e8a51368c4ba97c41a712e81a5011c4ba0114d9f12ea915212c4ba21241178b181150ecc4ba0ec4d9bae281150aec4ba0ae42f70bd8115003c00e045456f12e856d364c4baa23483b12e8839363c4ba5fc41ff12e81fd2bac4ba2ba46db) (ReplayFast.packedGroup 6 0xaacdaa27aa0310a4cc2212b41d7336a0161339ff1050db5a1399b4504dc61e003412fa43878613684ce7ff405b00392ba04d856e016860e093823212c8be62d885c612e83a20fc8996208829299888de1dd919a21b82a9016d2ba003812e0168aca2dda6a22f0814104bc01204d405b003805a04d88020da808a0dd8b568a1a58204b8d9e1b38f0904bc136003836a02298162fca2862d5805a20092ba3bf8f221958572075a88204b84d115cc05a0da800e2d58efe1958136200808a6058bf28a1856e4ae800217e8e5a783857117ec05a195805a04d8802022a286073436b04d800e016837e9c9a64e20092ba0da8c022d8804a99885fa075a882134d6d613487d65bb45fb0168136003837e300804a9c9a64e147c802073d6d6073436b0038aea30c805a04d836a0df88a2024851e9c9a64e200856e4ae8e563968bd200088de003865a15ccdf65b584d2208889a648436b9c9805a04d800e12c8e5a2f49c5e367802220092ba0da865a5b58a4915bc05a04d800e091871a100452f7178fa504ddc5e04d43a75dd876e5b9436b1c3862904dc00e01dd2ba985405b2059c5e01d800e0da84b22d88a5a1718f2a23e8c7a3188c76016824609382320e883f2237899604d405b003836a12c80769b9837e0228d922968b623ca88fa31e85c671783f2016436b9d19c5e6d092ba003836a15b8aea205932610a952a22c436b0038aea01da6da4ae868a0da867e02282b2205880e0408e5639686b60009e0e208a21a1348df654a889a5c943373b7a3b501dc81631c800e32e80763c8880e717801214ba9be0df8b7615c8cd6b1b897a3968aeaa648ab69998bd2531833601e809200088de37d96a619e83a61ada166133a14115cc07614b837e2df8b76a6f80127178c720038cba3c88d6e15c8aeaa64a6660ae805b17e9dce016882115cc07635b852e0df83560d68b7e76b9c5e31c800e32e8246093823206183a22ad899604d8d6e30285722cd87769a688dd15ce66264e452f00480767178c720038cba3c8808a0dd8676938852e3498d6e960a5b26758ade0009c221338572091824ea9088da0a49c8d15ccd920169dce723452f0038676022801201d9c5e3c88c72b1b897a396a9922f4814315c800104dc292208407731c800e367a81e31c800e12ba3523478d223498d2a30892ba0cfabd6299800e12c8d9e15b849e19e97c204d83560d78816a28880e3a293261838e5a1afa6321ae88762ba81429f3852e000807622caa5a11b84722074077044800e54a8df681f80764e549eb13c84c2805499396084ad1afc6be3b344d3134a22924ac0ca00346cb2c986c9241cdb64ec9365227e416138a0451f7dfa27de84de7cc44a70e0aa0a0d684a505ce8c6088a0a1016c9a205ca4ce01647a3884a18a1e887de10e8a8e858483b31e88270ae861d208e1ae88984ce85648130ac9bf91ffddb21159cdd1e8c7a288447df884a18a1149ec91e8e18a115a2550a1c2861a042bb025808e0e242870a182b91e7cae62b78a7236b475f37f913d0b3dd2a3de85020b3411f0eb811e20887422098452137a2811d0deda1379ef10b3c2ce74a46eb002a2551b8e652a64463f5ec800d15cdc221339c15141cc7a025861d134ece686c9fda13392ba85741d70e881d500ec4d200e84da18f41d715c803e0038506482a21e34aac6e3188c7207545070e8800e3e9800e33c835e2f042db1b882da33c85051a5e8fe59581b657a463f1339ff5171c4b2349a6f231cac6d15cc00e00f86190fcd7ce334429b31090c6382403f003a67a00f880e205860e9a88bd23978e5a0a683f20eb85073b987de1a543f32f0874220e429b00f88169a8800e2f48e5e396829a8bea2190a6ea0a0e282da20e86760a642db1e78e290a6ce12388850a1369d19075dcf23b6aa5104bcbd23968f3500fc03ea288bc699ea7021baa9522f38bd22f681d60a6812e3978e5a15c81de3cd8b8636d80ea3339e9104bc00e04b82da17180ea3339f3e7d18e527d289921428a8679a42db0038b8627d8f369b98b3a3518e522f082d904bc9a2003812e14195c603a80e64cf83f252a8e9a2274507394800e3c3856e1c38d460778426535815a71792ba45682dba958eda0b6429b075a702a288bda2f48bcea5486ea00f86e22f1a67a003829a3c38572204878218f95c6394856e1d7876e141aa0a1eb81de10992ba27a915a314475f7de8eda7e1463f003933e3a681de5258076169a0d515cce5a07795c652589064cf8e9a83e8f1a841429b2f4803e2f1829a3968f36687429b075a702a288bda2f38bc6003829a5c6933e968429b99e8bc61b8a8a29c086eaa548bce07588121e0803e719863e141829a3518f3615c972918fe6da1eb98425ca953a58c8c3a630429b20487820758bcea54a7021ba86e22f1a67a0a68507581950664396de64480e2141429b0758bd22f1800e5cb85c60a68e5287745ff0d38bad0a6c8121e081d62f3a7021ba86e22f1829a15cd53a47596310a6e702)) (q (ReplayFast.packedGroup 6 0x3d8b7609d9d2e74783c6820851a70887621cb99050f1dd5a7518ee267042770038b723cc8a6603da76a2db8271083c00e2dc8d463cc80f6299a76a2db820e09cc5261438d9a35d9401083c7f674b40f721e8b762dc84ba6f6866a19d865e03d800e1e1827208383c609d9d3a74b9d1ea1683c22469b5a146801770887621cb99065bc877a1b9801641543c366597421bf82b2552427721e84ba6f6866a19d865e03d878609c820e0f18d462dd82760f0847a11d844615d89fe32aa62e123dfe26cc43c309d827208380f60039bda197867612e8b762dc8a660f096fa1ae851a70887621b496da77e872e76443c321e84ba6f6866a19d865e03d878609c820e12383c509dc87a12e9bda19a867619780f61e1827208383c600383c21469c2209d848e5c24277003847a11d848e665854e09d9d7275f9afe24388ce75e454f77485ee6c3890e2339dd9123c7f270f43c321e848e1fc9dd26db891a0f0448f35199965c2847a11d848e6df9e166c688ce5f1448f243891a6e19b8e2339ad10f1c00e7659d267689dc27588f1e09d9c221469b6624699960f0d742176908509dc00e2dd8b72121872e1d899065bc877a16a914e41542731e180f66f6865e19d866a21e83ce2dc8a6e2978f0e3cc860683085323229c220f183c27659d267689dc26b39d626d9881a3158e821cb812201a877a416905640da52e459911a950801618d883e3a78d1a345848e09c827629e8ec243b854e152904d0f0dbda19780f619a83c22b88ae61b5800e20743c32dc9bda03d86763cca0c214c83ce29b86060258ade2b28caa0f0420f1e180f60039bda197867619a8a662b88ae608386d61659c228309dea7959d4e76c87f21b4847a11d9e3a7879b25165dbda19a865e083868e1e180f619d862a1659c3518add5a74b9d1e1cb80166f745976f6865e19a820e03d86761659c3d17bddfa299862a77845971a3800e02583ce29987f217b9d9276185321659d7e18ac47a1b445971218ae22b986d62dd8b6e29c8a6a32a9d8a9478d12055859618a45ef1fc872e005a5d9083c78603d800e6f6865e19d866a2dd8b7229985ee7088762083853277a9e567539db276187f21cb90b517bc78603d800e6f6865e19aa0c277a9d4e76c9d861fc85ee7849cdd17bcade2b29b1679788e1083c3ce12e9bda19a867619780f61e1820e121a7920038ade2b29b1623888d60fe85ee92d462b6bf9bc211d88e90f0c8e2235862a0ac87c5083c00e08383c2207c2b204643c32dc8b7612187622999d967499dc276a9d6272d872e11396e25bc8e9a5bb420f121a7920038a6a21b88ce0839b667499da27709d6272d9dba048881a3158e8234483c24058c95083c20e207887624a9b4d207cb722dd84861d89d1e729872e207492b2dc8b7612187621fc887672b9cca734872e24498f521dc7f215284465a6420f74b9d966db9cbe77c9dda111820d21bc92a21b9d2e6db9cbe6c3887677c492b6d99d2672d9b0676e8877048844a4e1486f003887621b9b6121dcb722dd84861d8872e21d87f2729881d21dd6da6279ca61a484766bb486f7479afe72b9d8a08187f278c481f5b0989e1bf82b253a478703d85266b945731e19dd215c9b6d1e1cae22b986d6207886e3c788da1e19b6221d9b4d236dd7273288771cb869262a486f78887866e8481f6d9878676847d72b88ae61b59e227689d727329e163c7877f1a48ee263941a77749dfa7659de26db9cbe2468ee2115973d03ddbda197867619a8ade2b281a60ff88e29ed81a66f6866a19d865e0ff84ba1df80f614284e27749dfa7659de2708891a3b8a53e5cf845672f40f76f6866a19d865e06983fe03d9dea1f587a694f9c210ffcc6e0ff47d76f6866a76c865e7619cde1a48ae22b986d619da0ce78e87fe5b3477f6f686762dc8f3206980f6197866a12e8ae22b99ba26db9b626d99b7e6e587a63c79c2294f86d66d386921df98ca24398e66e18ee23979b8d069c0f66f685060699b6e6e584f66d641a7069a10e74b41a713c850a75340f712e8ade2b287d60698dbaad580f60928a8623841a76f6809612e8ade2b292be23888d60ac81a51f5c5066f647a713784da6e5478701a891a24da5111d5c17e01346bf11e900505ec5e25c240f70f38a722b78aca23688d62a380f605e46bb19e891a1a2de223c79dd119edb6e3c79ba118acb762db8a7203d823e055804d15cc1221e944bb2dd862a0e184ba25485722878a2219eaab236e467b2dca2fa3cc80a118acb6e18a8966aac857212e8a1e70880021379c5518ac50615c45fb70885c71719b6e1309b59171c4da1319d2d15cc4ba2878a222db800e0fb896609f940112ecb6e2b78aca256895e23688d62a38531075c4ba07544d30038c1203241d78a584fe075405b134800e304805aa824143050886515be906a8483862dd8d31139c75613684c68f644d3003883a016892912eccda13681d50fce03613184f28e2421727a82150dde036130a0190dae01e38ca059) (ReplayFast.packedGroup 6 0x358c060f383d6308854236582fe19c8f290bfcc0693e8c1633d83d20f681ea2f38bbe2a6a6a2376a5621f284e206340d717c80d656d8382228a4e60f78ba22f387ca0d184ae1c782fe2c989321b7841e18144af89b82410d1c5f289b810619c838245f8241035e26e17c838204181ea2ef80d614a867645f84b9094cf163c6a265035c5f289b83de2e880d62fe84b61508346090cbbe13640d793e85f2aae8382228a6ce89b83562e0a4e60f78ba207a8bce2efa6a22f48ad22b68cfe094824203584ae1f2818e1368f2e18c86ca138c736046a24237ea421136c1ea12ec18e1a986ae5e544afae5878a15041d70758cd90f1e3a27ca88968ea43c30f183c10fcc95212c43770fc837503bcbfa104405301480ee50580e254f44a3362808e1b8448f3cb8f3619da2faa41448712893f5116cefe31a43cb5f983ca054441b7a79eb61409ec9105cb4a1d085021339f3503bc0524fb80ee4d343ff27284ad0fdc7e200043cb26c89de69a43c70f1a34e10f9f8d0f1c47216343c38baa27a1169ee90eee67a00043b7a278b010cdc4561209ed50b5c2d60cd84e2142a3750cde00e137889d0b5e37e81284da90542770038aea37a42730938bd1083d5c615e87dd069ce12a3184de0cda37905ecee63b7a499050c14221984f213f9c7103ee1d21fea22103dcb9e5fa40c32e589daaa28f2a3cb88ee2df8e9635183865ea815a24b40af19d97b101ce89e9ab8059015c0560038b760df8382197883a015800e19d83c60b5820e002405701c80562dc8a663cb99b26a98f426a840732dd852a02b85060e1405701c8b760e1805602bcc7a8bd4073015850614a4057015865e6f640570159d8609c8b7677a80c2708838694f9cde02b80f676c869214383ca29980163ea9e1a206867603e8c563a0817a1c8a5ce4108f6a3fe911e01c8d062229be502bca6e3268c927939e3a31b83b901cdcde02b8016106841616487fe793807278e417b3a0869224f83ea7939be6326859202b8de234180bd030ddea76180f676c8a660058faa7868b6e2598b762dc848605e872e1d8800e1fd859d015cb6e29980163ea82722598b762dc805694f9c221d8817a74386763cc80c204881a63439dd275c868a6b641a719d800e94f9c2203d806a24683b676583c23c49df9030ca660058faa030405706985962db8a660058faa09c89662dd8b7209d850e708876219d8f3201580c36df9b6e6d8867a1cb991d015cb722dd850e1d89c222b88ae603d86d62db8a660058faa2598f3201580c277488da76840c32b88ae61b5806a24683b603098c9015cb722dd850e1d88a660058faa03d9c223cc857204886ba27f848e015868a0ed83f67fe9d950fdc0562dd850e708801622588920ed85767769df239789e509dc1a61658ae22b980f61b58b6e29980163ea82722598b762dc83f612e854e19d86923cc82761429dd26c3891a62e98ca22583fe15d427729980163ea9b7e19e98ca20b98c1069c5962b88ae603d86d62db8a660058faa09c89662dc86763cc859a2a3854e06980fa1428f1e09d459b03d859a19d8a660058faa2dd8b72003850e708876215c883620b85aa0ed9b6219e872e64b45ab2b88ae61b580167659d6a72f86925b298b21bf82b253c43b7048a52a3df8f8e9508f72b1683b61cb8f1e764459b19d80da0a38ae22b986d629980163ea9b7e7749d727889cca768850a1f58f1e1a4800e32f83c2630891672a459709c9d0d153db661429d9512edd6a1429b610fddcbe1429b4d09cc2720f1cb762dcaab21d84273149820e708827219d82d61379c3d0b5c0f64af8b723cc820e7089d868339dea795872e3c5996d09cc0f68be8681083c52602383ce94f813a2bb83ea2fe8ca61e740f72dd85b1005c0f629980161dd9ae5005c0f62108a669da83ee03d884200380163c38a669da8b6e12e417b1e99dea1389b6d03edba21429e55005ca6603da76a2dd80160838676249401703d884200580f6299a76a2dd866a249401729980f69da8b722db8ade2b282720058f32083800e03e9dbe0f188e503ec0160838a6603da76a2db88be0fb8961005c0fa00580f692f82d605e863a30442d729980f69daa7d22dc82d6003a4ca50042730058a6603d8b7619782721dd838509cc01603e863a03da0822c580f682092be0058a66197a76a2dd8dba249417b2999c2236e877617140fb03d8842005865e29c8a6e1938a6603d8c2e9da401729980f69da820e09ca7d225287762dc82d6003801616680fa4f283f605e93f109cca6603da76a2dc820e0b5800e2db827212ec9620f1cd9a287940109cca6603da76a0fb820f21080f5005c0f60838842299a76a2dd8b7200382d609c9d2674b9d1e753a0c20054273299a76a2dc82d62dda4be149850e77a9d868209c221d8a0ce1cb996d083ca6603da76a2dc8b6e3518f320839d9674983c600382710f1c0f6321850a0ff8ca676f9b65083c0f6210820d09ddba26d89b8e1df9b4d083cd46083800e2dc8f32))) (q (q (ReplayFast.packedGroup 6 0x19b866a29f838a09f8a860008f162818eda6ac40bf12784d2003851e02f9d4a20094761d740bf003804602f84fd174d8da1db98a1147c00e12797b2003a7460c2804602fc6fa311851e02f44d3003870e2bda746134830a12785d2134863d174c6fa0118d3a311851f13685d1134dd0a00398821238a7e9b78a49105e35613da37d080c8fa0808eae3ca420323e870a3cb41cf2ad804b01282020648602068881617b8d7e186404b080819218081a20128bda14a837a105404b068a61601284d2180a73a200837e19581cd012c4d208086020688d7e9cd8049134c1a298586026cb82020dea6e61968b829aaa73a14742031808542134a6da3bf835e08046031818602a65ac05181c606180ac05181c1a21808606189a21d181cda60689d4a180ac06a658625180c1a235f8542752819218445ef5ec81a1080c2029a387ae19994c5121c19203241674178779030c35234f403f00f81662f18bce4d381da99e80c23cda89e3a58486505942e4da93de6ba8fca33897aaa289449030cbc62f3934e076a67a35b8d7a4fd941650b936a47282d217b8a12a5b89da512946e3ca8b9620b87063a5a6920a380c226645ef076936a0b48bc6505a67a50b94422aa944a20b874e4e5416b3428169174d7c28d445630a7828905ac56205a45c766293e2664961665e95ca544403f00f946d16cc87a1e445ab2a18519167ca42000459b9c08001165c0820fe8bf618745930358bdd15ec67615e81d1163c67615e858b8879b0205084a915ec676717a6150fdc3f636c45778ab84c238145730d79c5e4b641a718c8d7201d805a35b862634a8fa618c407734a8632069824e01d454f2b78d1e26380164ed41a72f48d7235b805ab01417f069a8c63b984de8de4073af9800e22c8ab601c817e35297b114ac0da782a882014450f04c82a5142c08a605430b0c28269140e5ea1ce86850c2c30a18444ff0c28f3610344f34d589063d082210c2c27a012d7b204e830a5ec813a33c86f21388802012a55d139ccde23d81dd138c7d220344db2dd835e3824473752813a0c241e3078aa5e11c9f027b8447311c8e9112ec24618444af280900911bcafe59d41d730481d5107c41292386fa991440731c83190decda6016431b34a831905cc00a05c436b2eaa8ea23c8b5d0d1c3467b0a47a225a4810d1c3467e2889a91f434722486090cde18a13da1690c2c85e13b83090accbfa36242ab13d84de849427f0aa827d0a1cd8a0ac8a522ff82850b0dd4a14f8d8a2a18c820b043231309f350c1e12e130a1350b0c6020aa84062158a9d09fe39e09fa4010aae39e13d84c28ee427f137a37109cc4e60da4243090a22e87784f27f74243090850a2c7424387284fa7f44217031a66507fcdaa08582a9012c656003a7260df8da23068049078ea5e11b833505fcd7e0164007313891a0018d6504bc13a0c2403b04b8dfa00e40fb3488f09035cde6b0180d603e8bce56540fb03599c603e8306379ac0603596aa932a996686946e03985e605f968a939837a0fb86267aa417f0358de6b01a99651ba4ca6869796078882a27e9a7903ecde6b0180d605f80faa209a1903ec0d6379ac065e580fa2a99aa103ec0d6379ac060c180fa51b80e621e95c103ec90a93e8a9aa289d8e6869a7a6a882c220b828e03e82720e2417f03599c5041c15aa4140d73798f56b0180d6330a88266140d70358de6b0186ae0418d6a0fb827e1c0a4ca2498fe63cd41070358f561ab97e604193f617c8ad69ee8241041c1ea3d58de6b0180d64a8810658983529398bd2350817ea2089d229341075f98f5607f99b2379ac062f3952627882d20418a0a66180e620b883226b41072f39526ac08b2e04180e25c341ff379ac062a986ad041d9a60b483223eb8dc2a2a40d7379ac061ab8f560358e9604181fe5f98d56939962609093f605789e220299a62829986a398aa666c4243379ac063d5a4fa2a6a8a20e2998666999b20a38ddd07fc1063d58de6b01a4ca6618bce939a99654996264fd81fe20a99a5041c0d6379ac061ab8f56090a4ca6618bce041a9960609526a2793f60ed81fe039990a17599a61749626a6f837a19d8415090ce965f98d560568de6b018f5609093f693ea8a22f4998666c89a2a3942435f98d560568de6b018f56a28a88266c980a66140d7379ac061ab8f2a3cd8efa3bf80d69938242b1ba93a31eaa5609c8625090c0d61ab81063cd40d7379ac063d586ae090a4ca6618bce939aba2a659526589828e4fd91d203542433ca8efa3cdac6ea4e8c7a3ca8efe3528039041cde6369ac05035c1fe66940672ec85f22e883822dd8b8203582fe0ae80d617c85ca0e088a22ec8ba22dd8b820bf806614f8c7a0418676a6583461078632090441f3ca8d950d1ca4234d80b222040672ec85f22e883822dd8b8203582fe0f7a4fa12d8066302834629085890d1cba217c83822e080d62ec8b760bfa0c23cb82410bfdb2a2a49209035c5f20e08b829398ba2041a99689b9d36) (ReplayFast.packedGroup 6 0x1f281d5028c1ce21080a20829b02482814296b420b0028209028c00a028820b9f98611028c84207380a288741cf064884207341e3002840d073c95611c81cb0028611067ca660058fa903fc0fe032419b23780c9060c04682d9b2d05ccb7a3cb40fb00293f603e800a3cd8e962c68af2606961e3f1a89e63f40fb00281aa3cd8e964fd8c162738b8e2c68af22e9981a44480fa3e8951aac685ae5bf411f2de821e3cb815e82d40f726988f22988b0e20ba7c603d40cf79ea096225a09d032c0ce035811e68499220329a062f3953e05c9a1a754a70201441730329a06035818268440cf04780ce05c80d66844173686a95299e99e205c81829c0941604785ce3d09a1ea2799f22f4875a39687e2872418358d817f9c081d905cc0d66849a1a4699a1e3d0811d032c0ca047413716981b622a411f0029985035c00a03540fba8e82e6a6f81ca0a740cf68180cb3d69a1902fc19a1d540af87988ae84440a701e808248240a34828b662dc80a23c08e09028cd7ea8280f901ccc7226440674828da2752405b0028065015d7b23018291011c00ab01403b0028621009c00a185401300287bd003cb820e0400b0038026004800aa98805aa2780a1003c012009800aa98805aa27800e183a746a66803a05d804675284ee217805631086f21404047004803a0618026002860ea98805a00381362a1a5d500ec0129d1860e009800aa98805a0e2866a4824037105830e05f40270e8801300e80120098d4a0034027004a73a00d4013009800a0d7803a00d801200380460c28057015813a49240570d7800e0e59cce8d440477178381009c03aa288bd29a8a8822f38bda2b280262ec8012003a67a0168bc20c2835e8d4841d009c012003802601183f210640472ec80120038382a828b82328403b004800e00e805600e805a004804a01180a1015c37a032404700e8036004800e01188029854047016a67a00286ce9c9403b004863d00dc03a011800aa27803a0048036011800a003ac7a1508dbe11b90e222c81ae0b38dc6085811d00dc80e004803a003827a011800a1d1835e01583d600380362f04057011800a00ea89d011c03a004863e2038bb20039baa0a6403b004800e0168046015a67a01c803a1018c1219f874a0e0403b016a67a0038d8e2ef820a93280120298d1e7028039029cd8e3408dd200e407301680460048d722c88049015c046a828009011c37a002805a0049c5e012880e0d79cce28a80461cf8035011c76219f8f027bf40370028796060801200380a2205a726011849e00d404700280120038a6601187aa8d484e1011c0021359c222548e4211b8dbe43884ce13981ae6eb40370d78c1e2518762199830900cc58ea844013003801200c883a7f1403300484a600340130038d8a2fe87aa0048bce00392ba004871a00d880d004c03200392ba011880e004803700287ae361800e09f8071004c032011880e00380120158d8a3208a864ae88422ad852a6ed8036100a8821f795c6128820e7a59a4e1eca9526a782222629a15011c00e3628c822a1808e4ae8ab60f3880219a86521d4800a14a827600de4ca99e81120834033b35800d009c23a00980e619240272ef820a17d9a19002c00a009883a00340270038026985800e3048009009c00a0038c12000800a01681ce003804602b802600d80a602889f222c8dbe3968e4203880ca2088df606789c608b803269f40a7121800d00dc71a029402700380363018c160f480263088c2a4b8884a47c923a390860e39581024708be207880e2200858102bc046000800e1db800a01681ce2954047000800a01681ce00380461db8a49029c33e2044047002805a0739ab9002c0be0038246011865219b866a210800200290e6892a266790a1f9011c0ae03382464af808e02f8046003824e18388428be80a678291060a18dc69d48b460428aea9318171029e2fa003884218392be02383ce0298402a87822e931855e05c40a74af800e01ca5c21ba8482029427f00287a1093c046028424702f863d05ec17a88ba12a132a13105fc17e0c89f4905fc4de13d9f1d05ec2aa0c140cf003acd202b800e05e826902fc0ae33c800d02bc04602f800e29590e2122827a29fa1b5011db2e02b804600340bf00380be011817d02fc00e02f9aae03382466cb80af3cd800e02b837d091dab22e48d5288b417b0ac8da1033c0be6ab800e033817a05f804a3cd9b2e3ac9a3e35582469cd83ad091cd828a882da98d90128c2417f02f80a105ec00e01180a1033c3ce02f800e2ad884229f82461869d3603385361878d4e320817a05f82d5091c00e29f827e0b0417f02f9aae003861a064817608c82460938d4e15788dea31aa6e1c388025768a4502fc00213f800e13080be1348d8629f848e17483a61bd82d64afa2fa05f865220083990b5c00eb3c82d513fc0be130800e1238b9200044c302f800e2058ab613f427f003866e19a838a2098a862fe87aa09f80023b68a05105c41613784c28f244ff)) (q (ReplayFast.packedGroup 6 0x101841a0788aaa1278b0a04d40a327181e201180de2aa849e2c28b8a35f80a2177815a10685a62a540fb21c8dca2c28b8a00f89dea2e815e44090a2047938226780ca03e882e3519109000c0de000876609540df078804682d8f3605c810626880de4c0a7ca3ab812e05082ca15faa8a0f2414382d817208089626dc85260504107078804682d8f363a581723cb8eee323840603782ba6e4849e2e5812e00f931a103930205d80ca23f81822c28f5a7229a7a0a381062ac41832e58a626ad8b1269a81b60608ac20649582af685fe59d41939f59f162ab418323c836a25d834e43096763e8abda2ab958105dcaf234b8cce6ad412f82d8f3600285f2aed867648240df0a781e2011a0b63cd81820df86660f784163cb8ef63be812e08a84b603782925b540df0df866622182863b2837e0e0808a26180de9cd853904bc1e29f2804503ccb4603240df0ea837e031850d002c00a9c081e1002c02a0028efe0d7820a002a89e89b80420c9400b00aa26e0a48d4a01d800a123875d002c02a01da26e0a48e563968d7a03c81d60028aaa783877603740f32108ca60d18199037c346032407701d819611b408f35f80a228ca9e63cb407f0be821d00ac02a9394077151846d017e1ca7ad847e88a405707a8619014c0520098055014deb60148001015c0de017805631d895605a80f201780de015812e25b406f23880c9015c002037805e01b808e01d8c620158c7a1ac81a692b817607a8bbe2eca4fa9228a16032818e37382061b0807e40c8e02993aa55023c59a01b407706480761ac406f03c803e037805e023819e09d86c28f480ca04b805e037819e8f6a2aa7cf806e25484b2069ac6e31ca3e609098160228c5a84c4243017803e04c83e5067c9523188e5205aec6e06984b1023c0de01789520238c7a60583f605a8e52b1b854e247416b037805e0fd8952023981631e803e09d86c274b80ca247812f28d8001037c3f604b80de00f805e09d9d2d04becd204b805d037c0de03ccbd200040df16780022ef81ea135405f090aca20178d2a03780f205a80560968c76051ac6e0c68b5225082f20678865081db0e7748896778416b03c80de34a805e07a80022ef8a3a28b80cab1baa7231daa521b08e2e06340f3037805e167825a2488e71037c05e099805e3188d2a394ac6e28b8045017c03e22e805e33aaca1017c03e22e853e248a22e03c82e20d9805e0008bb2287a23603285ba03a80de0b7829a0bf85d6081816a81842ff8f8a3ce3428dee21140f309080f200f88ba33aa21d03cc03e0bf84b238780f10d9dd2e0819b6d0bfcc7a00f82fe03cac6e3488f2a15e838903cc2e20178e5209c800228d80ca95180f21b042ff00f8cea22e42f30fd90310b8c8ba0179f3e6c39b1279c82e213a84c688b9ee67c98d2a05184120bc864238742f324e83ba40c92e909dc5d616985ce09d81ea000a67aa5481da2baab0e0f942efa039eb50b8df3e13e9e710b7df068c4820680140539c08bc601442bb01181e282da89e095db3665c40ef7ad9ea65e79ec67b49eca3438e1a059405b03b805a07840ef016838203b8181046c25604641132f38bc62908111046d4d600f405b0e08b7603b835e2ec8b820bf811a0e080ee2f3a6a22cf805a044411b0e282ba0e080ee19a85ca228865e016803e0b794d60318bce9a8a56204640ef0d7835a0e283b20ae850618780ee14f42a70b8815107dc02e04c815101dc5f201dac6d06fe152119a229061c37e2da84d901fdf82913889691a4057237807e032402b05d818606f80561e382a600a405706485f20f383d601583520f583ce0f685f29a381f6985423328f80c907dc23207d42a70d482a60bc41530bb836500fc1522ef803e135c0d606344d32cf80c912ee6f603241673128f1e0598d61014cbce014400b00284b9133c00a13c44cb00285c5130c00a16444a70028571128c00a2b343cb00283c9127c00a97e44870028565046c00a046447300286990bcc00a0bc4197002819511bc00a15a41f700281f5054c00a054441f0029355106c00a1f644170029909103c00a33e440700297e5100c00a1f3439f002839d0fdc00a15643f30029bfd0ebc00a66443a7002999d0e8c00a669439b00295150e5c00a63e437b00296190ddc00a546433f00299a90c8c00a668430f00299ad0c2c00a670430700299950b9c00a5c142db00295110b5c00a54742cf00295210b0c00a54942b3002949d0aac00a640429f00292a10a4c00a1f2428700287c109fc00a609427b002969909dc00a607424f002961d091c00a580423b002962108bc00a5894223002947d087c00a1c7421700299bd083c00a66d420b00292d9073caba2258375068c00a60a989a3d09895050cd6a068851296a40a30288b762da8b8205081ce2558842887835e34c41cf050884209a414321081ce05080a299e800a2e08b7e2da8b762ee812e0d787ca0fd875d073c00a05080a2a328a321844143028a67a255884200283520d783f6) (ReplayFast.packedGroup 6 0x88ca1523258caa2fa8c6e19a866e403a96694b92dd004c0c21028012abca229004c0c211e8466004a19e1cba201004c40a02e8f863e983d20308012082872e70fa23202a84ae889420b8519c2286e92ba02a8e02054ce6a00a40138878082004407f0668001004c0120a9807e05442075b58752030405732a8c6e19a8982087a9660154203060a19a87080c25b5820282385523e9820698b84267ab811a1a881fa87a84761914207154a1ee32b8caa87fa1f64028e02950901a0a186be1a8a1e9080e1ee031aace947a1fe32a8422155a1f61a8a1ea1fc847a09e4183060a1a6afb41830f4820202e805a01e8b16993813a013826a060810206d4203823a1c27ab811a07e8b16993826a06d41ff88ea156119a1cd041c3f27109c321c980c300081060aa80c207dc0d600a40c3030817ea5481e2091839657281e9041c0c200080d600a817e99ea952584840664f81e204181eb0668bd1078c02612e41ab0b18385030c016543405703c80fe0ce40370fb836d00ac002229821600a80360d4a9be939a6a22f4a8a20a3815a2b684d2268a4a20ea80e606a821a1bb8f963e69a923388fb62a2a71269098e203089521ee83ea015acd100ac02a00d400f134800e2f541df07aace1042c1ea042410307a8101076c1ea60541d707a9bc900ec1ea00e41cb07a81c900fc26600f41cf097803d070c26200f40cb032803d06ec23200f40ff03f803d06dc5f200f41af28c803d069ca2e00f419f286803d066ca4200f419708f803d064c24a00f402b00a803d03dcb9a03d418f2c389c1060c3561584117002811505ec5e612841773cd8173002a0b5042c87a042416b21e884d057c87a216414321e885104dc87a33f40cb28980c9038c8b6032409723480c9023c8c6032408b23080c9019c8ce032404b23280c9011cb36032404344b87ea0624037130821600d996a5a080022f3958e2ef818e2aa9a9a9bf978500dc0025a0800a2e8803e2f3958e623879a06b9ac293080e25e140330328a3a00f402728d80c9008c00a309400f28780c9002c00a0039b2e3cb8f363be8efe2d38065003c022304800e00285fa61b80229398045008c00e0028031003dc5e00392ba01240172f38001003c00e0058aea0008bce9f3401700d802600280163cb9d4a04e8459005c00200d80260108052003800a0238d5e0128aea0088be6005a9be9a8808a2b681f6013408f00080360108efe3ca8c72023403700280261629209009c02600d813a0c983b500dc02601083e200980022ec8842177850615b402704d800a00d8142027809614f8c7a0108052b1b8efa3ca866e0098afa2d68ac60d09595050c00a00d853e31e861d009c0260504137002803600080522ae8042003803e93280ca03980d622940374ae8035023cda605a403701080520028f3619d866e035817a21f80365634043000800e023402701480ca951aa72073400f0028042b34800e0098043010832604d800a98541374ae800f002813600a8382a82800e0e28b762da86760118f31050cc7aa9cac6e145827104dc00a074411f99e8001009c13a0ed400b072800a00941131d98051041c1b2a08912e25c90c21f98fa2089408f076803e2f38bc6032a6a22cc8136023966652480e6570408f0418136044a67a2f1a6a22cca6e203281da00f8bcea54808e057811e55c408f00fa6e20329a625579a7a20b80e67549ebe64f8c3602391a5041c136044a67a2f1a6a22cca6e22c18bd226880ca076803e2f3a952050817212181060e9417300f8172057837505ce82242e909221895ca25f833d050c0ca00f8222093837a039841e53641372f181da2f3a95299e8135044e8a204441375aa84c9044c1122f1a67a76380ca0768bcea54813605086aa05c817605787ee55241775568f42555415f00f81b205741739d69569057c82e44a4143032803e0b684720dd839a0b589ba4a541370448bc603281da00f8bcea54a67a04d82da0dd839a317822104dc1122f1a67a03281da00f8bcea5486aa04d8f425519556317956904dd56e5528c5e5564113a5481da0778bc6032803e0398bd204484ce79e412f1ed963d047cbc603295ca21891d261a828e9c99945041e84e20b8c36ab5841e82540fb9019f56225a409037e14a7a781fa81f40a37b4a986879403300ca6d9011c4aa01d829207f401701d829215d40030788046000a6ae3bf84069b685bea27835e4698e9631c8d4635b83f671183fe12780a200f815e60280ca21a8ce6005aa12938858e1998e5a9a388d62b28c1d005cce60fd8d6ea0c80de28397f62b28016b0785a239684bd037cce621aaafe235807a2b286d9028d1a6a2785be9b68efe002896a15e84a6a84408fa82850a9c94003000820e07880de00080462aa849e9f2829e0b289ca02383a22af840603e81e2011a7ca0b289ca46581c2253408f07880460378002105a7ca0a782ca028803e002896a023822e101804226a8412106829201d848a06ea0ca07f82368e940a303780a2))))) (q (q (ReplayFast.packedGroup 6 0x351853e19b86522faa19285ba17e3128f1e2a0872e3a08ea69599b09016c032004805a112847685c405b00c801285a845287140330098062752805a00c802a00185c29a0a251018c0320018136018803200a8066178805a064806a0014067016800600ca682875806601ac0962f58001019c06200c802a0098fa627b81b5018c00601680320188136009a1967f28122004a16a0018fa60228066874a1d6244806a1259c6e878406b01a802686581223e9a515018c00600c802a178806e018801200c802a001805a9a0807e111a18e383a18101fe20a885406f001805a009a21e00c866a1949d0e08183f604d809603880fe079821d018c5ca3188c9e347a38215f405b004805a0159eaa00c802a17880263e981b614f403300c804b2f4800100ccde600980063918e52752853e2fa803201985ea06480b202d81d6018804a9d340631948712100820500cc0263e99d4a0049ea67ad9eaa7a89ece7b29ebe0ad8446313a4ba7ac9136194a5425e78491009c0120018032009805b18b804f013843e112a149013c012495a16900cc0120018032013805a025806285c833204d81d601b4063001805a02580320188332075800604d806f07a8001018c04e9dba14d016e6a2000404f004804e85a845e850404f111843a852404b001809604d8e6e000819a2d081d500cc006009c5aa01640130019e1e0018caa9478006046804e00c8c6e0048caa0128002a598025012cc6e362802a17881b5004c00600c8c6e32a8012012a08a046804e4ae8d8a16a8bea877a196874812631384268658d0e872806212690162ed8f72379ab39018e1ca865a9ee1ca86b687340330018caa00ca14a018a1c611aa62e7aa406300c9c2a70b800632a8fee6c5a62e10a9eaa01380d2023ac3a03a807d00cc00632a8032012a62e013404b3fb800500cc0060129d4a3188caa394802aa4785e200c8001017c11e00a404f24081c1012c05a012852e09a404b012805a0018fee32a81b698b80de118845e7ac404b0018caab1980120019b1e0168fee32a83d2012835e957a6422238c66318826a06d80de17685ae09f8462571404b00480066c7805a3fba64e09a81b603783e6118805e7ae401378780070018062004836201b925a0129b5207f808202980ba0f49d4a482813a0138a72041812a02a404b018801201b925a0d880060128fa688780ae1199c1a705807a02e83d206d80be22881020cb828a0cc832a1a7a8f902bc0128878fa60d8806201b925a02e83d206f800686c9b5208181fe1ca80be03082829c9406f1138436857404b0128109017c0c21c98181012c10e004c00603c804a01792ba31e80123e98cee3298119004e0c208186a280f80ca004405f01280f2001806e017880632b89b6ab38206146a62e046405f01b804a03c8006017805a1469b52081405f01b804a03c8062001805e02b853e0468146409a51e0318c0a0ababed02bc51a19b80ee11fa256897a1f6054a1b101bc00619a81863e9404b03c806200183be01b804a13d8336113a255012c00601880f201b866e02b83be19a838e052844e85ba18a3868152012a165054c72e3438165052e256861a1f6016851a86c854a1cba00aa5c406f01b866e02b83be4ae8c7a19a8ca60e3a0c2052844e7f6a1b287d8122152872e445414b85b9fc28598e8209b81221cb863640f902e3e2905605885da1dc40f3194800502be192113a25d01bc06e11f8c0d01be1861129ec5018c006876806e9e2a16a110a14a19ba1e603c8fa6865814a4ae9fca19a8652048a112870a9ee09b80626c2903e3e28f6e05b82962428a7671a80ad052c44285280f28658fa619ba1e630fa1ca8778d0e3c78652870a9ee3a081661de8cc69b5406f70a9c2e001808201b86a208180f20d880ba04a80aa042810f71781d1042c52201640ab48280aa05440f3aac8059031c0c6ab3aabe1b18806054819e00a406f020a1ca0019e5e3e190260d8811a878806e4aeaab219ba1de201a9ee8798d0a0594083001869e1949e5e0d8406f10b8596210814a01b80f20874007a9f8006015d2ba016404b1468059001c006876a1c61209eaa115a16a02e812a2018006876a1c61209eaa115a16a02e812a3998029001ea7e015810e01284f611e844e38681c685c80ba020812a00a8152885819206b8d0a7f3aa9e001a205020ea7e012847a0718082113a17202e9c3670e810204280f2055804a11eaa7e071844e85c80ba020810204280f210c82ea9d3404b015810ea9fa20e1fc84761119ec686180ba10a808232b8806054a25a00a804a065819206ba09e7f6aa9e07ca245012ccae05480ba7139c52040810a012815732c82ea797410f884847a89540cb0f4853204680ba0fe808216183722de8efe055804e0a8810204381ce03281ba92d41530c08151015e20211ea229004d02608080c2004a0921cba085004c2020818f863e98dd6030a9ee004979e04681fa11d847e11881c2082a1b28518056867420b1cb8126880a22a) (ReplayFast.packedGroup 5 0x880866b586760059d49001c0022f380062fb80060758f1a0ada1de03987fa0ac401b000808ea28800a0118bd22f3808200c804a01c806e14481d600a802e008801e00680366b583c61cb866603e402f0008bce07580263c6acea0ad402b0008032020804a023808609480271cc8db60334013000808e2f3804a07580320208732018805600f9e82068400b000808e2f3804a00480520728009004c04e009400b0138002023815aa288bd2268a6a22c1800a017802a2b28bce0128f161db805a0df82be076802e04c81de028801219d826900ac04e0008032012802a0c1830e0c283223b7a955017c04e000a6a22b280322ec804a173a1ca1d987e21fd8062873a1c619a807a985404b000808a012404f035805d00ac04e00a408f0788029022c19a00a408705d8029020c17e00a407f05c8029008c02200a407b81980c101dc7220e74073397802901bce5a00a406b38f8029019ce5200a405b0d780c1015c7220a4403f03980ea019403ba8480c100de89e030401fa278291006c7820458075003c00e0068c7625280360db801e026aa129cb814e07d401b015803a31f85b200daa12015803a16c8c7e00dabb60e1835aa419d0e0038542a6f803e2f38bb249a80760a484b6302805a00680861b1806a01b8dee00aa67aa548e5e10a83c21a595be52f974625c975901be06a83f81ee7e4406b7e5a06e07ba101016cc7e0dba67a13040370248035015c00e06d81a615083dea82838a12d809a2fe836d00ec00e7318046150803e016803a015405b731803e0d78d4200e8141015c14205a801e04f404702483ee050403f00382f64828092a288141005e89e6cb831d003c00e9daabd6003a76a321809e0db804657f86620e49cd61468292081400f000800e000a67a04d8c86027800200f8056321809e057805a3ad800299e802a00581d600e806a01b80ea03994b63ce94b901be67a00a817a7d1406b99e802a3328cc25e28f4a0b9403b99e8039019d4ba1da82b1016cc86027815e7318001015c1a62f5404fa5483222f3817e0b3912e08e403f1348b320574033a548029009c07a077802e076401300283f601c400700480263e98032036804e0168006015844a85da166860821200f92ba19ba18a194a192389815285b405700c804e016866a015400700c804e016866a001805701580639c980c1015c02601680320138652a7b400700c804e004844a00180568624007004800600c804e016866a8428026859a176)) (ReplayFast.packedGroup 4 0xd600480022f38082524801a000808e001800a2f282c60138b3200e8aa23ae800e1c58111002c01a004800a001800202380820128026005828e00e83860d2801d005c022039802a005965d00acf421c183125984027013804a039807eaed968a59196660a387060c4401f000808e01280e60068012002808200c802200785b65984023013812d007cf423bc80f6597401b0048002020822d005c82e0638a89004c04e000808e0028862001804a004801647495ca0a3803a61a83ad005c0120008bce0b04013013804a000808e002801206c89be2f3954ea0890c23e8a5fe52f401306c89be0398b2a010400b00080320e8804e00280020238bce02080320129a2e55789d60398b2a00480761a58189004c04e00280022f3803255782d20238b2a01280e668b8006016803a0a383163ec8ce22a281aa698400b000808200c9655001c0020238bce0128bd2a28800a0118006004807207582ed004c006000808e2f3808200c804a1cc81d60f94007013800200283de00c8006a8085222f4806a019807e0238bce01281d6006a8a2011a6a22b280822ec87320098f160289efe3a1a5ea0044007006800a00083de9a88aca023808200c8bb20128006)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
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
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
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
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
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
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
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
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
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
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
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
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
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
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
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
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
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
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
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
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  intro h16 h63 h64 h78 h80 h84 h87 h90 h94 h110 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33382 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),(zp false [5,17,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z936,(zp true [7,35,41] [] 0 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z936⟩,⟨Z1656,(R (R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1656,Z1656⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,30] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 47 1 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1113,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1113,Z1113⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2680 u84 84) u124 124),(zp false [20,33] [46] 0 1 (by decide)),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z363,(zp true [14,47] [32] 0 1 (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z363⟩,⟨Z1241,(zp true [14,28,31] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2078,(zp true [35,47,55] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2847,(zp false [30,51] [46] 0 1 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z559,(R (R (zp true [47,62] [16] 1 0 (by decide)) u63 63) u127 127),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z559⟩,⟨Z1431,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨(R u107 Z2241 107),(zp false [3,24] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 24 5 (by decide)),(zp false [5,23,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z993,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z993⟩,⟨Z1756,(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.1,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 3 (by decide)),(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.2.2.1⟩,⟨(R Z1146 u94 94),(zp true [11,37,55] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1975,(zp true [28,41,55] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2731,(zp false [23,39] [46] 0 1 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z389,(zp true [21,37] [32] 0 1 (by decide)),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),Z389⟩,⟨(R u90 Z1284 90),(zp true [14,37,61] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2095,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),Z2095,Z2095⟩,⟨Z2870,(zp false [51,54] [46] 0 1 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z615,(zp true [7,11,55] [] 0 0 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z615⟩,⟨Z1506,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1506,Z1506⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 Z3277 64),(zp false [3,23,39] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 4 (by decide)),(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.2.2⟩,⟨Z1009,(zp true [11,14,35] [] 0 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z1009⟩,⟨Z1840,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1840,Z1840⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z282 78),(zb 59 3 (by decide)),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z282 78)⟩,⟨Z1163,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1163,Z1163⟩,⟨Z2026,(zp true [31,35,61] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2775,(zp false [24,51] [46] 0 1 (by decide)),Z2775,Z2775⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,55] [32] 0 1 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2175,(zp true [41,47,55] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk49.2.2.2.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(zp false [20,27,57] [] 0 0 (by decide)),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1572,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨bk109.2.1.2.1.1,(zp false [5,33] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3375,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 5 (by decide)),(zp false [6,18,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1097,(zp true [11,21,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1879,(zp true [26,35,61] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2645,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2645,Z2645⟩⟩,⟨⟨Z333,(zp true [7,61] [16] 1 0 (by decide)),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Z333⟩,⟨Z1212,(zp true [14,21,38] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2057,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z2057,Z2057⟩,⟨(R Z2812 u63 63),(zp false [27,57] [40] 1 0 (by decide)),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [37,41] [32] 0 1 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u78 Z503 78)⟩,⟨Z1401,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1401,Z1401⟩,⟨bk43.1.2.1.2.2.1,(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(zp false [23,24,54] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (zp true [21,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R Z2457 u16 16),(zp false [6,24] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 3 (by decide)),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z959,(zp true [7,35,61] [] 0 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z959⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,53] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 47 5 (by decide)),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1124,(zp true [11,31,37] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1956,(zp true [28,35,38] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.2.1.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z372,(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),Z372⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2083,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z2083,Z2083⟩,⟨(R u64 Z2851 64),(zp false [33,39] [40] 1 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [55,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z586 u16 16)⟩,⟨(R u90 Z1442 90),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3169 64),(zp false [3,18,53] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 26 4 (by decide)),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z997,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z997⟩,⟨Z1779,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1779,Z1779⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 3 (by decide)),(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.2.2.1.1.1⟩,⟨Z1151,(zp true [11,38,55] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1985,(zp true [28,47,55] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2749,(zp false [23,53] [46] 0 1 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z398,(zp true [21,61] [32] 0 1 (by decide)),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),Z398⟩,⟨(R u90 Z1335 90),(zp true [14,38,61] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2099,(R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z2099,Z2099⟩,⟨Z2878,(zp false [53,54] [46] 0 1 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(zp false [18,51,54] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1513 u94 94),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.2.2.1,(zp false [5,18] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3281 64),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 35 2 (by decide)),(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.1.2.2.1.1⟩,⟨Z1064,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u127 127),(zp false [39,53,54] [] 0 0 (by decide)),Z1064⟩,⟨Z1850,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u124 124),Z1850,Z1850⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z288 78),(m.conC 7 (by decide)),(R (R (zp false [15,18,57] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z288 78)⟩,⟨Z1167,(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z2044,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z2044,Z2044⟩,⟨Z2780,(zp false [24,57] [40] 1 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R Z483 u26 26),(zp true [31,41] [32] 0 1 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z483 u26 26)⟩,⟨Z1362,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u124 124),Z1362,Z1362⟩,⟨Z2179,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z2179,Z2179⟩,⟨Z2942,(zp false [3,6,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z746 u16 16)⟩,⟨Z1577,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1577,Z1577⟩,⟨bk45.2.2.1.1.2.2,(zp false [5,51] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3392,(zp false [3,30,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 2 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1101,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u63 63) u127 127),Z1101,Z1101⟩,⟨Z1883,(zp true [26,47,55] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2649,(zp false [18,39] [40] 1 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1216,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1216,Z1216⟩,⟨Z2061,(zp true [35,37,47] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R (R Z2835 u87 87) u127 127),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [37,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.1⟩,⟨Z1409,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,5] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3053 64),(R (R (zp false [3,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3464,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 2 (by decide)),(zp false [5,20,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R (R Z983 u84 84) u87 87),(zp true [7,37,55] [] 0 0 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 0 (by decide)),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk1.2.2.1.1.2.2⟩,⟨Z1131,(zp true [11,31,61] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1965,(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.2,(zp false [23,24] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z377 u16 16)⟩,⟨(R (R Z1252 u84 84) u87 87),(zp true [14,31,61] [] 0 0 (by decide)),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2087,(zp true [37,38,47] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨(R u64 Z2855 64),(zp false [33,57] [40] 1 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [61,62] [16] 1 0 (by decide)) u63 63) u127 127),(zp false [18,24,39] [] 0 0 (by decide)),(R Z590 u16 16)⟩,⟨Z1466,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,51] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3189,(zp false [3,20,27] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 29 4 (by decide)),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1001,(zp true [7,55,61] [] 0 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z1001⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u87 87) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u80 80),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 57 1 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z268 u14 14)⟩,⟨Z1155,(zp true [11,41,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R Z1993 u110 110),(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2756,(zp false [24,27] [40] 1 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1342 90),(zp true [14,41,61] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2887 u128 128),(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(zp false [20,23,33] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨(R Z1517 u94 94),(R (R (zp true [19,41,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.2.1,(zp false [5,24] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3318,(zp false [3,27,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,(zb 37 1 (by decide)),(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z88⟩,⟨Z1077,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1077,Z1077⟩,⟨Z1859,(zp true [26,28,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z293 78),(zp true [7,31] [32] 0 1 (by decide)),(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u78 Z293 78)⟩,⟨Z1203,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1203,Z1203⟩,⟨Z2049,(zp true [31,38,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2784,(zp false [27,33] [40] 1 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [31,62] [16] 1 0 (by decide)) u63 63) u127 127),(zp false [17,20,53] [] 0 0 (by decide)),(R u90 Z488 90)⟩,⟨Z1391,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),Z1391,Z1391⟩,⟨(R Z2203 u110 110),(R (R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2970 u26 26),(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z750,(zp true [7,21,38] [] 0 0 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),Z750⟩,⟨Z1584,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨Z2382,(zp false [5,57] [40] 1 0 (by decide)),Z2382,Z2382⟩,⟨Z3399,(zp false [3,51,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,(zb 42 1 (by decide)),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z158⟩,⟨Z1105,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1105,Z1105⟩,⟨Z1887,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1887,Z1887⟩,⟨Z2654,(zp false [18,53] [46] 0 1 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R Z351 u87 87),(zp true [11,37] [32] 0 1 (by decide)),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1220,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1220,Z1220⟩,⟨Z2065,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z2065,Z2065⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [41,47] [32] 0 1 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨Z1413,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [3,15] [40] 0 0 (by decide)) u16 16) u80 80),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3067,(zp false [3,17,27] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R Z904 u26 26),(zp true [7,31,37] [] 0 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z904 u26 26)⟩,⟨(R u64 Z1629 64),(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3493,(zp false [5,17,20] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 1 (by decide)),(zp false [5,23,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z988 u87 87),(zp true [7,38,47] [] 0 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R Z988 u87 87)⟩,⟨Z1745,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),Z1745,Z1745⟩,⟨(R u113 Z2521 113),(R (R (zp false [15,24] [46] 0 1 (by decide)) u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 51 5 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.1.2⟩,⟨Z1140,(zp true [11,35,55] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1969,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1969,Z1969⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z382,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z382⟩,⟨(R Z1278 u26 26),(zp true [14,35,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2091,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z2091,Z2091⟩,⟨Z2859,(zp false [39,53] [46] 0 1 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z611,(zp true [7,11,35] [] 0 0 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z611⟩,⟨Z1475,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Z1475,Z1475⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,57] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R Z3209 u94 94) u110 110),(zp false [3,20,51] [] 0 0 (by decide)),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 0 (by decide)),(zp false [5,51,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1005,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z1005⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(m.conC 2 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),(R Z273 u14 14)⟩,⟨Z1159,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1159,Z1159⟩,⟨Z2017,(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z2017,Z2017⟩,⟨Z2768,(zp false [24,33] [40] 1 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u87 87) u127 127),(zp false [17,18,27] [] 0 0 (by decide)),bk1.2.2.2.1.2.1⟩,⟨(R u90 Z1349 90),(zp true [14,47,61] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [38,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2891 u128 128),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),(zp false [20,23,57] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3328,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 38 0 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1093,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1093,Z1093⟩,⟨Z1870,(zp true [26,31,37] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,24] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zp true [7,55] [32] 0 1 (by decide)),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z309⟩,⟨Z1208,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1208,Z1208⟩,⟨Z2053,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z2053,Z2053⟩,⟨(R Z2808 u63 63),(zp false [27,53] [40] 1 0 (by decide)),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [35,55] [32] 0 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1395,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),Z1395,Z1395⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u90 Z2990 90),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(zp false [20,51,53] [] 0 0 (by decide)),(R Z774 u80 80)⟩,⟨Z1601,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3433,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,(zb 44 2 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z164⟩,⟨Z1109,(zp true [11,26,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk45.1.1.2.2.1,(zp true [28,31,35] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2676 u84 84) u124 124),(zp false [20,23] [46] 0 1 (by decide)),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z356,(zp true [11,61] [16] 1 0 (by decide)),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),Z356⟩,⟨Z1224,(zp true [14,26,47] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨Z2069,(R (R (zp true [35,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z2069,Z2069⟩,⟨Z2843,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [47,55] [32] 0 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1421,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z908 u26 26),(zp true [7,31,61] [] 0 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),(R Z908 u26 26)⟩,⟨Z1636,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1636,Z1636⟩,⟨(R u49 Z2505 49),(zp false [9,18] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(zp false [5,17,30] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 0 (by decide)),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z941,(zp true [7,35,47] [] 0 0 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),Z941⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,33] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z189,(zb 47 2 (by decide)),(zp false [6,53,57] [] 0 0 (by decide)),Z189⟩,⟨Z1114,(zp true [11,28,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1939,(zp true [28,31,61] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2681,(zp false [20,39] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z365,(zp true [14,55] [16] 1 0 (by decide)),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),Z365⟩,⟨Z1242,(zp true [14,28,35] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z2079,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z2079,Z2079⟩,⟨(R u64 Z2848 64),(zp false [30,53] [46] 0 1 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z565,(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),(zp false [18,20,39] [] 0 0 (by decide)),Z565⟩,⟨Z1432,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u124 124),Z1432,Z1432⟩,⟨Z2242,(zp false [3,27] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨bk109.2.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 0 (by decide)),(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z994,(zp true [7,41,61] [] 0 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z994⟩,⟨Z1768,(R (R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1768,Z1768⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 4 (by decide)),(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.2.2.2⟩,⟨(R Z1147 u94 94),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1979,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1979,Z1979⟩,⟨Z2734,(zp false [23,51] [40] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z391,(zp true [21,55] [32] 0 1 (by decide)),(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),Z391⟩,⟨(R u90 Z1286 90),(R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2096,(zp true [37,55,61] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2872,(zp false [51,57] [40] 1 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z617 u80 80)⟩,⟨Z1507,(R (R (R (zp true [19,37,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1507,Z1507⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,17] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3278 64),(zp false [3,23,51] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 5 (by decide)),(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.1⟩,⟨Z1042,(zp true [11,14,55] [] 0 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z1042⟩,⟨Z1841,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u87 87) u124 124),Z1841,Z1841⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z284 78),(zb 59 5 (by decide)),(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1164,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1164,Z1164⟩,⟨Z2032,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z2032,Z2032⟩,⟨Z2776,(zp false [24,53] [40] 1 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u127 127),(zp false [17,18,54] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2176,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1573,(R (R (R (zp true [19,55,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [5,39] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3376,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 39 2 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1098,(zp true [11,21,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1880,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1880,Z1880⟩,⟨Z2646,(zp false [18,30] [46] 0 1 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z335,(zp true [7,61] [32] 0 1 (by decide)),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),Z335⟩,⟨Z1213,(zp true [14,21,41] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2058,(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z2058,Z2058⟩,⟨Z2816,(zp false [27,57] [46] 0 1 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [37,55] [32] 0 1 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1404,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R (R (zp true [55,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1621 u127 127),(zp true [21,38,41] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [6,24] [46] 0 1 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3460,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 5 (by decide)),(zp false [5,20,30] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z960,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z960⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 48 0 (by decide)),(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z193 u84 84)⟩,⟨Z1125,(zp true [11,31,38] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1959,(zp true [28,35,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.1.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R (R Z1249 u84 84) u87 87),(zp true [14,31,37] [] 0 0 (by decide)),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2084,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),Z2084,Z2084⟩,⟨Z2852,(zp false [33,51] [40] 1 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(zp false [18,23,51] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨Z1445,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1445,Z1445⟩,⟨bk43.2.1.2.1.1,(zp false [3,30] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3171 64),(zp false [3,18,54] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 29 0 (by decide)),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z998,(zp true [7,47,61] [] 0 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z998⟩,⟨Z1780,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1780,Z1780⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z244,(zb 54 5 (by decide)),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),Z244⟩,⟨Z1152,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨Z1988,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1988,Z1988⟩,⟨Z2750,(zp false [23,54] [46] 0 1 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [21,62] [16] 1 0 (by decide)) u63 63) u127 127),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1336 90),(R (R (zp true [14,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2100,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z2100,Z2100⟩,⟨Z2879,(zp false [53,57] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,14,31] [] 0 0 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1514 u94 94),(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,20] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3282 64),(zp false [3,24,30] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 3 (by decide)),(R (R (zp false [6,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.1.2.2⟩,⟨Z1065,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),(zp false [51,53,54] [] 0 0 (by decide)),Z1065⟩,⟨Z1853,(R (R (R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u87 87) u124 124) u127 127),Z1853,Z1853⟩,⟨bk49.2.1.1.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z289,(m.conC 6 (by decide)),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),Z289⟩,⟨Z1168,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1168,Z1168⟩,⟨Z2046,(zp true [31,37,61] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2781,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [31,55] [32] 0 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨Z1371,(R (R (R (zp true [19,21,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1371,Z1371⟩,⟨Z2197,(zp true [41,55,61] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z2946,(zp false [3,6,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z747 u16 16)⟩,⟨Z1578,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk45.2.1.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3393,(zp false [3,30,54] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,(zb 41 3 (by decide)),(zp false [6,23,57] [] 0 0 (by decide)),Z139⟩,⟨Z1102,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1102,Z1102⟩,⟨Z1884,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1884,Z1884⟩,⟨Z2650,(zp false [18,39] [46] 0 1 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z348,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),Z348⟩,⟨Z1217,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1217,Z1217⟩,⟨Z2062,(zp true [35,37,55] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R Z2836 u87 87),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [38,55] [16] 1 0 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.2⟩,⟨Z1410,(R (R (R (zp true [19,26,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1410,Z1410⟩,⟨bk107.2.1.1.1.1,(zp false [3,5] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3057 64),(zp false [3,17,18] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,26,61] [] 0 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1625,(R (R (zp true [21,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1625,Z1625⟩,⟨(R (R Z2486 u80 80) u128 128),(zp false [6,30] [46] 0 1 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3488,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 4 (by decide)),(zp false [5,20,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R (R Z984 u84 84) u87 87),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(zp false [27,51,53] [] 0 0 (by decide)),(R (R Z984 u84 84) u87 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 1 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1133,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1133,Z1133⟩,⟨Z1966,(zp true [28,37,55] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z378 u16 16)⟩,⟨(R Z1253 u84 84),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2088,(zp true [37,38,55] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2856,(zp false [33,57] [46] 0 1 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [61,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z591 u16 16)⟩,⟨Z1467,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z3205 u110 110) u128 128),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 29 5 (by decide)),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z1002,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z1002⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 57 2 (by decide)),(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),(R Z269 u14 14)⟩,⟨Z1156,(zp true [11,41,55] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R Z1994 u110 110),(zp true [28,55,61] [] 0 0 (by decide)),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2757,(zp false [24,27] [46] 0 1 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R Z405 u80 80),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1343 90),(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [38,47,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2888 u128 128),(zp false [3,5,20] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,14,61] [] 0 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨Z1521,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1521,Z1521⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,27] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3322,(zp false [3,27,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 37 2 (by decide)),(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.1.2.1.2.2⟩,⟨(R Z1089 u87 87),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1862,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,23] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z296,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),Z296⟩,⟨Z1204,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1204,Z1204⟩,⟨Z2050,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z2050,Z2050⟩,⟨Z2785,(zp false [27,39] [46] 0 1 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),(zp false [17,20,54] [] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1392,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1392,Z1392⟩,⟨(R Z2204 u110 110),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2971 u26 26),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z767,(zp true [7,21,55] [] 0 0 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),Z767⟩,⟨Z1586,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,57] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3417,(zp false [3,51,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,(zb 42 3 (by decide)),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z159⟩,⟨Z1106,(R (R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1106,Z1106⟩,⟨Z1888,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),Z1888,Z1888⟩,⟨Z2660,(zp false [18,54] [46] 0 1 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u87 87),(zp true [11,41] [32] 0 1 (by decide)),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1221,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1221,Z1221⟩,⟨Z2066,(zp true [35,38,47] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2840,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [41,55] [32] 0 1 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.1⟩,⟨Z1418,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3070 64),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z905 u26 26),(zp true [7,31,38] [] 0 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z905 u26 26)⟩,⟨Z1630,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1630,Z1630⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3495,(zp false [5,17,23] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 2 (by decide)),(zp false [5,23,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z990,(zp true [7,38,55] [] 0 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z990⟩,⟨Z1746,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1746,Z1746⟩,⟨Z2522,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 53 0 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨(R Z1142 u94 94),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1970,(zp true [28,38,55] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z383,(R (R (zp true [19,59] [32] 0 1 (by decide)) u84 84) u124 124),(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z383⟩,⟨(R Z1279 u26 26),(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,(zp true [37,47,55] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨(R u64 Z2860 64),(zp false [39,54] [46] 0 1 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [7,11,37] [] 0 0 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z612 u80 80)⟩,⟨Z1477,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,57] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(zp false [3,20,53] [] 0 0 (by decide)),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 1 (by decide)),(zp false [5,53,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1006,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z1006⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z275 78),(zb 59 0 (by decide)),(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u78 Z275 78)⟩,⟨Z1160,(zp true [11,47,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2018,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z2018,Z2018⟩,⟨Z2769,(zp false [24,33] [46] 0 1 (by decide)),Z2769,Z2769⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.1⟩,⟨(R u90 Z1353 90),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),Z2155,Z2155⟩,⟨(R Z2892 u128 128),(zp false [3,5,51] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u78 Z702 78)⟩,⟨(R Z1541 u26 26),(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,30] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3339,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 1 (by decide)),(zp false [6,17,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R Z1094 u87 87),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1873,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1873,Z1873⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,27] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z310,(R (zp true [7,59] [16] 0 0 (by decide)) u124 124),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Z310⟩,⟨Z1209,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1209,Z1209⟩,⟨Z2054,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z2054,Z2054⟩,⟨(R Z2809 u63 63),(zp false [27,53] [46] 0 1 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(zp false [17,23,51] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1397,(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87) u124 124),Z1397,Z1397⟩,⟨bk43.1.2.2.2.1.2,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2991 90),(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(zp false [20,51,57] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨Z1604,(R (R (zp true [21,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,18] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3434,(zp false [5,9,20] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z174,(zb 44 3 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z174⟩,⟨Z1110,(zp true [11,26,37] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk109.1.1.2.1.1,(zp true [28,31,37] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2677 u84 84),(zp false [20,27] [46] 0 1 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z357,(zp true [11,61] [32] 0 1 (by decide)),(R (R (zp false [15,24,51] [] 0 0 (by decide)) u16 16) u80 80),Z357⟩,⟨Z1225,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1225,Z1225⟩,⟨Z2072,(zp true [35,41,55] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2844,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2844,Z2844⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(zp false [17,51,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1422,(R (R (R (zp true [19,28,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1422,Z1422⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,20] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z926 90),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u63 63) u127 127),(zp false [23,51,53] [] 0 0 (by decide)),(R u90 Z926 90)⟩,⟨(R u64 Z1638 64),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.1.2.1,(zp false [9,20] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3501,(zp false [5,17,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 1 (by decide)),(zp false [5,20,23] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z957,(zp true [7,35,55] [] 0 0 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),Z957⟩,⟨(R (R Z1673 u94 94) u128 128),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,39] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z190 u84 84),(zb 47 3 (by decide)),(R (R (zp false [9,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1115,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨Z1943,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z366,(zp true [14,55] [32] 0 1 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),Z366⟩,⟨Z1243,(zp true [14,28,47] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨Z2080,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z2080,Z2080⟩,⟨(R u64 Z2849 64),(zp false [30,54] [46] 0 1 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z567,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(zp false [18,20,53] [] 0 0 (by decide)),Z567⟩,⟨Z1433,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1433,Z1433⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,27] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3153 u127 127),(zp false [3,18,30] [] 0 0 (by decide)),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 1 (by decide)),(zp false [5,27,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z995,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z995⟩,⟨Z1772,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1772,Z1772⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 53 5 (by decide)),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.2.1.1⟩,⟨Z1149,(zp true [11,37,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1981,(zp true [28,41,61] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2743,(zp false [23,51] [46] 0 1 (by decide)),Z2743,Z2743⟩⟩,⟨⟨Z392,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Z392⟩,⟨(R u90 Z1287 90),(zp true [14,38,55] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2097,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z2097,Z2097⟩,⟨Z2873,(zp false [51,57] [46] 0 1 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z618,(zp true [7,11,61] [] 0 0 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z618⟩,⟨Z1509,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1509,Z1509⟩,⟨(R Z2294 u124 124),(zp false [5,17] [46] 0 1 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 Z3279 64),(zp false [3,23,53] [] 0 0 (by decide)),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 35 0 (by decide)),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.1.2.1⟩,⟨Z1044,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(zp false [39,51,53] [] 0 0 (by decide)),Z1044⟩,⟨Z1847,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),Z1847,Z1847⟩,⟨Z2575,(zp false [17,30] [46] 0 1 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z285,(m.conC 0 (by decide)),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),Z285⟩,⟨Z1165,(zp true [11,55,61] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2038,(zp true [31,37,38] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2777,(zp false [24,54] [40] 1 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z455,(zp true [31,35] [32] 0 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),Z455⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2177,(zp true [41,47,61] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1574,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),Z1574,Z1574⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,39] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3378,(zp false [3,30,33] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 0 (by decide)),(zp false [6,20,30] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1099,(zp true [11,21,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1881,(zp true [26,37,61] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2647,(zp false [18,33] [40] 1 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z341,(R (R (zp true [7,62] [16] 1 0 (by decide)) u63 63) u127 127),(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z341⟩,⟨Z1214,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1214,Z1214⟩,⟨Z2059,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z2059,Z2059⟩,⟨Z2819,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(zp false [17,27,53] [] 0 0 (by decide)),(R u90 Z505 90)⟩,⟨Z1407,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨bk107.1.2.2.2.2.1,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(zp false [23,27,53] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [6,27] [46] 0 1 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3462,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 0 (by decide)),(zp false [5,20,33] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z962,(zp true [7,37,38] [] 0 0 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z962⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z194,(zb 48 2 (by decide)),(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z194⟩,⟨Z1127,(zp true [11,31,41] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1962,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1962,Z1962⟩,⟨bk49.2.1.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R (R Z1250 u84 84) u87 87),(zp true [14,31,38] [] 0 0 (by decide)),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2085,(R (R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z2085,Z2085⟩,⟨Z2853,(zp false [33,53] [40] 1 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R (zp true [59,62] [16] 1 0 (by decide)) u63 63) u124 124) u127 127),(zp false [18,23,57] [] 0 0 (by decide)),(R Z588 u16 16)⟩,⟨(R u90 Z1451 90),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,33] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3173 64),(zp false [3,18,57] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 29 2 (by decide)),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z999,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z999⟩,⟨Z1781,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1781,Z1781⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z247,(m.conC 9 (by decide)),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),Z247⟩,⟨Z1153,(zp true [11,38,61] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R Z1990 u110 110),(zp true [28,47,61] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2754,(zp false [23,57] [40] 1 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z402,(R (R (zp true [21,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),Z402⟩,⟨(R u90 Z1337 90),(zp true [14,41,55] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2101,(zp true [38,41,55] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨Z2882,(zp false [53,57] [46] 0 1 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,14,35] [] 0 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1515 u94 94),(R (R (R (zp true [19,38,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.1.2.1,(zp false [5,23] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3283 64),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 35 5 (by decide)),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.2.1.1⟩,⟨Z1067,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(zp false [51,53,57] [] 0 0 (by decide)),Z1067⟩,⟨Z1856,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1856,Z1856⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 Z290 78),(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z290 78)⟩,⟨Z1201,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1201,Z1201⟩,⟨Z2047,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z2047,Z2047⟩,⟨Z2782,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2782,Z2782⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(zp false [17,20,39] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26)⟩,⟨Z1385,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87),Z1385,Z1385⟩,⟨Z2201,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z2201,Z2201⟩,⟨Z2958,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z748 u16 16)⟩,⟨Z1580,(R (R (R (zp true [21,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1580,Z1580⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,53] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3394,(zp false [3,33,51] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,(zb 41 5 (by decide)),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z141⟩,⟨Z1103,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z1103,Z1103⟩,⟨Z1885,(zp true [26,47,61] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2651,(zp false [18,51] [46] 0 1 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R Z349 u87 87),(zp true [11,31] [32] 0 1 (by decide)),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1218,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1218,Z1218⟩,⟨Z2063,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨(R (R Z2837 u87 87) u127 127),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [38,55] [32] 0 1 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.2.1⟩,⟨Z1411,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1411,Z1411⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,6] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [3,17,20] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1626,(zp true [21,47,55] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,33] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3489,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 5 (by decide)),(zp false [5,23,27] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R (R Z985 u84 84) u87 87),(zp true [7,37,61] [] 0 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R (R Z985 u84 84) u87 87)⟩,⟨Z1731,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 51 3 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk1.2.1.2.2.2.2⟩,⟨Z1134,(zp true [11,35,41] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1967,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1967,Z1967⟩,⟨bk113.2.2.1.1.1,(zp false [23,27] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z379 u16 16)⟩,⟨(R Z1275 u26 26),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2089,(zp true [37,38,61] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨(R u64 Z2857 64),(zp false [39,51] [46] 0 1 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z599,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),(zp false [18,27,51] [] 0 0 (by decide)),Z599⟩,⟨Z1468,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,53] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(zp false [3,20,30] [] 0 0 (by decide)),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 5 (by decide)),(zp false [5,30,53] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1003,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z1003⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z271 u14 14),(zb 57 3 (by decide)),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),(R Z271 u14 14)⟩,⟨Z1157,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1157,Z1157⟩,⟨Z1996,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1996,Z1996⟩,⟨Z2759,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z406,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(zp false [17,18,20] [] 0 0 (by decide)),Z406⟩,⟨(R u90 Z1347 90),(zp true [14,47,55] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2889,(zp false [3,5,23] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u63 63) u127 127),(zp false [20,23,51] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1523,(R (R (R (zp true [19,41,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1523,Z1523⟩,⟨bk109.2.1.1.1.2,(zp false [5,27] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3324,(zp false [3,27,57] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 3 (by decide)),(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.1.2.1.1⟩,⟨(R Z1090 u87 87),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1863,(zp true [26,28,61] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z300,(zp true [7,37] [32] 0 1 (by decide)),(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),Z300⟩,⟨Z1206,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1206,Z1206⟩,⟨Z2051,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z2051,Z2051⟩,⟨Z2786,(zp false [27,51] [40] 1 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z492 78),(zp true [35,37] [32] 0 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u78 Z492 78)⟩,⟨Z1393,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),Z1393,Z1393⟩,⟨(R Z2206 u110 110),(zp true [47,55,61] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z2972 u26 26),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(zp false [20,30,51] [] 0 0 (by decide)),(R Z772 u80 80)⟩,⟨Z1589,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3418,(zp false [3,51,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,(zb 44 0 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z160⟩,⟨Z1107,(zp true [11,26,28] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1889,(R (R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1889,Z1889⟩,⟨Z2666,(zp false [18,57] [40] 1 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z353,(zp true [11,47] [32] 0 1 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80),Z353⟩,⟨Z1222,(R (R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1222,Z1222⟩,⟨Z2067,(zp true [35,38,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2841,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(zp false [17,30,51] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1419,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3076,(zp false [3,17,30] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z906,(zp true [7,31,55] [] 0 0 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z906⟩,⟨(R u64 Z1632 64),(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,53] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3496,(zp false [5,17,27] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 24 3 (by decide)),(zp false [5,23,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z991,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z991⟩,⟨Z1754,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 1 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.2.2⟩,⟨(R Z1143 u94 94),(zp true [11,35,61] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1972,(zp true [28,38,61] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z385,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),Z385⟩,⟨(R u90 Z1281 90),(zp true [14,37,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2093,(zp true [37,47,61] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2867,(zp false [51,53] [40] 1 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,11,38] [] 0 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z613 u80 80)⟩,⟨Z1503,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1503,Z1503⟩,⟨bk107.2.1.2.1.1,(zp false [5,6] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3275 64),(zp false [3,20,54] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 33 2 (by decide)),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z1007,(zp true [11,14,21] [] 0 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z1007⟩,⟨Z1837,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u124 124),Z1837,Z1837⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z276,(zb 59 1 (by decide)),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),Z276⟩,⟨Z1161,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1161,Z1161⟩,⟨Z2020,(zp true [31,35,37] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2771,(zp false [24,39] [40] 1 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [26,62] [32] 0 1 (by decide)) u63 63) u127 127),(zp false [17,18,30] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2172,(R (R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z2172,Z2172⟩,⟨Z2893,(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(zp false [20,27,51] [] 0 0 (by decide)),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3357,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 2 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1095,(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),Z1095,Z1095⟩,⟨Z1875,(zp true [26,35,37] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2626,(zp false [18,27] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z320,(R (zp true [7,59] [32] 0 0 (by decide)) u124 124),(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z320⟩,⟨Z1210,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1210,Z1210⟩,⟨Z2055,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨Z2810,(zp false [27,54] [40] 1 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u90 Z501 90),(zp true [35,61] [32] 0 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),(R u90 Z501 90)⟩,⟨Z1398,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),Z1398,Z1398⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u63 63) u127 127),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u90 Z2992 90),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z776,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(zp false [20,53,57] [] 0 0 (by decide)),Z776⟩,⟨Z1610,(zp true [21,37,38] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,20] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3436,(zp false [5,9,23] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z180,(m.conC 4 (by decide)),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z180⟩,⟨Z1111,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1111,Z1111⟩,⟨bk109.1.1.2.2.1,(zp true [28,31,38] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2678 u84 84) u124 124),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z359,(R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),Z359⟩,⟨Z1226,(zp true [14,26,61] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨Z2076,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z2076,Z2076⟩,⟨(R u64 Z2845 64),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(zp false [17,53,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1423,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,23] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z927 90),(zp true [7,35,37] [] 0 0 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R u90 Z927 90)⟩,⟨(R u64 Z1640 64),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3503,(zp false [5,17,53] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 2 (by decide)),(zp false [5,20,27] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z958,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z958⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨bk113.1.1.2.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z191 u84 84),(m.conC 10 (by decide)),(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1122,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1122,Z1122⟩,⟨Z1955,(zp true [28,35,37] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z369,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Z369⟩,⟨Z1247,(zp true [14,28,61] [] 0 0 (by decide)),Z1247,Z1247⟩,⟨Z2081,(zp true [35,55,61] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2850,(zp false [30,57] [46] 0 1 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z579,(zp true [55,61] [32] 0 1 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),Z579⟩,⟨(R u90 Z1440 90),(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3158,(zp false [3,18,51] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 26 2 (by decide)),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z996,(zp true [7,47,55] [] 0 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z996⟩,⟨Z1778,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1778,Z1778⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [15,51] [40] 1 0 (by decide)) u16 16) u80 80),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 0 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.2.2.2.2⟩,⟨Z1150,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1150,Z1150⟩,⟨Z1982,(R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1982,Z1982⟩,⟨Z2748,(zp false [23,53] [40] 1 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z395,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),Z395⟩,⟨Z1306,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1306,Z1306⟩,⟨Z2098,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),Z2098,Z2098⟩,⟨Z2876,(zp false [53,54] [40] 1 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u63 63) u127 127),(zp false [18,30,51] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1510,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1510,Z1510⟩,⟨bk45.1.2.2.2.2.2,(zp false [5,18] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R u64 Z3280 64),(zp false [3,23,57] [] 0 0 (by decide)),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 35 1 (by decide)),(R (R (zp false [6,15,24] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.2⟩,⟨Z1063,(zp true [11,14,61] [] 0 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z1063⟩,⟨Z1849,(R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1849,Z1849⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z287 78),(m.conC 1 (by decide)),(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z287 78)⟩,⟨Z1166,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1166,Z1166⟩,⟨Z2043,(zp true [31,37,55] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2778,(zp false [24,54] [46] 0 1 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z459,(zp true [31,37] [32] 0 1 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),Z459⟩,⟨Z1360,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1360,Z1360⟩,⟨Z2178,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z2178,Z2178⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z724,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z724⟩,⟨Z1575,(R (R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u63 63) u84 84) u124 124) u127 127),Z1575,Z1575⟩,⟨bk45.2.2.1.1.1,(zp false [5,51] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3380,(zp false [3,30,51] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 1 (by decide)),(zp false [6,20,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1100,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1100,Z1100⟩,⟨Z1882,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨Z2648,(zp false [18,33] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z344,(R (R (zp true [7,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),Z344⟩,⟨Z1215,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u63 63) u127 127),Z1215,Z1215⟩,⟨Z2060,(zp true [35,37,38] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2834 u127 127),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z512,(zp true [37,61] [32] 0 1 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z512⟩,⟨Z1408,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.2,(zp false [27] [40,46] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (zp false [3,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (zp true [21,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,⟨Z3463,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 23 1 (by decide)),(zp false [5,20,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z982,(zp true [7,37,47] [] 0 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z982⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 48 5 (by decide)),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.2.1.2.1.2⟩,⟨Z1128,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1128,Z1128⟩,⟨Z1964,(zp true [28,35,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z376,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z376⟩,⟨(R Z1251 u87 87),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2086,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z2086,Z2086⟩,⟨(R u64 Z2854 64),(zp false [33,53] [46] 0 1 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z589,(R (R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u124 124) u127 127),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z589⟩,⟨(R (R Z1464 u84 84) u124 124),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3176,(zp false [3,20,23] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 29 3 (by decide)),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z1000,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z1000⟩,⟨Z1782,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1782,Z1782⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z263,(zb 57 0 (by decide)),(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Z263⟩,⟨Z1154,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1154,Z1154⟩,⟨(R Z1991 u110 110),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2755,(zp false [23,57] [46] 0 1 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1341 90),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2102,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z2102,Z2102⟩,⟨Z2885,(zp false [54,57] [46] 0 1 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,14,55] [] 0 0 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1516 u94 94),(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(zp false [5,23] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3284 64),(zp false [3,27,33] [] 0 0 (by decide)),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 0 (by decide)),(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.2.1⟩,⟨Z1076,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z1076,Z1076⟩,⟨Z1858,(zp true [26,28,31] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z291 78),(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z291 78)⟩,⟨Z1202,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1202,Z1202⟩,⟨Z2048,(zp true [31,38,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2783,(zp false [27,30] [46] 0 1 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z486 78),(zp true [31,61] [32] 0 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1388,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),Z1388,Z1388⟩,⟨(R Z2202 u110 110),(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2968 u26 26),(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,21,35] [] 0 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z749 u16 16)⟩,⟨Z1583,(R (R (zp true [21,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1583,Z1583⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3395,(zp false [3,33,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z148,(zb 42 0 (by decide)),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z148⟩,⟨Z1104,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z1104,Z1104⟩,⟨Z1886,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1886,Z1886⟩,⟨Z2653,(zp false [18,53] [40] 1 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R Z350 u87 87),(zp true [11,35] [32] 0 1 (by decide)),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1219,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1219,Z1219⟩,⟨Z2064,(zp true [35,37,61] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R (R Z2838 u87 87) u127 127),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [38,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.1⟩,⟨Z1412,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,9] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3065 64),(zp false [3,17,23] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z883,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z883⟩,⟨Z1627,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1627,Z1627⟩,⟨bk49.1.1.1.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3491,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 0 (by decide)),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R Z986 u84 84),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R Z986 u84 84)⟩,⟨Z1742,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1742,Z1742⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 51 4 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1137,(zp true [11,35,47] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1968,(zp true [28,37,61] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z380,(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z380⟩,⟨(R Z1276 u26 26),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2090,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z2090,Z2090⟩,⟨(R u64 Z2858 64),(zp false [39,53] [40] 1 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z605,(zp true [7,11,21] [] 0 0 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),Z605⟩,⟨Z1471,(R (R (R (zp true [19,35,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1471,Z1471⟩,⟨bk43.2.2.1.1.1,(zp false [3,54] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(zp false [3,20,33] [] 0 0 (by decide)),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 11 (by decide)),(zp false [5,30,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1004,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z1004⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u87 87) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 57 4 (by decide)),(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),(R Z272 u14 14)⟩,⟨Z1158,(zp true [11,41,61] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2006,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z2006,Z2006⟩,⟨Z2762,(zp false [24,30] [46] 0 1 (by decide)),Z2762,Z2762⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [22,62] [16] 1 0 (by decide)) u63 63) u87 87) u127 127),(zp false [17,18,23] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1348 90),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2890 u128 128),(zp false [3,5,27] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),(zp false [20,23,53] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1528,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1528,Z1528⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3326,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 37 5 (by decide)),(zp false [6,17,20] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z1091 u87 87),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1869,Z1869⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,24] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z308,(zp true [7,47] [32] 0 1 (by decide)),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Z308⟩,⟨Z1207,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1207,Z1207⟩,⟨Z2052,(zp true [31,41,61] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2797,(zp false [27,51] [46] 0 1 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z496 78),(zp true [35,41] [32] 0 1 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1394,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1394,Z1394⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u63 63) u127 127),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u90 Z2979 90),(R (R (zp false [3,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,21,62] [] 0 0 (by decide)) u63 63) u127 127),(zp false [20,30,53] [] 0 0 (by decide)),(R Z773 u80 80)⟩,⟨Z1599,(zp true [21,35,55] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,17] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3432,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,(zb 44 1 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z1108,(zp true [11,26,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1890,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1890,Z1890⟩,⟨(R Z2675 u124 124),(zp false [18,57] [46] 0 1 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z354,(zp true [11,55] [32] 0 1 (by decide)),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z354⟩,⟨Z1223,(zp true [14,26,31] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2068,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z2068,Z2068⟩,⟨(R u64 Z2842 64),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),(zp false [17,30,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1420,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u124 124),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3105,(zp false [3,17,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(zp false [23,39,53] [] 0 0 (by decide)),(R Z907 u26 26)⟩,⟨(R u64 Z1634 64),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,54] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3498,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 24 4 (by decide)),(zp false [5,23,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z992,(zp true [7,38,61] [] 0 0 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z992⟩,⟨Z1755,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u87 87) u124 124),Z1755,Z1755⟩,⟨bk49.1.2.2.1.1,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 53 2 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.1.1⟩,⟨(R Z1145 u94 94),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1973,(R (R (zp true [28,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1973,Z1973⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z386,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Z386⟩,⟨(R u90 Z1283 90),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2094,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z2094,Z2094⟩,⟨Z2869,(zp false [51,53] [46] 0 1 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z614 u80 80),(zp true [7,11,41] [] 0 0 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z614 u80 80)⟩,⟨Z1505,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u124 124),Z1505,Z1505⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,9] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u64 Z3276 64),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 3 (by decide)),(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.1⟩,⟨Z1008,(zp true [11,14,31] [] 0 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z1008⟩,⟨Z1838,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z1838,Z1838⟩,⟨bk113.2.1.1.1.1,(zp false [17,27] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z281 78),(m.conC 8 (by decide)),(R (R (zp false [15,18,33] [] 0 0 (by decide)) u16 16) u80 80),(R u78 Z281 78)⟩,⟨Z1162,(zp true [11,47,61] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2021,(zp true [31,35,38] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2774,(zp false [24,51] [40] 1 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [28,47] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,55,61] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2173,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z2173,Z2173⟩,⟨bk49.2.2.2.1.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(zp false [20,27,53] [] 0 0 (by decide)),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.1.1.2,(zp false [5,33] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3372,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 3 (by decide)),(zp false [6,18,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1096,(R (R (R (zp true [11,19,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1096,Z1096⟩,⟨Z1876,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1876,Z1876⟩,⟨Z2628,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z331,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z331⟩,⟨Z1211,(R (R (R (zp true [14,19,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1211,Z1211⟩,⟨Z2056,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z2056,Z2056⟩,⟨(R Z2811 u63 63),(zp false [27,54] [46] 0 1 (by decide)),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [35,62] [32] 0 1 (by decide)) u63 63) u127 127),(zp false [17,23,57] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1399,(R (R (R (R (zp true [19,22,62] [] 0 0 (by decide)) u63 63) u84 84) u87 87) u127 127),Z1399,Z1399⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2993 u124 124),(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1619 u87 87),(zp true [21,37,47] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,(zp false [6,23] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3437,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,(zb 47 0 (by decide)),(zp false [6,30,53] [] 0 0 (by decide)),Z185⟩,⟨Z1112,(zp true [11,26,61] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,31,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2679 u84 84) u124 124),(zp false [20,30] [46] 0 1 (by decide)),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z360,(zp true [14,37] [32] 0 1 (by decide)),(R (R (zp false [15,24,54] [] 0 0 (by decide)) u16 16) u80 80),Z360⟩,⟨Z1227,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1227,Z1227⟩,⟨Z2077,(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z2077,Z2077⟩,⟨Z2846,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [47,61] [32] 0 1 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1430,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1430,Z1430⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,24] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R Z932 u84 84),(zp true [7,35,38] [] 0 0 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),(R Z932 u84 84)⟩,⟨(R u64 Z1643 64),(R (R (zp true [22,26,59] [] 0 0 (by decide)) u87 87) u124 124),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,27] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3505,(zp false [5,17,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
