import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31635 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199939) (lf 13079533871146) (lf 3589)) (node (lf 91811) (lf 6556269740055568) (lf 91811) (lf 91811)) (node (lf 16524801587) (lf 27428165686) (lf 16524801587) (lf 16524801587)) (node (lf 126681) (lf 8601360309214216) (lf 126681) (lf 126681))) (node (node (lf 22720877191) (lf 210235) (lf 6908805221740594) (lf 22720877191)) (node (lf 15965644998792) (lf 11977621527576) (lf 15965644998792) (lf 15965644998792)) (node (lf 34275686071) (lf 15420843147342) (lf 34275686071) (lf 34275686071)) (node (lf 65119) (lf 16791473513484) (lf 65119) (lf 65119))) (node (node (lf 7259959083474570) (lf 205711) (lf 8601367556971582) (lf 7259959083474570)) (node (lf 6319525391) (lf 7190414955148318) (lf 6319525391) (lf 6319525391)) (node (lf 10890807817) (lf 16797525927972) (lf 10890807817) (lf 10890807817)) (node (lf 62770887) (lf 8596414117465108) (lf 62770887) (lf 62770887))) (node (node (lf 78361) (lf 48842298) (lf 78361) (lf 78361)) (node (lf 30689813) (lf 8950871865464872) (lf 30689813) (lf 30689813)) (node (lf 107089) (lf 6272594664233992) (lf 107089) (lf 107089)) (node (lf 122577) (lf 6908391025828900) (lf 122577) (lf 122577)))) (node (node (node (lf 75403) (lf 206093) (lf 8175853869497386) (lf 75403)) (node (lf 5299825684777029154) (lf 7190825392963600) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25145726619) (lf 7895892866672698) (lf 25145726619) (lf 25145726619)) (node (lf 25473609) (lf 16237689055244) (lf 25473609) (lf 25473609))) (node (node (lf 7048438653193348) (lf 211273) (lf 8388198127935538) (lf 7048438653193348)) (node (lf 31590276779) (lf 7894513913724952) (lf 31590276779) (lf 31590276779)) (node (lf 17071677) (lf 28355598344) (lf 17071677) (lf 17071677)) (node (lf 6381115388755739682) (lf 16793084132364) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 12853773) (lf 213375) (lf 12853773) (lf 12853773)) (node (lf 16380782793870) (lf 7895064474849310) (lf 16380782793870) (lf 16380782793870)) (node (lf 8177645701663940) (lf 16795916888106) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61182633) (lf 6697282644239380) (lf 61182633) (lf 61182633))) (node (node (lf 14868143221896) (lf 53577292) (lf 14868143221896) (lf 14868143221896)) (node (lf 33200369331) (lf 27425544236) (lf 33200369331) (lf 33200369331)) (node (lf 28105874065) (lf 7329637663262728) (lf 28105874065) (lf 28105874065)) (node (lf 32946899156) (lf 8316453114640420) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 39129733) (lf 199973) (lf 16241715602480) (lf 39129733)) (node (lf 86569) (lf 8950868644239376) (lf 86569) (lf 86569)) (node (lf 25819444396) (lf 27430787136) (lf 25819444396) (lf 25819444396)) (node (lf 47643) (lf 12254360128524) (lf 47643) (lf 47643))) (node (node (lf 9432437527680004) (lf 218453) (lf 8598068216757304) (lf 9432437527680004)) (node (lf 14641550861) (lf 7895888303269912) (lf 14641550861) (lf 14641550861)) (node (lf 102083) (lf 29973563404) (lf 102083) (lf 102083)) (node (lf 117349) (lf 12663457341454) (lf 117349) (lf 117349))) (node (node (lf 4938833749578622995) (lf 13424765463576) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 15494707) (lf 23129511976) (lf 15494707) (lf 15494707)) (node (lf 10891859525) (lf 16795918985266) (lf 10891859525) (lf 10891859525)) (node (lf 121453) (lf 8598475701782548) (lf 121453) (lf 121453))) (node (node (lf 57750676) (lf 5921439209238544) (lf 57750676) (lf 57750676)) (node (lf 8668436843023510) (lf 7050091930091566) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 7895689420968080) (lf 13074970468360) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 16271069753) (lf 8596691411293222) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 39657095) (lf 198961) (lf 16792815695920) (lf 39657095)) (node (lf 14103628297) (lf 7258858749180952) (lf 14103628297) (lf 14103628297)) (node (lf 17062196783) (lf 27701320776) (lf 17062196783) (lf 17062196783)) (node (lf 128715) (lf 16790399767564) (lf 128715) (lf 128715))) (node (node (lf 27821153931) (lf 197987) (lf 7331843665856572) (lf 27821153931)) (node (lf 31720821924) (lf 8948396622106654) (lf 31720821924) (lf 31720821924)) (node (lf 8036632797480068) (lf 28362956836) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245573) (lf 8598062579612686) (lf 62245573) (lf 62245573))) (node (node (lf 55913093) (lf 17480963652648) (lf 55913093) (lf 55913093)) (node (lf 30700083) (lf 7050091124785192) (lf 30700083) (lf 30700083)) (node (lf 14919441935) (lf 16798749354088) (lf 14919441935) (lf 14919441935)) (node (lf 12886153764588590) (lf 8174478674646052) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 25443865) (lf 7047751441333264) (lf 25443865) (lf 25443865)) (node (lf 16255308313) (lf 45674542) (lf 16255308313) (lf 16255308313)) (node (lf 32939281045) (lf 7331286930716680) (lf 32939281045) (lf 32939281045)) (node (lf 13449173917031518) (lf 8175441015762982) (lf 13449173917031518) (lf 13449173917031518))))) (node (node (node (node (lf 34311) (lf 206083) (lf 16790399770666) (lf 34311)) (node (lf 5263725831013024772) (lf 23391656976) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5660817894048293914) (lf 15417621921846) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108183) (lf 12938336279564) (lf 108183) (lf 108183))) (node (node (lf 27022135943) (lf 209815) (lf 8597655094587442) (lf 27022135943)) (node (lf 7931189803) (lf 7471614250740760) (lf 7931189803) (lf 7931189803)) (node (lf 25683648159) (lf 34145369166) (lf 25683648159) (lf 25683648159)) (node (lf 130783) (lf 14318368223244) (lf 130783) (lf 130783))) (node (node (lf 2285640201) (lf 211321) (lf 8601369972890704) (lf 2285640201)) (node (lf 14910508559) (lf 25005945886) (lf 14910508559) (lf 14910508559)) (node (lf 5911824443228325896) (lf 15972892725286) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 6696732888421396) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14955017) (lf 50415168) (lf 14955017) (lf 14955017)) (node (lf 10844766130423828) (lf 30108860456) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 13040393801) (lf 8594763239398408) (lf 13040393801) (lf 13040393801)) (node (lf 119505) (lf 8597240898675748) (lf 119505) (lf 119505)))) (node (node (node (lf 6836920372497540) (lf 206095) (lf 8317003675764778) (lf 6836920372497540)) (node (lf 31050257063) (lf 25807585296) (lf 31050257063) (lf 31050257063)) (node (lf 8809175004832922) (lf 8952248670928954) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 23368217) (lf 22024308748) (lf 23368217) (lf 23368217))) (node (node (lf 71179) (lf 212301) (lf 8601228507404338) (lf 71179)) (node (lf 8245948021818506) (lf 7261744967225368) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8740172337) (lf 14522662278152) (lf 8740172337) (lf 8740172337)) (node (lf 117443) (lf 15970863194124) (lf 117443) (lf 117443))) (node (node (lf 21242377) (lf 221567) (lf 21242377) (lf 21242377)) (node (lf 6589012497) (lf 7262020650440734) (lf 6589012497) (lf 6589012497)) (node (lf 8177645701663880) (lf 29980392496) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28628523) (lf 6627326216400916) (lf 28628523) (lf 28628523))) (node (node (lf 81563) (lf 55674452) (lf 81563) (lf 81563)) (node (lf 24878337687) (lf 45150252) (lf 24878337687) (lf 24878337687)) (node (lf 30253883025) (lf 11425699351560) (lf 30253883025) (lf 30253883025)) (node (lf 32946899156) (lf 8598065532402724) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 51718789) (lf 208165) (lf 13081412923440) (lf 51718789)) (node (lf 14103629349) (lf 15412521648144) (lf 14103629349) (lf 14103629349)) (node (lf 8740697631) (lf 8951012525644864) (lf 8740697631) (lf 8740697631)) (node (lf 63003) (lf 15965226028044) (lf 63003) (lf 63003))) (node (node (lf 9434640309031940) (lf 217431) (lf 8387374299514936) (lf 9434640309031940)) (node (lf 8200149517) (lf 8952244107526168) (lf 8200149517) (lf 8200149517)) (node (lf 5840188786643076100) (lf 58482700) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576869) (lf 16236883763214) (lf 27576869) (lf 27576869))) (node (node (lf 47001235) (lf 42807320) (lf 47001235) (lf 47001235)) (node (lf 5516420955310408722) (lf 7189591663598632) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 14649952781) (lf 15972897443896) (lf 14649952781) (lf 14649952781)) (node (lf 12814616116631596) (lf 8601224480872468) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 57768084) (lf 7047339124469776) (lf 57768084) (lf 57768084)) (node (lf 14970393) (lf 25815449646) (lf 14970393) (lf 14970393)) (node (lf 108227) (lf 16785836367880) (lf 108227) (lf 108227)) (node (lf 6777679273082794040) (lf 13491315433510) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 52252295) (lf 208177) (lf 15969252575280) (lf 52252295)) (node (lf 14107824649) (lf 21246262296) (lf 14107824649) (lf 14107824649)) (node (lf 17062194719) (lf 8952250549977160) (lf 17062194719) (lf 17062194719)) (node (lf 113245) (lf 25517645836) (lf 113245) (lf 113245))) (node (node (lf 23529857679) (lf 209251) (lf 8177093236006972) (lf 23529857679)) (node (lf 89647) (lf 6767377853209630) (lf 89647) (lf 89647)) (node (lf 52792967) (lf 14524548673572) (lf 52792967) (lf 52792967)) (node (lf 60132005) (lf 5992633124538388) (lf 60132005) (lf 60132005))) (node (node (lf 6565383) (lf 51206188) (lf 6565383) (lf 6565383)) (node (lf 13388309) (lf 13216719601704) (lf 13388309) (lf 13388309)) (node (lf 6020685853485732878) (lf 11288257239048) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66969319) (lf 12666410131492) (lf 66969319) (lf 66969319))) (node (node (lf 17052177) (lf 21244165136) (lf 17052177) (lf 17052177)) (node (lf 25952604825) (lf 7471893155181622) (lf 25952604825) (lf 25952604825)) (node (lf 8599858840176788) (lf 6909211901459464) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66975471) (lf 8597928361883686) (lf 66975471) (lf 66975471))))) (node (node (node (node (lf 71301) (lf 222127) (lf 8175029235770410) (lf 71301)) (node (lf 11842341913732) (lf 24465402896) (lf 11842341913732) (lf 11842341913732)) (node (lf 33738816187) (lf 34139077686) (lf 33738816187) (lf 33738816187)) (node (lf 102039) (lf 11289867855884) (lf 102039) (lf 102039))) (node (node (lf 22722974341) (lf 219457) (lf 8175717504284722) (lf 22722974341)) (node (lf 5372024291182269986) (lf 8949357889481752) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 6768549873409182) (lf 55636052) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 59093713) (lf 16792278822924) (lf 59093713) (lf 59093713))) (node (node (lf 4464137) (lf 217465) (lf 4464137) (lf 4464137)) (node (lf 25681548943) (lf 7261196016713758) (lf 25681548943) (lf 25681548943)) (node (lf 27030030985) (lf 14524550246442) (lf 27030030985) (lf 27030030985)) (node (lf 12674634408839208) (lf 12251944214548) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 24870464137) (lf 26894725192) (lf 24870464137) (lf 24870464137)) (node (lf 8470160935) (lf 23398997036) (lf 8470160935) (lf 8470160935)) (node (lf 10891858449) (lf 6273006981097480) (lf 10891858449) (lf 10891858449)) (node (lf 64875251) (lf 7331015810904100) (lf 64875251) (lf 64875251)))) (node (node (node (lf 9703941) (lf 214297) (lf 8600952555753514) (lf 9703941)) (node (lf 24607805063) (lf 7895062595801104) (lf 24607805063) (lf 24607805063)) (node (lf 96829) (lf 7261750335934528) (lf 96829) (lf 96829)) (node (lf 56994457) (lf 13078728558604) (lf 56994457) (lf 56994457))) (node (node (lf 40705675) (lf 215375) (lf 8175718309591096) (lf 40705675)) (node (lf 8200149547) (lf 26883428376) (lf 8200149547) (lf 8200149547)) (node (lf 11263474171670576) (lf 14526151952392) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 118467) (lf 16386402865164) (lf 118467) (lf 118467))) (node (node (lf 38083720) (lf 15419373043728) (lf 38083720) (lf 38083720)) (node (lf 8737018385) (lf 28495620126) (lf 8737018385) (lf 8737018385)) (node (lf 54368971) (lf 14524552343602) (lf 54368971) (lf 54368971)) (node (lf 62248651) (lf 8316176089247764) (lf 62248651) (lf 62248651))) (node (node (lf 41760403) (lf 58769475) (lf 41760403) (lf 41760403)) (node (lf 33201942195) (lf 7049404735319086) (lf 33201942195) (lf 33201942195)) (node (lf 28105347729) (lf 8596412506852360) (lf 28105347729) (lf 28105347729)) (node (lf 31780407) (lf 8599302482993188) (lf 31780407) (lf 31780407)))) (node (node (node (lf 3936775) (lf 204071) (lf 16242520911920) (lf 3936775)) (node (lf 7661178377) (lf 17474107535376) (lf 7661178377) (lf 7661178377)) (node (lf 17062723127) (lf 30115151936) (lf 17062723127) (lf 17062723127)) (node (lf 113355) (lf 22829618188) (lf 113355) (lf 113355))) (node (node (lf 10611335695) (lf 207763) (lf 8599305167347768) (lf 10611335695)) (node (lf 14645746213) (lf 6133646834028574) (lf 14645746213) (lf 14645746213)) (node (lf 30789702341) (lf 32804497420) (lf 30789702341) (lf 30789702341)) (node (lf 30722629) (lf 6908800389902350) (lf 30722629) (lf 30722629))) (node (node (lf 22295061) (lf 14594742986782) (lf 22295061) (lf 22295061)) (node (lf 12806297306258) (lf 6556822717099048) (lf 12806297306258) (lf 12806297306258)) (node (lf 31867640517) (lf 16797531170872) (lf 31867640517) (lf 31867640517)) (node (lf 62245581) (lf 7329778860313636) (lf 62245581) (lf 62245581))) (node (node (lf 25677344399) (lf 20438855696) (lf 25677344399) (lf 25677344399)) (node (lf 16255315481) (lf 26889195566) (lf 16255315481) (lf 16255315481)) (node (lf 15725791765) (lf 6697693350490120) (lf 15725791765) (lf 15725791765)) (node (lf 33355323) (lf 16789862899750) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9804456457) (lf 212277) (lf 16245742149680) (lf 9804456457)) (node (lf 24874667657) (lf 7189177199251480) (lf 24874667657) (lf 24874667657)) (node (lf 25954186911) (lf 27702369356) (lf 25954186911) (lf 25954186911)) (node (lf 59095765) (lf 31703719948) (lf 59095765) (lf 59095765))) (node (node (lf 27824823947) (lf 207209) (lf 8390123615475772) (lf 27824823947)) (node (lf 14911036971) (lf 23395327006) (lf 14911036971) (lf 14911036971)) (node (lf 8106588688450694) (lf 15352403632164) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577927) (lf 6625951826855956) (lf 27577927) (lf 27577927))) (node (node (lf 41759383) (lf 51207214) (lf 41759383) (lf 41759383)) (node (lf 16019989) (lf 7895065817026600) (lf 16019989) (lf 16019989)) (node (lf 32132404935) (lf 12937530972168) (lf 32132404935) (lf 32132404935)) (node (lf 66969263) (lf 14315683864612) (lf 66969263) (lf 66969263))) (node (node (lf 19799807111184) (lf 6766963657297936) (lf 19799807111184) (lf 19799807111184)) (node (lf 24878076056) (lf 7894517940256822) (lf 24878076056) (lf 24878076056)) (node (lf 61017) (lf 7331836686534664) (lf 61017) (lf 61017)) (node (lf 8989227831901374) (lf 8388196517322790) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 71303) (lf 208137) (lf 8175441552633898) (lf 71303)) (node (lf 15691169481860) (lf 12801181512720) (lf 15691169481860) (lf 15691169481860)) (node (lf 25416259227) (lf 26892341306) (lf 25416259227) (lf 25416259227)) (node (lf 25473621) (lf 12664262633484) (lf 25473621) (lf 25473621))) (node (node (lf 27022140041) (lf 200005) (lf 8598067411450930) (lf 27022140041)) (node (lf 23533541003) (lf 25004373016) (lf 23533541003) (lf 23533541003)) (node (lf 8950050333482142) (lf 17484844953696) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 51779) (lf 16243057784844) (lf 51779) (lf 51779))) (node (node (lf 10884489743) (lf 201607) (lf 10884489743) (lf 10884489743)) (node (lf 32128196263) (lf 25811255326) (lf 32128196263) (lf 32128196263)) (node (lf 29178038921) (lf 14527771484202) (lf 29178038921) (lf 29178038921)) (node (lf 61198025) (lf 16237689069588) (lf 61198025) (lf 61198025))) (node (node (lf 12664958429320) (lf 14183643782220) (lf 12664958429320) (lf 12664958429320)) (node (lf 5588619561984085014) (lf 7191378906877996) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 11828556983734288) (lf 5851894024521736) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 65922739) (lf 8597653215539236) (lf 65922739) (lf 65922739)))) (node (node (node (lf 18094597) (lf 215327) (lf 12943168136240) (lf 18094597)) (node (lf 8104935923207842) (lf 7262018771392528) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25953662637) (lf 8950600208781376) (lf 25953662637) (lf 25953662637)) (node (lf 15422343712920) (lf 16239836547084) (lf 15422343712920) (lf 15422343712920))) (node (node (lf 53302923) (lf 206161) (lf 7331430812122168) (lf 53302923)) (node (lf 6051088909) (lf 14039205845016) (lf 6051088909) (lf 6051088909)) (node (lf 50690745) (lf 15972884860936) (lf 50690745) (lf 50690745)) (node (lf 120483) (lf 6485350971100174) (lf 120483) (lf 120483))) (node (node (lf 27955371144) (lf 51191824) (lf 27955371144) (lf 27955371144)) (node (lf 10700453750265872) (lf 41480222) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 54367883) (lf 15971285258290) (lf 54367883) (lf 54367883)) (node (lf 62772907) (lf 8597925945964564) (lf 62772907) (lf 62772907))) (node (node (lf 49100427) (lf 99960) (lf 49100427) (lf 49100427)) (node (lf 8668436978558118) (lf 7894104549651502) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 59089609) (lf 8315212405953544) (lf 59089609) (lf 59089609)) (node (lf 66973415) (lf 11704603792422) (lf 66973415) (lf 66973415)))) (node (node (node (lf 37556871) (lf 199979) (lf 13494268229680) (lf 37556871)) (node (lf 6587435529) (lf 6555171302161432) (lf 6587435529) (lf 6587435529)) (node (lf 8471211567) (lf 7895344989902920) (lf 8471211567) (lf 8471211567)) (node (lf 114331) (lf 13079533868044) (lf 114331) (lf 114331))) (node (node (lf 4865508142411944966) (lf 217441) (lf 8601229312710712) (lf 4865508142411944966)) (node (lf 31855040165) (lf 7470652983365662) (lf 31855040165) (lf 31855040165)) (node (lf 8036632798268098) (lf 16246155302932) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 8597650262749198) (lf 64344805) (lf 64344805))) (node (node (lf 55913107) (lf 51199006) (lf 55913107) (lf 55913107)) (node (lf 8527424342803602) (lf 24471694376) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16247379040970) (lf 15972899016766) (lf 16247379040970) (lf 16247379040970)) (node (lf 16317982808236) (lf 6485628801799204) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 15281266961550) (lf 6132957760207888) (lf 15281266961550) (lf 15281266961550)) (node (lf 14963225) (lf 28499814446) (lf 14963225) (lf 14963225)) (node (lf 6128982939130169364) (lf 8316174478635016) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 65922747) (lf 8386134933005350) (lf 65922747) (lf 65922747)))) (node (node (node (lf 4758337232222555140) (lf 213303) (lf 16799258171440) (lf 4758337232222555140)) (node (lf 31317117577) (lf 22588444696) (lf 31317117577) (lf 31317117577)) (node (lf 34276212399) (lf 8952251086848076) (lf 34276212399) (lf 34276212399)) (node (lf 113365) (lf 14317562913804) (lf 113365) (lf 113365))) (node (node (lf 27829026447) (lf 207213) (lf 8317006360119358) (lf 27829026447)) (node (lf 8468585999) (lf 7893827524258846) (lf 8468585999) (lf 8468585999)) (node (lf 9816541705) (lf 16247770109988) (lf 9816541705) (lf 9816541705)) (node (lf 64869095) (lf 8174064210298900) (lf 64869095) (lf 64869095))) (node (node (lf 48049811) (lf 13770116599866) (lf 48049811) (lf 48049811)) (node (lf 30700053) (lf 7473128226723880) (lf 30700053) (lf 30700053)) (node (lf 7825252091006094) (lf 16785836349448) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 122605) (lf 16789594464292) (lf 122605) (lf 122605))) (node (node (lf 26147) (lf 8948394743058448) (lf 26147) (lf 26147)) (node (lf 8471737907) (lf 7895067696074806) (lf 8471737907) (lf 8471737907)) (node (lf 6165082517612825622) (lf 8388192490790920) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 115393) (lf 8601364335746086) (lf 115393) (lf 115393)))))) (node (node (node (node (node (lf 5637) (lf 201607) (lf 13491852304426) (lf 5637)) (node (lf 84517) (lf 6767375974161424) (lf 84517) (lf 84517)) (node (lf 8471209515) (lf 7895480012938294) (lf 8471209515) (lf 8471209515)) (node (lf 111255) (lf 19071507468) (lf 111255) (lf 111255))) (node (node (lf 27015844487) (lf 212283) (lf 7331017689952306) (lf 27015844487)) (node (lf 15967659052168) (lf 23393754136) (lf 15967659052168) (lf 15967659052168)) (node (lf 25684696735) (lf 30118821966) (lf 25684696735) (lf 25684696735)) (node (lf 48671) (lf 12943973445644) (lf 48671) (lf 48671))) (node (node (lf 7259959083474566) (lf 209263) (lf 8599306777960516) (lf 7259959083474566)) (node (lf 14910510631) (lf 7471889933956126) (lf 14910510631) (lf 14910510631)) (node (lf 14116229701) (lf 14522670142502) (lf 14116229701) (lf 14116229701)) (node (lf 62770855) (lf 11702187873300) (lf 62770855) (lf 62770855))) (node (node (lf 6564361) (lf 51213370) (lf 6564361) (lf 6564361)) (node (lf 10844766130430996) (lf 7895478133890088) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 10892384841) (lf 6624438387743752) (lf 10892384841) (lf 10892384841)) (node (lf 121577) (lf 7330603494040612) (lf 121577) (lf 121577)))) (node (node (node (lf 83595) (lf 208141) (lf 8316591358901290) (lf 83595)) (node (lf 5299825134215644166) (lf 7261194137665552) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33737762475) (lf 28502960186) (lf 33737762475) (lf 33737762475)) (node (lf 31769177) (lf 16787446966284) (lf 31769177) (lf 31769177))) (node (node (lf 7048439726935172) (lf 213321) (lf 8599304362041394) (lf 7048439726935172)) (node (lf 6556273527833738) (lf 13214572118040) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8740696625) (lf 14521856968712) (lf 8740696625) (lf 8740696625)) (node (lf 118501) (lf 15969252575244) (lf 118501) (lf 118501))) (node (node (lf 21242381) (lf 215423) (lf 21242381) (lf 21242381)) (node (lf 16380782791822) (lf 13765133242398) (lf 16380782791822) (lf 16380782791822)) (node (lf 7614145052117128) (lf 29977240624) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16042568028328) (lf 7330601346556948) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14868143220872) (lf 54085198) (lf 14868143220872) (lf 14868143220872)) (node (lf 25684176551) (lf 27693980716) (lf 25684176551) (lf 25684176551)) (node (lf 30253883081) (lf 8174062599686152) (lf 30253883081) (lf 30253883081)) (node (lf 64349412) (lf 8386821859342372) (lf 64349412) (lf 64349412)))) (node (node (node (lf 43324037) (lf 202021) (lf 16379155080240) (lf 43324037)) (node (lf 6587436581) (lf 14175571057680) (lf 6587436581) (lf 6587436581)) (node (lf 97855) (lf 8950875086690368) (lf 97855) (lf 97855)) (node (lf 63059) (lf 12666678561804) (lf 63059) (lf 63059))) (node (node (lf 9434636550935556) (lf 221525) (lf 7331843128985656) (lf 9434636550935556)) (node (lf 8200149541) (lf 28494047256) (lf 8200149541) (lf 8200149541)) (node (lf 104131) (lf 28364526604) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 12938336296974) (lf 28627557) (lf 28627557))) (node (node (lf 39660179) (lf 14044985595928) (lf 39660179) (lf 39660179)) (node (lf 30174771) (lf 6415535471877160) (lf 30174771) (lf 30174771)) (node (lf 14651005509) (lf 16791473536562) (lf 14651005509) (lf 14651005509)) (node (lf 14657821229) (lf 8177087867297812) (lf 14657821229) (lf 14657821229))) (node (node (lf 29577262228) (lf 6414020422152208) (lf 29577262228) (lf 29577262228)) (node (lf 94777) (lf 7190829419495470) (lf 94777) (lf 94777)) (node (lf 108115) (lf 14311925768200) (lf 108115) (lf 108115)) (node (lf 13237654830239832) (lf 12254360133670) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 43851399) (lf 201009) (lf 15968447265840) (lf 43851399)) (node (lf 7663276553) (lf 7469964983286808) (lf 7663276553) (lf 7663276553)) (node (lf 17062196767) (lf 7895894745720904) (lf 17062196767) (lf 17062196767)) (node (lf 104091) (lf 23903887372) (lf 104091) (lf 104091))) (node (node (lf 21378702983) (lf 200035) (lf 8176268602279996) (lf 21378702983)) (node (lf 31724755626) (lf 23126890526) (lf 31724755626) (lf 31724755626)) (node (lf 20746823) (lf 29973569572) (lf 20746823) (lf 20746823)) (node (lf 62245541) (lf 8598474896476174) (lf 62245541) (lf 62245541))) (node (node (lf 14588969297028) (lf 14041878648867) (lf 14588969297028) (lf 14588969297028)) (node (lf 16016933) (lf 7190828614189096) (lf 16016933) (lf 16016933)) (node (lf 14918913551) (lf 16799283079276) (lf 14918913551) (lf 14918913551)) (node (lf 66969323) (lf 8315216164049956) (lf 66969323) (lf 66969323))) (node (node (lf 17055249) (lf 7188488930737168) (lf 17055249) (lf 17055249)) (node (lf 25952612009) (lf 17478134067246) (lf 25952612009) (lf 25952612009)) (node (lf 8600134121530564) (lf 8175711867140104) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 13449173917023294) (lf 8386547249868838) (lf 13449173917023294) (lf 13449173917023294))))) (node (node (node (node (lf 34315) (lf 207763) (lf 6486179362923562) (lf 34315)) (node (lf 23264053893) (lf 6556819495873552) (lf 23264053893) (lf 23264053893)) (node (lf 5660817894048289818) (lf 30112530486) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114375) (lf 13075775757324) (lf 114375) (lf 114375))) (node (node (lf 20573393541) (lf 211265) (lf 6697973865543730) (lf 20573393541)) (node (lf 6320051723) (lf 7893826718952472) (lf 6320051723) (lf 6320051723)) (node (lf 34275684015) (lf 15421648453716) (lf 34275684015) (lf 34275684015)) (node (lf 114335) (lf 15967641956364) (lf 114335) (lf 114335))) (node (node (lf 4464141) (lf 213369) (lf 8601373194116200) (lf 4464141)) (node (lf 25681548967) (lf 8949633572697118) (lf 25681548967) (lf 25681548967)) (node (lf 5912387943877872648) (lf 28364529706) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 7330051590738964) (lf 119401) (lf 119401))) (node (node (lf 5047131659050690568) (lf 51216448) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 93751) (lf 8952246255009832) (lf 93751) (lf 93751)) (node (lf 10892382737) (lf 5780425768183816) (lf 10892382737) (lf 10892382737)) (node (lf 32005804240) (lf 6627328363884580) (lf 32005804240) (lf 32005804240)))) (node (node (node (lf 68101) (lf 212243) (lf 8177090820087850) (lf 68101)) (node (lf 24606232199) (lf 8950044010512400) (lf 24606232199) (lf 24606232199)) (node (lf 8809175004828826) (lf 48820282) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 31765017) (lf 12254091692044) (lf 31765017) (lf 31765017))) (node (node (lf 3938827) (lf 216397) (lf 6697974670850104) (lf 3938827)) (node (lf 8245948290253962) (lf 7472851201331224) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 17070649) (lf 28355616776) (lf 17070649) (lf 17070649)) (node (lf 117411) (lf 16245742149644) (lf 117411) (lf 117411))) (node (node (lf 10884489737) (lf 13420736819216) (lf 10884489737) (lf 10884489737)) (node (lf 8737021481) (lf 7895339352758302) (lf 8737021481) (lf 8737021481)) (node (lf 8177645701662856) (lf 28374507568) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29152811) (lf 6697694961102868) (lf 29152811) (lf 29152811))) (node (node (lf 79507) (lf 30115950688) (lf 79507) (lf 79507)) (node (lf 33200369319) (lf 34136456236) (lf 33200369319) (lf 33200369319)) (node (lf 54894225) (lf 6485350165793800) (lf 54894225) (lf 54894225)) (node (lf 64342228) (lf 8598477849266212) (lf 64342228) (lf 64342228)))) (node (node (node (lf 51726981) (lf 197927) (lf 13493731356720) (lf 51726981)) (node (lf 7663276583) (lf 30102568976) (lf 7663276583) (lf 7663276583)) (node (lf 17062723131) (lf 7895893671979072) (lf 17062723131) (lf 17062723131)) (node (lf 6237280849675981850) (lf 16240104983564) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 9434640309819908) (lf 218455) (lf 8598480533620792) (lf 9434640309819908)) (node (lf 14645748269) (lf 39907352) (lf 14645748269) (lf 14645748269)) (node (lf 5840189336398889988) (lf 28366627852) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30726757) (lf 16786641674254) (lf 30726757) (lf 30726757))) (node (node (lf 47003283) (lf 51195928) (lf 47003283) (lf 47003283)) (node (lf 32664022707) (lf 7893279110618152) (lf 32664022707) (lf 32664022707)) (node (lf 5984022775292528652) (lf 16246164740152) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 25028545517612) (lf 5992772710976548) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 81439) (lf 7188076613873680) (lf 81439) (lf 81439)) (node (lf 31748663) (lf 8950048037044270) (lf 31748663) (lf 31748663)) (node (lf 124627) (lf 6626912288924680) (lf 124627) (lf 124627)) (node (lf 13237654827085880) (lf 14315952300070) (lf 13237654827085880) (lf 13237654827085880)))) (node (node (node (lf 6977933276680327) (lf 199987) (lf 16244131530800) (lf 6977933276680327)) (node (lf 24874667685) (lf 8947708622027800) (lf 24874667685) (lf 24874667685)) (node (lf 17062190623) (lf 52490312) (lf 17062190623) (lf 17062190623)) (node (lf 25475669) (lf 26324525068) (lf 25475669) (lf 25475669))) (node (node (lf 27824824975) (lf 199017) (lf 8317830725410876) (lf 27824824975)) (node (lf 6589011495) (lf 7189590321421342) (lf 6589011495) (lf 6589011495)) (node (lf 60661447) (lf 15349182394404) (lf 60661447) (lf 60661447)) (node (lf 118375) (lf 11289871009812) (lf 118375) (lf 118375))) (node (node (lf 14430743) (lf 13426113413166) (lf 14430743) (lf 14430743)) (node (lf 30696997) (lf 25813876776) (lf 30696997) (lf 30696997)) (node (lf 6020685853485730830) (lf 11700575672328) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62770895) (lf 12941289087012) (lf 62770895) (lf 62770895))) (node (node (lf 25440785) (lf 8947707548285968) (lf 25440785) (lf 25440785)) (node (lf 13219017609368) (lf 7894105623393334) (lf 13219017609368) (lf 13219017609368)) (node (lf 8600133718083732) (lf 7331424369671176) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66975423) (lf 8176265649489958) (lf 66975423) (lf 66975423))))) (node (node (node (node (lf 75397) (lf 198921) (lf 8315766725174314) (lf 75397)) (node (lf 15691170269858) (lf 8949356815739920) (lf 15691170269858) (lf 15691170269858)) (node (lf 25416263339) (lf 25818595386) (lf 25416263339) (lf 25416263339)) (node (lf 126615) (lf 11702186289164) (lf 126615) (lf 126615))) (node (node (lf 27017941637) (lf 220481) (lf 8316454993688626) (lf 27017941637)) (node (lf 5372023466279846922) (lf 7190414149841944) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8950050334534830) (lf 17483234340948) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 15491736383696) (lf 13494268229644) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 6581132809) (lf 219513) (lf 6581132809) (lf 6581132809)) (node (lf 32128196267) (lf 7472302250819614) (lf 32128196267) (lf 32128196267)) (node (lf 31325523593) (lf 14525087119402) (lf 31325523593) (lf 31325523593)) (node (lf 12673603213496360) (lf 12664262647828) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 29165431433) (lf 52512328) (lf 29165431433) (lf 29165431433)) (node (lf 5586648824694721558) (lf 24472742956) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 13040392721) (lf 7328538151626760) (lf 13040392721) (lf 13040392721)) (node (lf 65923827) (lf 8175440747327524) (lf 65923827) (lf 65923827)))) (node (node (node (lf 18092549) (lf 218393) (lf 8601227433662506) (lf 18092549)) (node (lf 31052357287) (lf 13763254194192) (lf 31052357287) (lf 31052357287)) (node (lf 17070651) (lf 7472856570040384) (lf 17070651) (lf 17070651)) (node (lf 59093705) (lf 13491046991884) (lf 59093705) (lf 59093705))) (node (node (lf 44899979) (lf 216399) (lf 8316455798995000) (lf 44899979)) (node (lf 6588487181) (lf 8950594840072216) (lf 6588487181) (lf 6588487181)) (node (lf 25954187961) (lf 14527762571272) (lf 25954187961) (lf 25954187961)) (node (lf 118435) (lf 16798721298444) (lf 118435) (lf 118435))) (node (node (lf 27955371144) (lf 26210267152) (lf 27955371144) (lf 27955371144)) (node (lf 5478632320136138768) (lf 15414400696350) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 61709003) (lf 15349186064434) (lf 61709003) (lf 61709003)) (node (lf 62248619) (lf 8597651068055572) (lf 62248619) (lf 62248619))) (node (node (lf 41760395) (lf 58820192) (lf 41760395) (lf 41760395)) (node (lf 25683644055) (lf 12530330135598) (lf 25683644055) (lf 25683644055)) (node (lf 59089613) (lf 11700577260552) (lf 59089613) (lf 59089613)) (node (lf 33353271) (lf 8389845516341284) (lf 33353271) (lf 33353271)))) (node (node (node (lf 10228231) (lf 207143) (lf 16379960389680) (lf 10228231)) (node (lf 14107824679) (lf 34129116176) (lf 14107824679) (lf 14107824679)) (node (lf 8740691487) (lf 50393152) (lf 8740691487) (lf 8740691487)) (node (lf 128733) (lf 12254897001484) (lf 128733) (lf 128733))) (node (node (lf 10615529999) (lf 211297) (lf 8389848200695864) (lf 10615529999)) (node (lf 14641547789) (lf 6555859302240286) (lf 14641547789) (lf 14641547789)) (node (lf 30791799493) (lf 14522665423892) (lf 30791799493) (lf 30791799493)) (node (lf 30722597) (lf 7331012858114062) (lf 30722597) (lf 30722597))) (node (node (lf 9716662359303172) (lf 15419376713758) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16655125669538) (lf 6767928951204904) (lf 16655125669538) (lf 16655125669538)) (node (lf 8318658068976836) (lf 16246165788732) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62245549) (lf 8174203796737060) (lf 62245549) (lf 62245549))) (node (node (lf 15277104901262) (lf 8947295231422480) (lf 15277104901262) (lf 15277104901262)) (node (lf 17068585) (lf 7895341500241966) (lf 17068585) (lf 17068585)) (node (lf 6128983214411523140) (lf 6908799584595976) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66975475) (lf 6486178826052646) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9808650761) (lf 219445) (lf 16795500060720) (lf 9808650761)) (node (lf 31321313959) (lf 7470652178059288) (lf 31321313959) (lf 31321313959)) (node (lf 25954184879) (lf 28507678796) (lf 25954184879) (lf 25954184879)) (node (lf 59095757) (lf 32779558924) (lf 59095757) (lf 59095757))) (node (node (lf 23529856647) (lf 209257) (lf 8601229849581628) (lf 23529856647)) (node (lf 8468586023) (lf 8948808938970142) (lf 8468586023) (lf 8468586023)) (node (lf 102985) (lf 15971281588260) (lf 102985) (lf 102985)) (node (lf 27577895) (lf 6696320571557908) (lf 27577895) (lf 27577895))) (node (node (lf 40185479) (lf 47793718) (lf 40185479) (lf 40185479)) (node (lf 30702137) (lf 26887622696) (lf 30702137) (lf 30702137)) (node (lf 27836386959) (lf 13074970449928) (lf 27836386959) (lf 27836386959)) (node (lf 62758575) (lf 15964957597732) (lf 62758575) (lf 62758575))) (node (node (lf 18979) (lf 7189176125509648) (lf 18979) (lf 18979)) (node (lf 13219017609368) (lf 13218598649910) (lf 13219017609368) (lf 13219017609368)) (node (lf 45591) (lf 8598474091169800) (lf 45591) (lf 45591)) (node (lf 130785) (lf 8599302751428646) (lf 130785) (lf 130785))))) (node (node (node (node (lf 75399) (lf 198925) (lf 8316179042037802) (lf 75399)) (node (lf 85543) (lf 25002275856) (lf 85543) (lf 85543)) (node (lf 33738290859) (lf 7895343110854714) (lf 33738290859) (lf 33738290859)) (node (lf 23374409) (lf 12939141589004) (lf 23374409) (lf 23374409))) (node (node (lf 27022144137) (lf 202053) (lf 8176267260102706) (lf 27022144137)) (node (lf 31587130027) (lf 7050088977301528) (lf 31587130027) (lf 31587130027)) (node (lf 8949980942916766) (lf 34150087776) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 54887) (lf 16792815695884) (lf 54887) (lf 54887))) (node (node (lf 4463113) (lf 213919) (lf 4463113) (lf 4463113)) (node (lf 32123997839) (lf 8950045889560606) (lf 32123997839) (lf 32123997839)) (node (lf 31325522569) (lf 15971283161130) (lf 31325522569) (lf 31325522569)) (node (lf 61197993) (lf 16787446980628) (lf 61197993) (lf 61197993))) (node (node (lf 14863981684872) (lf 14595960645708) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684176563) (lf 7472853885685804) (lf 25684176563) (lf 25684176563)) (node (lf 11828556983210000) (lf 11288260397064) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 8813030826419378) (lf 6909078220601380) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 9710085) (lf 218399) (lf 13080607614000) (lf 9710085)) (node (lf 8104385361822854) (lf 7895337473710096) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 50690747) (lf 7262025213843520) (lf 50690747) (lf 50690747)) (node (lf 48733) (lf 16789594458124) (lf 48733) (lf 48733))) (node (node (lf 13904191757451) (lf 211285) (lf 8175855748545592) (lf 13904191757451)) (node (lf 14641550885) (lf 27420301336) (lf 14641550885) (lf 14641550885)) (node (lf 25953925304) (lf 16795907975176) (lf 25953925304) (lf 25953925304)) (node (lf 124611) (lf 8596413312158734) (lf 124611) (lf 124611))) (node (node (lf 54600328) (lf 17480957361168) (lf 54600328) (lf 54600328)) (node (lf 10700453750263824) (lf 17475986583582) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 61707915) (lf 15972895871026) (lf 61707915) (lf 61707915)) (node (lf 65918635) (lf 8316588406111252) (lf 65918635) (lf 65918635))) (node (node (lf 49624725) (lf 66668158) (lf 49624725) (lf 49624725)) (node (lf 8668436978558102) (lf 12805208044590) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 30253879953) (lf 8596687384761352) (lf 30253879953) (lf 30253879953)) (node (lf 66973367) (lf 6274522836128806) (lf 66973367) (lf 66973367)))) (node (node (node (lf 39654023) (lf 203051) (lf 14318905096240) (lf 39654023)) (node (lf 14105727525) (lf 6766277536267288) (lf 14105727525) (lf 14105727525)) (node (lf 8471211551) (lf 14045648296008) (lf 8471211551) (lf 8471211551)) (node (lf 108235) (lf 13491852301324) (lf 108235) (lf 108235))) (node (node (lf 4866635141830415366) (lf 218465) (lf 8601366751665208) (lf 4866635141830415366)) (node (lf 31859235499) (lf 7892865451577374) (lf 31859235499) (lf 31859235499)) (node (lf 7473132551373956) (lf 15346766466084) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 8316450161850382) (lf 61196997) (lf 61196997))) (node (node (lf 40184453) (lf 13423695911976) (lf 40184453) (lf 40184453)) (node (lf 16020019) (lf 8949360036965416) (lf 16020019) (lf 16020019)) (node (lf 16247378252996) (lf 16795923703876) (lf 16247378252996) (lf 16247378252996)) (node (lf 122479) (lf 6626366291203108) (lf 122479) (lf 122479))) (node (node (lf 7824008685366414) (lf 6414432739015696) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 31748649) (lf 15416548180014) (lf 31748649) (lf 31748649)) (node (lf 29181184661) (lf 8386543223336968) (lf 29181184661) (lf 29181184661)) (node (lf 65918651) (lf 6697697377021990) (lf 65918651) (lf 65918651)))) (node (node (node (lf 4758337233298133510) (lf 214327) (lf 16799526607920) (lf 4758337233298133510)) (node (lf 31321313929) (lf 8948395816800280) (lf 31321313929) (lf 31321313929)) (node (lf 34276212383) (lf 53538892) (lf 34276212383) (lf 34276212383)) (node (lf 113357) (lf 15966836646924) (lf 113357) (lf 113357))) (node (node (lf 6132957785691270) (lf 209261) (lf 8598481338927166) (lf 6132957785691270)) (node (lf 14914708015) (lf 24469072926) (lf 14914708015) (lf 14914708015)) (node (lf 14114132551) (lf 16383598451748) (lf 14114132551) (lf 14114132551)) (node (lf 61198023) (lf 8314801699702804) (lf 61198023) (lf 61198023))) (node (node (lf 41758343) (lf 14594750326842) (lf 41758343) (lf 41758343)) (node (lf 16009749) (lf 7895340694935592) (lf 16009749) (lf 16009749)) (node (lf 8389164252632206) (lf 5217063493704712) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 62773969) (lf 6486178557617188) (lf 62773969) (lf 62773969))) (node (node (lf 84643) (lf 7189451003418640) (lf 84643) (lf 84643)) (node (lf 8471737899) (lf 13768354467894) (lf 8471737899) (lf 8471737899)) (node (lf 111315) (lf 8599298724896776) (lf 111315) (lf 111315)) (node (lf 66699456) (lf 12254897004586) (lf 66699456) (lf 66699456)))))) (node (node (node (node (node (lf 9733) (lf 203659) (lf 15965762904106) (lf 9733)) (node (lf 11817509) (lf 7893275889392656) (lf 11817509) (lf 11817509)) (node (lf 5658706694147429402) (lf 27696602166) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108231) (lf 12251138890764) (lf 108231) (lf 108231))) (node (node (lf 22722974343) (lf 219451) (lf 8175442626375730) (lf 22722974343)) (node (lf 15967659051144) (lf 6767926803721240) (lf 15967659051144) (lf 15967659051144)) (node (lf 34275686063) (lf 8952251355283534) (lf 34275686063) (lf 34275686063)) (node (lf 115423) (lf 13081412923404) (lf 115423) (lf 115423))) (node (node (lf 7259959083209862) (lf 218023) (lf 8389851421921360) (lf 7259959083209862)) (node (lf 14914706987) (lf 7894102402167838) (lf 14914706987) (lf 14914706987)) (node (lf 14112033289) (lf 29974093862) (lf 14112033289) (lf 14112033289)) (node (lf 64868007) (lf 6274520420209684) (lf 64868007) (lf 64868007))) (node (node (lf 14955029) (lf 15418975371328) (lf 14955029) (lf 14955029)) (node (lf 10844765591980052) (lf 7895890450753576) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 13040393805) (lf 7328125834763272) (lf 13040393805) (lf 13040393805)) (node (lf 62247633) (lf 8315765919867940) (lf 62247633) (lf 62247633)))) (node (node (node (lf 99979) (lf 197903) (lf 8598066337709098) (lf 99979)) (node (lf 5299825683971458054) (lf 7894512839983120) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 6697975103968410) (lf 15418158792762) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 25473561) (lf 11429454825484) (lf 25473561) (lf 25473561))) (node (node (lf 7048439728771718) (lf 214345) (lf 8389847395389490) (lf 7048439728771718)) (node (lf 8245948290520738) (lf 25809682456) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17071673) (lf 15346490689544) (lf 17071673) (lf 17071673)) (node (lf 120549) (lf 16244131530764) (lf 120549) (lf 120549))) (node (node (lf 10884489741) (lf 217471) (lf 10884489741) (lf 10884489741)) (node (lf 6589012521) (lf 26885001246) (lf 6589012521) (lf 6589012521)) (node (lf 8177095005538440) (lf 28368203824) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120427) (lf 8315763772384276) (lf 120427) (lf 120427))) (node (node (lf 79387) (lf 54101582) (lf 79387) (lf 79387)) (node (lf 25684176535) (lf 28499290156) (lf 25684176535) (lf 25684176535)) (node (lf 54894281) (lf 8314800089090056) (lf 54894281) (lf 54894281)) (node (lf 64349396) (lf 8597928093448228) (lf 64349396) (lf 64349396)))) (node (node (node (lf 51712645) (lf 204069) (lf 16791473513520) (lf 51712645)) (node (lf 7661178405) (lf 27686640656) (lf 7661178405) (lf 7661178405)) (node (lf 8740697655) (lf 7895481355115584) (lf 8740697655) (lf 8740697655)) (node (lf 42523) (lf 12941557517324) (lf 42523) (lf 42523))) (node (node (lf 4830535838627795972) (lf 210263) (lf 8176268065409080) (lf 4830535838627795972)) (node (lf 6588484109) (lf 15413595389976) (lf 6588484109) (lf 6588484109)) (node (lf 100933) (lf 29975139340) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 13075775774734) (lf 30724709) (lf 30724709))) (node (node (lf 40708755) (lf 15419375140888) (lf 40708755) (lf 40708755)) (node (lf 15492627) (lf 6556272961281064) (lf 15492627) (lf 15492627)) (node (lf 10891856397) (lf 16797529598002) (lf 10891856397) (lf 10891856397)) (node (lf 25028547102764) (lf 8388194101403668) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 57768090) (lf 6554757911556112) (lf 57768090) (lf 57768090)) (node (lf 17068599) (lf 7261198164197422) (lf 17068599) (lf 17068599)) (node (lf 43603) (lf 15961199501320) (lf 43603) (lf 43603)) (node (lf 13237654830239800) (lf 12666678566950) (lf 13237654830239800) (lf 13237654830239800)))) (node (node (node (lf 52240007) (lf 203057) (lf 16243326221360) (lf 52240007)) (node (lf 14107828777) (lf 7892177451498520) (lf 14107828777) (lf 14107828777)) (node (lf 8470158879) (lf 28506630216) (lf 8470158879) (lf 8470158879)) (node (lf 128667) (lf 24710766604) (lf 128667) (lf 128667))) (node (node (lf 23526186631) (lf 202083) (lf 8317006091683900) (lf 23526186631)) (node (lf 16243074880676) (lf 6415534129699870) (lf 16243074880676) (lf 16243074880676)) (node (lf 54366919) (lf 14523743364132) (lf 54366919) (lf 54366919)) (node (lf 64342725) (lf 8600948797657102) (lf 64342725) (lf 64342725))) (node (node (lf 77335) (lf 14041901471788) (lf 77335) (lf 77335)) (node (lf 16016917) (lf 7472303592996904) (lf 16016917) (lf 16016917)) (node (lf 6020685853485732934) (lf 9776422983688) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62772943) (lf 8596691142857764) (lf 62772943) (lf 62772943))) (node (node (lf 25443857) (lf 7892176377756688) (lf 25443857) (lf 25443857)) (node (lf 25952611993) (lf 34136980526) (lf 25952611993) (lf 25952611993)) (node (lf 7755433910044820) (lf 8316449356544008) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13449173914926142) (lf 8597653483974694) (lf 13449173914926142) (lf 13449173914926142))))) (node (node (node (node (lf 4650039322884967428) (lf 209815) (lf 6697285597029418) (lf 4650039322884967428)) (node (lf 30781297317) (lf 7893825645210640) (lf 30781297317) (lf 30781297317)) (node (lf 25685227187) (lf 8952248134058038) (lf 25685227187) (lf 25685227187)) (node (lf 114327) (lf 14312731057164) (lf 114327) (lf 114327))) (node (node (lf 22720877189) (lf 213313) (lf 6909080099649586) (lf 22720877189)) (node (lf 14373640747) (lf 12527377345560) (lf 14373640747) (lf 14373640747)) (node (lf 34275683999) (lf 30120394836) (lf 34275683999) (lf 34275683999)) (node (lf 115297) (lf 16242520911884) (lf 115297) (lf 115297))) (node (node (lf 6581132813) (lf 214393) (lf 6581132813) (lf 6581132813)) (node (lf 23533014671) (lf 7050089782607902) (lf 23533014671) (lf 23533014671)) (node (lf 5912387943877871624) (lf 29975142442) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267907625) (lf 8315214016566292) (lf 16267907625) (lf 16267907625))) (node (node (lf 20574972553) (lf 14045667956808) (lf 20574972553) (lf 20574972553)) (node (lf 7664854567) (lf 44101672) (lf 7664854567) (lf 7664854567)) (node (lf 13040393745) (lf 5991532002289672) (lf 13040393745) (lf 13040393745)) (node (lf 124531) (lf 6697697108586532) (lf 124531) (lf 124531)))) (node (node (node (lf 3412485) (lf 205077) (lf 8599303288299562) (lf 3412485)) (node (lf 31052354215) (lf 7191375148781584) (lf 31052354215) (lf 31052354215)) (node (lf 8809037429298330) (lf 34140126266) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 59093717) (lf 12666410125324) (lf 59093717) (lf 59093717))) (node (node (lf 11278859) (lf 210255) (lf 6909080904955960) (lf 11278859)) (node (lf 88621) (lf 7895063669542936) (lf 88621) (lf 88621)) (node (lf 17070641) (lf 29966229512) (lf 17070641) (lf 17070641)) (node (lf 120551) (lf 16795500060684) (lf 120551) (lf 120551))) (node (node (lf 21258769) (lf 13421542128656) (lf 21258769) (lf 21258769)) (node (lf 8737021457) (lf 27421874206) (lf 8737021457) (lf 8737021457)) (node (lf 104011) (lf 31197024304) (lf 104011) (lf 104011)) (node (lf 62773995) (lf 6908801195208724) (lf 62773995) (lf 62773995))) (node (node (lf 79499) (lf 58769443) (lf 79499) (lf 79499)) (node (lf 25683650215) (lf 6556823522405422) (lf 25683650215) (lf 25683650215)) (node (lf 30253882057) (lf 7329775102217224) (lf 30253882057) (lf 30253882057)) (node (lf 126583) (lf 8177090014781476) (lf 126583) (lf 126583)))) (node (node (node (lf 13491068014725) (lf 200999) (lf 14318368223280) (lf 13491068014725)) (node (lf 6587436553) (lf 8952243033784336) (lf 6587436553) (lf 6587436553)) (node (lf 8740695599) (lf 28504533056) (lf 8740695599) (lf 8740695599)) (node (lf 114397) (lf 16377544461324) (lf 114397) (lf 114397))) (node (node (lf 73231) (lf 210267) (lf 8177092699136056) (lf 73231)) (node (lf 14642600461) (lf 17475181277208) (lf 14642600461) (lf 14642600461)) (node (lf 5840189336935760900) (lf 28368203788) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625477) (lf 8386131711779854) (lf 28625477) (lf 28625477))) (node (node (lf 7400970914441363) (lf 17480959458328) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32662972051) (lf 23397948456) (lf 32662972051) (lf 32662972051)) (node (lf 31863445189) (lf 16247775352888) (lf 31863445189) (lf 31863445189)) (node (lf 62248653) (lf 11429457447972) (lf 62248653) (lf 62248653))) (node (node (lf 16530959) (lf 7891764060893200) (lf 16530959) (lf 16530959)) (node (lf 16257413687) (lf 7472854154121262) (lf 16257413687) (lf 16257413687)) (node (lf 108179) (lf 7330599735944200) (lf 108179) (lf 108179)) (node (lf 13237654558650424) (lf 15965226033190) (lf 13237654558650424) (lf 13237654558650424)))) (node (node (node (lf 70153) (lf 205107) (lf 16793889441840) (lf 70153)) (node (lf 22726658697) (lf 6415121007530008) (lf 22726658697) (lf 22726658697)) (node (lf 25954186935) (lf 17481623728200) (lf 25954186935) (lf 25954186935)) (node (lf 25475661) (lf 27938283532) (lf 25475661) (lf 25475661))) (node (node (lf 27829019279) (lf 201065) (lf 8319479992864828) (lf 27829019279)) (node (lf 8468586027) (lf 7893277768440862) (lf 8468586027) (lf 8468586027)) (node (lf 54365831) (lf 15349987703844) (lf 54365831) (lf 54365831)) (node (lf 29151847) (lf 6274108103346196) (lf 29151847) (lf 29151847))) (node (node (lf 14433815) (lf 13767291998254) (lf 14433815) (lf 14433815)) (node (lf 30696981) (lf 8950047231737896) (lf 30696981) (lf 30696981)) (node (lf 6020685853350202382) (lf 18266200072) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62770863) (lf 13078728564772) (lf 62770863) (lf 62770863))) (node (node (lf 25461273) (lf 6063276210278416) (lf 25461273) (lf 25461273)) (node (lf 25818393768) (lf 25012237366) (lf 25818393768) (lf 25818393768)) (node (lf 48729) (lf 8175849306094600) (lf 48729) (lf 48729)) (node (lf 66973375) (lf 8387371883595814) (lf 66973375) (lf 66973375))))) (node (node (node (node (lf 83589) (lf 201993) (lf 8597241703982122) (lf 83589)) (node (lf 8033879178167428) (lf 6768200607888400) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25416263323) (lf 8950049647657018) (lf 25416263323) (lf 25416263323)) (node (lf 8670640303869078) (lf 19876816908) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 22722978441) (lf 222127) (lf 8597929972496434) (lf 22722978441)) (node (lf 5372024290913567754) (lf 7894101596861464) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8950050334534814) (lf 34146942036) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 52837) (lf 14318905096204) (lf 52837) (lf 52837))) (node (node (lf 10876100105) (lf 221561) (lf 10876100105) (lf 10876100105)) (node (lf 32123999887) (lf 7894514719031326) (lf 32123999887) (lf 32123999887)) (node (lf 28104297097) (lf 14525355555882) (lf 28104297097) (lf 28104297097)) (node (lf 12674634408824872) (lf 12939141603348) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 29173822101) (lf 52528712) (lf 29173822101) (lf 29173822101)) (node (lf 5588619561984091174) (lf 25009615916) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 13040390673) (lf 8313700577454088) (lf 13040390673) (lf 13040390673)) (node (lf 64349875) (lf 8316178236731428) (lf 64349875) (lf 64349875)))) (node (node (node (lf 5511685) (lf 220441) (lf 8601364872617002) (lf 5511685)) (node (lf 31052353159) (lf 26881331216) (lf 31052353159) (lf 31052353159)) (node (lf 16021037) (lf 7895069038252096) (lf 16021037) (lf 16021037)) (node (lf 59093657) (lf 14315683858444) (lf 59093657) (lf 59093657))) (node (node (lf 53288587) (lf 218447) (lf 8597930777802808) (lf 53288587)) (node (lf 14642600491) (lf 7262019845134360) (lf 14642600491) (lf 14642600491)) (node (lf 50691773) (lf 15352396292104) (lf 50691773) (lf 50691773)) (node (lf 124651) (lf 16799258171404) (lf 124651) (lf 124651))) (node (node (lf 27955371144) (lf 42803216) (lf 27955371144) (lf 27955371144)) (node (lf 10700453750265896) (lf 30106239006) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 53843595) (lf 14526162962482) (lf 53843595) (lf 53843595)) (node (lf 65920747) (lf 7331288541329428) (lf 65920747) (lf 65920747))) (node (node (lf 49102491) (lf 17484863044704) (lf 49102491) (lf 49102491)) (node (lf 33201942183) (lf 24473267246) (lf 33201942183) (lf 33201942183)) (node (lf 30253882001) (lf 6485625043702792) (lf 30253882001) (lf 30253882001)) (node (lf 66973427) (lf 8601226628356132) (lf 66973427) (lf 66973427)))) (node (node (node (lf 18616839) (lf 208167) (lf 16792278822960) (lf 18616839)) (node (lf 14103629321) (lf 5921852599843864) (lf 14103629321) (lf 14103629321)) (node (lf 17062723119) (lf 17480549986368) (lf 17062723119) (lf 17062723119)) (node (lf 113307) (lf 12667215434764) (lf 113307) (lf 113307))) (node (node (lf 6316367371) (lf 213345) (lf 8600954434801720) (lf 6316367371)) (node (lf 14645746189) (lf 6766965536346142) (lf 14645746189) (lf 14645746189)) (node (lf 28641168005) (lf 28358762516) (lf 28641168005) (lf 28641168005)) (node (lf 26511909) (lf 8175437794537486) (lf 26511909) (lf 26511909))) (node (node (lf 40184467) (lf 26213937182) (lf 40184467) (lf 40184467)) (node (lf 16654588003474) (lf 7471616398224424) (lf 16654588003474) (lf 16654588003474)) (node (lf 15146256012484) (lf 16247776401468) (lf 15146256012484) (lf 15146256012484)) (node (lf 62233261) (lf 11704335356964) (lf 62233261) (lf 62233261))) (node (node (lf 15281266963606) (lf 5921851526102032) (lf 15281266963606) (lf 15281266963606)) (node (lf 17068569) (lf 27426068526) (lf 17068569) (lf 17068569)) (node (lf 6128138514200037396) (lf 7331012052807688) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66975467) (lf 6626916315456550) (lf 66975467) (lf 66975467)))) (node (node (node (lf 9808654857) (lf 220469) (lf 16248963387440) (lf 9808654857)) (node (lf 24874666633) (lf 7892864646271000) (lf 24874666633) (lf 24874666633)) (node (lf 25954184863) (lf 15420574711884) (lf 25954184863) (lf 25954184863)) (node (lf 115421) (lf 12668289180684) (lf 115421) (lf 115421))) (node (node (lf 27824823943) (lf 199021) (lf 7331843934292030) (lf 27824823943)) (node (lf 6589009423) (lf 6556821374921758) (lf 6589009423) (lf 6589009423)) (node (lf 10890808901) (lf 15972892200996) (lf 10890808901) (lf 10890808901)) (node (lf 29150759) (lf 6907426805663764) (lf 29150759) (lf 29150759))) (node (node (lf 48050839) (lf 51211318) (lf 48050839) (lf 48050839)) (node (lf 14961173) (lf 8950596987555880) (lf 14961173) (lf 14961173)) (node (lf 32132402831) (lf 14311925749768) (lf 32132402831) (lf 32132402831)) (node (lf 34288279215) (lf 16239836553252) (lf 34288279215) (lf 34288279215))) (node (node (lf 20003) (lf 7892863572529168) (lf 20003) (lf 20003)) (node (lf 25818386584) (lf 25817546806) (lf 25818386584) (lf 25818386584)) (node (lf 60999) (lf 8177086256685064) (lf 60999) (lf 60999)) (node (lf 130753) (lf 8600952018882598) (lf 130753) (lf 130753))))) (node (node (node (node (lf 83591) (lf 199949) (lf 8597654020845610) (lf 83591)) (node (lf 7394316839) (lf 8949631693648912) (lf 7394316839) (lf 7394316839)) (node (lf 25684698795) (lf 27429214266) (lf 25684698795) (lf 25684698795)) (node (lf 31765077) (lf 13488899500044) (lf 31765077) (lf 31765077))) (node (node (lf 5921439234722948) (lf 206149) (lf 8598479728314418) (lf 5921439234722948)) (node (lf 25144153739) (lf 7190826466705432) (lf 25144153739) (lf 25144153739)) (node (lf 98881) (lf 66649208) (lf 98881) (lf 98881)) (node (lf 58987) (lf 15968447265804) (lf 58987) (lf 58987))) (node (node (lf 6581131785) (lf 210303) (lf 6581131785) (lf 6581131785)) (node (lf 16380782793894) (lf 7191377027829790) (lf 16380782793894) (lf 16380782793894)) (node (lf 29180138121) (lf 16246161070122) (lf 29180138121) (lf 29180138121)) (node (lf 61197001) (lf 6486176410133524) (lf 61197001) (lf 61197001))) (node (node (lf 14868143221908) (lf 15420594372684) (lf 14868143221908) (lf 14868143221908)) (node (lf 24878343847) (lf 26888671276) (lf 24878343847) (lf 24878343847)) (node (lf 30253883085) (lf 6274106492733448) (lf 30253883085) (lf 30253883085)) (node (lf 125557) (lf 7331290688813092) (lf 125557) (lf 125557)))) (node (node (node (lf 18098693) (lf 205089) (lf 14317562913840) (lf 18098693)) (node (lf 8104935117636742) (lf 14038132103184) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 49641133) (lf 7895343916161088) (lf 49641133) (lf 49641133)) (node (lf 47691) (lf 11704602217484) (lf 47691) (lf 47691))) (node (node (lf 10339228171) (lf 212309) (lf 8316593237949496) (lf 10339228171)) (node (lf 8199099917) (lf 8950869717981208) (lf 8199099917) (lf 8199099917)) (node (lf 35395) (lf 28358748172) (lf 35395) (lf 35395)) (node (lf 124579) (lf 6485625849009166) (lf 124579) (lf 124579))) (node (node (lf 75283) (lf 13421544225816) (lf 75283) (lf 75283)) (node (lf 10700453749739536) (lf 34132786206) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 8247326714725514) (lf 16246163167282) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61707947) (lf 8598063384919060) (lf 61707947) (lf 61707947))) (node (node (lf 58030741) (lf 66684542) (lf 58030741) (lf 58030741)) (node (lf 8668024526163094) (lf 25010140206) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 54891153) (lf 12662652035080) (lf 54891153) (lf 54891153)) (node (lf 64868023) (lf 6485629070234662) (lf 64868023) (lf 64868023)))) (node (node (node (lf 43848327) (lf 207147) (lf 15968178829360) (lf 43848327)) (node (lf 7661177353) (lf 7047752515075096) (lf 7661177353) (lf 7661177353)) (node (lf 17062196791) (lf 27432884296) (lf 17062196791) (lf 17062196791)) (node (lf 128723) (lf 15965762901004) (lf 128723) (lf 128723))) (node (node (lf 21378702987) (lf 220075) (lf 8316593774820412) (lf 21378702987)) (node (lf 31859235493) (lf 11566109970462) (lf 31859235493) (lf 31859235493)) (node (lf 8036082504795268) (lf 14522669618212) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 8597925140658190) (lf 61196965) (lf 61196965))) (node (node (lf 55915157) (lf 13770111881256) (lf 55915157) (lf 55915157)) (node (lf 14968357) (lf 6768203829113896) (lf 14968357) (lf 14968357)) (node (lf 16247379040964) (lf 16795926849616) (lf 16247379040964) (lf 16247379040964)) (node (lf 17074804303) (lf 6696735035905060) (lf 17074804303) (lf 17074804303))) (node (node (lf 8139281) (lf 6555170228419600) (lf 8139281) (lf 8139281)) (node (lf 31748633) (lf 30110433326) (lf 31748633) (lf 31748633)) (node (lf 32940337813) (lf 8597649457442824) (lf 32940337813) (lf 32940337813)) (node (lf 17488499299514) (lf 6908803611127846) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 4758337233298133508) (lf 219447) (lf 6627330242932786) (lf 4758337233298133508)) (node (lf 12667110115464) (lf 23125317656) (lf 12667110115464) (lf 12667110115464)) (node (lf 25684700847) (lf 34144844876) (lf 25684700847) (lf 25684700847)) (node (lf 49759) (lf 16241715602444) (lf 49759) (lf 49759))) (node (node (lf 7258857692533894) (lf 197999) (lf 8177093504442430) (lf 7258857692533894)) (node (lf 14911036943) (lf 8949358694788126) (lf 14911036943) (lf 14911036943)) (node (lf 14112034313) (lf 16385209064484) (lf 14112034313) (lf 14112034313)) (node (lf 61197991) (lf 8596276678510612) (lf 61197991) (lf 61197991))) (node (node (lf 48053911) (lf 15419384053818) (lf 48053911) (lf 48053911)) (node (lf 30702117) (lf 14041353328680) (lf 30702117) (lf 30702117)) (node (lf 8389164252630158) (lf 5780013451320328) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 122601) (lf 6626916047021092) (lf 122601) (lf 122601))) (node (node (lf 85667) (lf 23123220496) (lf 85667) (lf 85667)) (node (lf 8202774059) (lf 26891292726) (lf 8202774059) (lf 8202774059)) (node (lf 114393) (lf 8600947992350728) (lf 114393) (lf 114393)) (node (lf 197891) (lf 12667215437866) (lf 197891) (lf 197891)))))) (node (node (node (node (node (lf 5639) (lf 205711) (lf 16240641859626) (lf 5639)) (node (lf 26497573) (lf 11976547785744) (lf 26497573) (lf 26497573)) (node (lf 5660817894048293930) (lf 28501911606) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126675) (lf 12663457324044) (lf 126675) (lf 126675))) (node (node (lf 27017941639) (lf 199997) (lf 8316180115779634) (lf 27017941639)) (node (lf 87595) (lf 7190139271932952) (lf 87595) (lf 87595)) (node (lf 34275686047) (lf 54063182) (lf 34275686047) (lf 34275686047)) (node (lf 114383) (lf 13493731356684) (lf 114383) (lf 114383))) (node (node (lf 74257) (lf 203659) (lf 8600957656027216) (lf 74257)) (node (lf 14910510607) (lf 12803060560926) (lf 14910510607) (lf 14910510607)) (node (lf 14114132489) (lf 15349182918694) (lf 14114132489) (lf 14114132489)) (node (lf 60657319) (lf 6485626654315540) (lf 60657319) (lf 60657319))) (node (node (lf 7656974857) (lf 15419385626688) (lf 7656974857) (lf 7656974857)) (node (lf 10844766128850964) (lf 28498241576) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 10892384785) (lf 8172550771186696) (lf 10892384785) (lf 10892384785)) (node (lf 121553) (lf 8386134664569892) (lf 121553) (lf 121553)))) (node (node (node (lf 99987) (lf 200975) (lf 8176266186360874) (lf 99987)) (node (lf 24607806119) (lf 13213498376208) (lf 24607806119) (lf 24607806119)) (node (lf 8809175004832938) (lf 30113579066) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 31765065) (lf 11704333781004) (lf 31765065) (lf 31765065))) (node (node (lf 7048439728771716) (lf 216393) (lf 8600953629495346) (lf 7048439728771716)) (node (lf 8245123388097674) (lf 7191376222523416) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17071665) (lf 15346759126024) (lf 17071665) (lf 17071665)) (node (lf 124645) (lf 16793889441804) (lf 124645) (lf 124645))) (node (node (lf 12853769) (lf 219519) (lf 12853769) (lf 12853769)) (node (lf 8737021485) (lf 8950595645378590) (lf 8737021485) (lf 8737021485)) (node (lf 8177644761352328) (lf 29978816560) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29153899) (lf 8597238751192084) (lf 29153899) (lf 29153899))) (node (node (lf 15482395) (lf 55658068) (lf 15482395) (lf 15482395)) (node (lf 33201943223) (lf 30109909036) (lf 33201943223) (lf 33201943223)) (node (lf 59089615) (lf 8596275067897864) (lf 59089615) (lf 59089615)) (node (lf 32946899156) (lf 8316590553594916) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 43330181) (lf 207141) (lf 12943973445680) (lf 43330181)) (node (lf 5513169417) (lf 28491950096) (lf 5513169417) (lf 5513169417)) (node (lf 8740697647) (lf 27699223616) (lf 8740697647) (lf 8740697647)) (node (lf 63051) (lf 13491315428364) (lf 63051) (lf 63051))) (node (node (lf 9434640309819914) (lf 214359) (lf 8317005554812984) (lf 9434640309819914)) (node (lf 14642600485) (lf 30104666136) (lf 14642600485) (lf 14642600485)) (node (lf 11428729413) (lf 55336972) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 14312731074574) (lf 27576901) (lf 27576901))) (node (node (lf 47000211) (lf 26212364312) (lf 47000211) (lf 47000211)) (node (lf 30176819) (lf 6767379195386920) (lf 30176819) (lf 30176819)) (node (lf 14651005453) (lf 14318369022008) (lf 14651005453) (lf 14651005453)) (node (lf 12814616116631596) (lf 8599300335509524) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 29577262228) (lf 6765864145661968) (lf 29577262228) (lf 29577262228)) (node (lf 14970409) (lf 7894516866514990) (lf 14970409) (lf 14970409)) (node (lf 109267) (lf 16236078456840) (lf 109267) (lf 109267)) (node (lf 13237654830231608) (lf 12941557522470) (lf 13237654830231608) (lf 13237654830231608)))) (node (node (node (lf 43855495) (lf 204081) (lf 16793084132400) (lf 43855495)) (node (lf 14105727497) (lf 10878109891608) (lf 14105727497) (lf 14105727497)) (node (lf 17062194735) (lf 30117249096) (lf 17062194735) (lf 17062194735)) (node (lf 8811378329097370) (lf 25248686092) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 27821153927) (lf 207203) (lf 8598481070491708) (lf 27821153927)) (node (lf 31724755620) (lf 6556271619103774) (lf 31724755620) (lf 31724755620)) (node (lf 60658375) (lf 15348377084964) (lf 60658375) (lf 60658375)) (node (lf 64342693) (lf 8601361114520590) (lf 64342693) (lf 64342693))) (node (node (lf 8139287) (lf 45172268) (lf 8139287) (lf 8139287)) (node (lf 30702131) (lf 7894516061208616) (lf 30702131) (lf 30702131)) (node (lf 6020121941324106766) (lf 10188741416968) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62772911) (lf 12254091698212) (lf 62772911) (lf 62772911))) (node (node (lf 25461279) (lf 10877036149776) (lf 25461279) (lf 25461279)) (node (lf 24878338713) (lf 6768205708162102) (lf 24878338713) (lf 24878338713)) (node (lf 8600134121530516) (lf 8597924335351816) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13449173378055230) (lf 8316453383075878) (lf 13449173378055230) (lf 13449173378055230))))) (node (node (node (node (lf 69253) (lf 220075) (lf 7330604299346986) (lf 69253)) (node (lf 30780246661) (lf 12526303603728) (lf 30780246661) (lf 30780246661)) (node (lf 25685227179) (lf 47771702) (lf 25685227179) (lf 25685227179)) (node (lf 126663) (lf 16236883745804) (lf 126663) (lf 126663))) (node (node (lf 27015844485) (lf 215361) (lf 7331292567861298) (lf 27015844485)) (node (lf 5370334616419582986) (lf 24467500056) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34275679903) (lf 8952252160589908) (lf 34275679903) (lf 34275679903)) (node (lf 12391577405141072) (lf 16379960389644) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 10876100109) (lf 215971) (lf 10876100109) (lf 10876100109)) (node (lf 32123999911) (lf 7190827272011806) (lf 32123999911) (lf 32123999911)) (node (lf 31325523653) (lf 14523744937002) (lf 31325523653) (lf 31325523653)) (node (lf 12674634408839240) (lf 8596688995374100) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 24870465173) (lf 14183106911304) (lf 24870465173) (lf 24870465173)) (node (lf 8470687271) (lf 7189592200469548) (lf 8470687271) (lf 8470687271)) (node (lf 13040392777) (lf 10188748761096) (lf 13040392777) (lf 13040392777)) (node (lf 30729779) (lf 6908803342692388) (lf 30729779) (lf 30729779)))) (node (node (node (lf 5509637) (lf 211225) (lf 8319477576945706) (lf 5509637)) (node (lf 31048683143) (lf 7261743893483536) (lf 31048683143) (lf 31048683143)) (node (lf 8809174868251802) (lf 7191381591232576) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 56994505) (lf 12941289080844) (lf 56994505) (lf 56994505))) (node (node (lf 11279883) (lf 213327) (lf 7331293373167672) (lf 11279883)) (node (lf 6588487205) (lf 13764327936024) (lf 6588487205) (lf 6588487205)) (node (lf 17068593) (lf 15349175054344) (lf 17068593) (lf 17068593)) (node (lf 124647) (lf 16248963387404) (lf 124647) (lf 124647))) (node (node (lf 28089589385) (lf 14044983498768) (lf 28089589385) (lf 28089589385)) (node (lf 8737020433) (lf 27690310686) (lf 8737020433) (lf 8737020433)) (node (lf 20748875) (lf 32804497456) (lf 20748875) (lf 20748875)) (node (lf 65919723) (lf 7331013663420436) (lf 65919723) (lf 65919723))) (node (node (lf 95899) (lf 58803808) (lf 95899) (lf 95899)) (node (lf 25683650199) (lf 6767929756511278) (lf 25683650199) (lf 25683650199)) (node (lf 54893257) (lf 8174200038640648) (lf 54893257) (lf 54893257)) (node (lf 33354359) (lf 8388196248887332) (lf 33354359) (lf 33354359)))) (node (node (node (lf 69127) (lf 202023) (lf 15967641956400) (lf 69127)) (node (lf 14105727527) (lf 37810192) (lf 14105727527) (lf 14105727527)) (node (lf 8740695583) (lf 15418964099136) (lf 8740695583) (lf 8740695583)) (node (lf 113363) (lf 16789862894604) (lf 113363) (lf 113363))) (node (node (lf 6316368399) (lf 212315) (lf 8388198933241912) (lf 6316368399)) (node (lf 8199096845) (lf 34131213336) (lf 8199096845) (lf 8199096845)) (node (lf 28642218693) (lf 29978816524) (lf 28642218693) (lf 28642218693)) (node (lf 28625445) (lf 8597237945885710) (lf 28625445) (lf 28625445))) (node (node (lf 76309) (lf 13426109218846) (lf 76309) (lf 76309)) (node (lf 32664020627) (lf 8948810281147432) (lf 32664020627) (lf 32664020627)) (node (lf 31864494789) (lf 16795920558136) (lf 31864494789) (lf 31864494789)) (node (lf 62248621) (lf 6485353923890212) (lf 62248621) (lf 62248621))) (node (node (lf 5155429569463331854) (lf 10464719286288) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255315497) (lf 13767280726062) (lf 16255315497) (lf 16255315497)) (node (lf 109141) (lf 8597237140579336) (lf 109141) (lf 109141)) (node (lf 128635) (lf 16240104988710) (lf 128635) (lf 128635)))) (node (node (node (lf 5509489161) (lf 211253) (lf 15970863194160) (lf 5509489161)) (node (lf 31317118629) (lf 6766964731039768) (lf 31317118629) (lf 31317118629)) (node (lf 25954186927) (lf 34143796296) (lf 25954186927) (lf 25954186927)) (node (lf 24422989) (lf 31165800460) (lf 24422989) (lf 24422989))) (node (node (lf 23529856651) (lf 202089) (lf 8600954971672636) (lf 23529856651)) (node (lf 6589011471) (lf 11978426833950) (lf 6589011471) (lf 6589011471)) (node (lf 60657287) (lf 14527769911332) (lf 60657287) (lf 60657287)) (node (lf 31248999) (lf 6485214337452052) (lf 31248999) (lf 31248999))) (node (node (lf 40185491) (lf 45696558) (lf 40185491) (lf 40185491)) (node (lf 16020005) (lf 7472853348814888) (lf 16020005) (lf 16020005)) (node (lf 32132931215) (lf 12662652016648) (lf 32132931215) (lf 32132931215)) (node (lf 66969295) (lf 13491046998052) (lf 66969295) (lf 66969295))) (node (node (lf 25461265) (lf 6133644954980368) (lf 25461265) (lf 25461265)) (node (lf 25818393752) (lf 8949636793922614) (lf 25818393752) (lf 25818393752)) (node (lf 45639) (lf 8598061774306312) (lf 45639) (lf 45639)) (node (lf 66969279) (lf 8177090283216934) (lf 66969279) (lf 66969279))))) (node (node (node (node (lf 99973) (lf 206089) (lf 6908804147998762) (lf 99973)) (node (lf 15690632610948) (lf 7894100523119632) (lf 15690632610948) (lf 15690632610948)) (node (lf 33738290867) (lf 7895068232945722) (lf 33738290867) (lf 33738290867)) (node (lf 111193) (lf 12251944200204) (lf 111193) (lf 111193))) (node (node (lf 27017945737) (lf 198981) (lf 8316592432643122) (lf 27017945737)) (node (lf 25144679083) (lf 12802255254552) (lf 25144679083) (lf 25144679083)) (node (lf 8950050334530718) (lf 58781792) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 54885) (lf 15968178829324) (lf 54885) (lf 54885))) (node (node (lf 12853775) (lf 199555) (lf 12853775) (lf 12853775)) (node (lf 25681546895) (lf 13215377424414) (lf 25681546895) (lf 25681546895)) (node (lf 31329718981) (lf 14526160865322) (lf 31329718981) (lf 31329718981)) (node (lf 12674634408300584) (lf 14313536380948) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 29173822089) (lf 17481633430600) (lf 29173822089) (lf 29173822089)) (node (lf 5588619561984091158) (lf 25814925356) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 11827525788405776) (lf 8595175556261896) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 64874163) (lf 8386546981433380) (lf 64874163) (lf 64874163)))) (node (node (node (lf 9705989) (lf 210207) (lf 12668289180720) (lf 9705989)) (node (lf 6415535501558918) (lf 8950593766330384) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 21723960603692) (lf 26893914176) (lf 21723960603692) (lf 21723960603692)) (node (lf 56988313) (lf 15964957591564) (lf 56988313) (lf 56988313))) (node (node (lf 44906123) (lf 201041) (lf 6909218343910456) (lf 44906123)) (node (lf 8199099941) (lf 7895338547451928) (lf 8199099941) (lf 8199099941)) (node (lf 50691769) (lf 15971274248200) (lf 50691769) (lf 50691769)) (node (lf 120515) (lf 6485213532145678) (lf 120515) (lf 120515))) (node (node (lf 54600334) (lf 37783056) (lf 54600334) (lf 54600334)) (node (lf 10699422554935312) (lf 8952244912832542) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 61710027) (lf 14527773581362) (lf 61710027) (lf 61710027)) (node (lf 62772939) (lf 8316450967156756) (lf 62772939) (lf 62772939))) (node (node (lf 49100435) (lf 83576) (lf 49100435) (lf 49100435)) (node (lf 6697699689188502) (lf 6768204634420270) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 54893201) (lf 7330049980126216) (lf 54893201) (lf 54893201)) (node (lf 64874167) (lf 8601364067310628) (lf 64874167) (lf 64874167)))) (node (node (node (lf 10231303) (lf 197931) (lf 13081949796400) (lf 10231303)) (node (lf 7663276581) (lf 6132958833949720) (lf 7663276581) (lf 7663276581)) (node (lf 17062723103) (lf 34141699136) (lf 17062723103) (lf 17062723103)) (node (lf 128735) (lf 12942094390284) (lf 128735) (lf 128735))) (node (node (lf 10615537167) (lf 215393) (lf 8390123078604856) (lf 10615537167)) (node (lf 25412589221) (lf 7189178004557854) (lf 25412589221) (lf 25412589221)) (node (lf 28642216581) (lf 14526155098132) (lf 28642216581) (lf 28642216581)) (node (lf 62247653) (lf 8316175283941390) (lf 62247653) (lf 62247653))) (node (node (lf 28628560531) (lf 42810398) (lf 28628560531) (lf 28628560531)) (node (lf 16655124874386) (lf 12529524829224) (lf 16655124874386) (lf 16655124874386)) (node (lf 16245767640260) (lf 16795921606716) (lf 16245767640260) (lf 16245767640260)) (node (lf 31869737645) (lf 6274522567693348) (lf 31869737645) (lf 31869737645))) (node (node (lf 15281266963598) (lf 6062589015505936) (lf 15281266963598) (lf 15281266963598)) (node (lf 31752761) (lf 27694505006) (lf 31752761) (lf 31752761)) (node (lf 6128983214411523092) (lf 8175436989231112) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66975419) (lf 8175028698899494) (lf 66975419) (lf 66975419)))) (node (node (node (lf 4757210232804084740) (lf 210231) (lf 16798721298480) (lf 4757210232804084740)) (node (lf 31321313957) (lf 11565304664088) (lf 31321313957) (lf 31321313957)) (node (lf 25954180767) (lf 30118297676) (lf 25954180767) (lf 25954180767)) (node (lf 58043085) (lf 12943168136204) (lf 58043085) (lf 58043085))) (node (node (lf 27829018247) (lf 203117) (lf 8176268870715454) (lf 27829018247)) (node (lf 14911036967) (lf 6767927609027614) (lf 14911036967) (lf 14911036967)) (node (lf 14112034373) (lf 16246159497252) (lf 14112034373) (lf 14112034373)) (node (lf 62771943) (lf 7329639273875476) (lf 62771943) (lf 62771943))) (node (node (lf 41758355) (lf 17480967322678) (lf 41758355) (lf 41758355)) (node (lf 30700069) (lf 7262021992618024) (lf 30700069) (lf 30700069)) (node (lf 8389164252632262) (lf 16236078438408) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8953285932850350) (lf 16377276031012) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 22051) (lf 22586347536) (lf 22051) (lf 22051)) (node (lf 95803) (lf 8950049110786102) (lf 95803) (lf 95803)) (node (lf 60951) (lf 8317823746088968) (lf 60951) (lf 60951)) (node (lf 66962113) (lf 8601226896791590) (lf 66962113) (lf 66962113))))) (node (node (node (node (lf 99975) (lf 203021) (lf 8316453919946794) (lf 99975)) (node (lf 5298136284355380230) (lf 7050087903559696) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25684694683) (lf 27697650746) (lf 25684694683) (lf 25684694683)) (node (lf 23374361) (lf 14313536366604) (lf 23374361) (lf 23374361))) (node (node (lf 7047339141565572) (lf 209221) (lf 8177091893829682) (lf 7047339141565572)) (node (lf 31590275755) (lf 7261195211407384) (lf 31590275755) (lf 31590275755)) (node (lf 8740698673) (lf 28364553770) (lf 8740698673) (lf 8740698673)) (node (lf 54851) (lf 16243326221324) (lf 54851) (lf 54851))) (node (node (lf 10876099081) (lf 211867) (lf 10876099081) (lf 10876099081)) (node (lf 16378768215182) (lf 7261745772531742) (lf 16378768215182) (lf 16378768215182)) (node (lf 31327621769) (lf 16383600024618) (lf 31327621769) (lf 31327621769)) (node (lf 61196969) (lf 6626913899537428) (lf 61196969) (lf 61196969))) (node (node (lf 7612489329617032) (lf 53560908) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 24878343831) (lf 14041890199596) (lf 24878343831) (lf 24878343831)) (node (lf 54894285) (lf 6485212726839304) (lf 54894285) (lf 54894285)) (node (lf 31779413) (lf 8175715625236516) (lf 31779413) (lf 31779413)))) (node (node (node (lf 18106885) (lf 198949) (lf 15966836646960) (lf 18106885)) (node (lf 8104935922943110) (lf 27418204176) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 50690733) (lf 14044574554176) (lf 50690733) (lf 50690733)) (node (lf 63069) (lf 22292745228) (lf 63069) (lf 63069))) (node (node (lf 10346570253) (lf 217429) (lf 8386961982651448) (lf 10346570253)) (node (lf 14645746219) (lf 27688737816) (lf 14645746219) (lf 14645746219)) (node (lf 101059) (lf 28362950668) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 8174475721856014) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13380115) (lf 13422886408216) (lf 13380115) (lf 13380115)) (node (lf 91699) (lf 7189454224644136) (lf 91699) (lf 91699)) (node (lf 105037) (lf 16247773780018) (lf 105037) (lf 105037)) (node (lf 8812479994762410) (lf 7331838297147412) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 49362068) (lf 5569595485728784) (lf 49362068) (lf 49362068)) (node (lf 8668436978551958) (lf 8949635720180782) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 59089553) (lf 12937530990600) (lf 59089553) (lf 59089553)) (node (lf 17487962426550) (lf 8315216432485414) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 52236935) (lf 208171) (lf 16243057784880) (lf 52236935)) (node (lf 14107824677) (lf 7188490004479000) (lf 14107824677) (lf 14107824677)) (node (lf 8471207455) (lf 7895482428857416) (lf 8471207455) (lf 8471207455)) (node (lf 108187) (lf 16240641856524) (lf 108187) (lf 108187))) (node (node (lf 23526186635) (lf 221537) (lf 8598068753628220) (lf 23526186635)) (node (lf 25278370980) (lf 22590017566) (lf 25278370980) (lf 25278370980)) (node (lf 8036632260609156) (lf 15347303339044) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64346853) (lf 8175850111400974) (lf 64346853) (lf 64346853))) (node (node (lf 28628560517) (lf 51204136) (lf 28628560517) (lf 28628560517)) (node (lf 14968341) (lf 8949634914874408) (lf 14968341) (lf 14968341)) (node (lf 106063) (lf 16798746208360) (lf 106063) (lf 106063)) (node (lf 17074789935) (lf 7330053738222628) (lf 17074789935) (lf 17074789935))) (node (node (lf 17055257) (lf 6766276462525456) (lf 17055257) (lf 17055257)) (node (lf 16257413657) (lf 8952247060316206) (lf 16257413657) (lf 16257413657)) (node (lf 32941386389) (lf 6909074462504968) (lf 32941386389) (lf 32941386389)) (node (lf 130687) (lf 7331016079339558) (lf 130687) (lf 130687)))) (node (node (node (lf 20573393543) (lf 220471) (lf 6697698987634738) (lf 20573393543)) (node (lf 15967659052196) (lf 6415533324393496) (lf 15967659052196) (lf 15967659052196)) (node (lf 25684700831) (lf 28508203086) (lf 25684700831) (lf 25684700831)) (node (lf 48719) (lf 16379155080204) (lf 48719) (lf 48719))) (node (node (lf 7259957204161670) (lf 201071) (lf 8601230118017086) (lf 7259957204161670)) (node (lf 8468059687) (lf 6768202486936606) (lf 8468059687) (lf 8468059687)) (node (lf 14114132549) (lf 16795915315236) (lf 14114132549) (lf 14114132549)) (node (lf 64872167) (lf 7329776712829972) (lf 64872167) (lf 64872167))) (node (node (lf 48049799) (lf 25007288378) (lf 48049799) (lf 48049799)) (node (lf 30702101) (lf 27424495656) (lf 30702101) (lf 30702101)) (node (lf 8389164117101710) (lf 9776431897608) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62771921) (lf 6697284791723044) (lf 62771921) (lf 62771921))) (node (node (lf 87715) (lf 6415532250651664) (lf 87715) (lf 87715)) (node (lf 8202774043) (lf 7895342573983798) (lf 8202774043) (lf 8202774043)) (node (lf 111303) (lf 8601222870259720) (lf 111303) (lf 111303)) (node (lf 199555) (lf 12942094393386) (lf 199555) (lf 199555)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ea87366f54e638b99b261209b860fd855a4b59b6e3989baa13584ee8dd9b5a8a79bea1c5a396379a21e42b90b242d8f1a3ca8ffe401900a6fd90c242691ca36284460048d423949bee16e9bc28e4c95a19a4e638e4a2e66c983f68e6a21e3ca9bf61b9a39d397ce5e3988ccd8e6d2d66dba38e8e590ae3ff90c28e4a39a8e7c87a6f0639b15684826e1895219a63978db9b858e3db6e8e39b858e4d2d66db855a8b99b260a39b860fda30a1a89bf61c5a3766ea86e66f085ba6ba9bee0568e5214a90ae42c8ffe40190c2426809e8e3e29e176875a6f5409f6ea828e0fd86ae3cc8d761a8808e1209b86027875a8d99bd5027c716659996a6d6843e02780ae0149b0a05a81628e2c37a33363778dd9b6d4b5e2e66c9828e6e183f616b9bc24b5a30a1a89bf61b99baa1f187366f5893e60952d716b9bc2106855a0a3808e1209b860fd883a211884214b853a14f9bd624f92d635d8f2a0149bf602786e66ea84d613b9b5a6fa85e6379844619aa373425922e43052d76e19bc26f5893e0fda21e2ef9bf61b99baa13587c66d685e65e44bbf0fda21e6f5828e023996665a92d68dc89863338bbe3d4637335f805211a8d7e0148f7a0bf877d4b5c3f6887828e0239b86659996a13587c61cf87421f39b5a0b185e62ee92d630a8d7e27780518b9e2e66dba38616b841a8dc63870fda3863528d4e3739bf61bf9bc220986ae01085518e1c3f610c8022009a3861ab8d6a15463870a788262109bc21bf9bf68b38cf20e3634b6ba80226e183f6164859a6f09bee209a3498b9db868b9a2ef1599ae98b9e2ee1c5a3868e29bf61bc9baa13b9bea14384d68a79b5a120a38e3718dd28b99bee6f88a926ba638f37983f610c802601580961aa9aea6f88d6a8bc8a7e2a48eb26fb638b0fd8dce3ca843200986a98e1c50e156841a8e19baa13584ee8a79bea8e29bee3948d86148a25742b8ffe47aa2558e2c5ba8dcdbc21bfa3818bbc50e1209b868bba3868dc9ba98e1c41a1bca3836fda37f3ca8f458bbe37a6ea86e21bc9bc28bb9bf58dec50e8ddc4826e1a37313584ee6d6a29e6fa8de6110909a40190b28dbdaea8dac15a159851d8bbc4826e183f63738f2a10c802600b8056025a30a6ba9be2206815a1599bd6176851e42b90b23ff9006430909a8bb9b5a1359baa8d9c94619a62ef1108dd637aa2ee35f9bf22a48e5a6fb6363426a35f48c90b1436c3f60088431403d00e436635b0d788518d5c3f610c635325f809637489b98d3c97e0258dd226f634b39985518d1c3f636e84258d0d22e42b633f31883418cec0321534abb301877d2abcaba3288aad8cdc97e270805233da33329a8ab18cbc03627482c631b8a518cace92064a32747ca32346890418c7cc5e8c6ccf22f363138c490ad8c5d03e48391358c4cffe8bb630f0a5837d8c2cf2a1ab63070fd84218c0c3f60258dd210a62ff48390854b2d2ca1af86d26ea9b4210c84266e184ee13592c66fa62fb39e817215462f72099bc15c7cdce3ca86ae009843159fc16638592ca10c8d4a371854e18a8f154b1d71e6d68e16127967e37985d24b192ca00980561079aea4fda2f26db862a3c58e663ac62f3056a2ee3ff909642b844214787161a087ee1a89b998bbd036064571f6d692ca5c7a2eb8a785ea17b9b0a6fc816639c854d8b9cd823719bee39485228b8ce8e42b922e47a62df1a886a60098d4e10c53f76ba9b0a09a821a4fd62db3388c5a34962d70fb80ae180844541bd23e41b62d33318aa9081cbf241c921e4634203080803208162cf3ca8f4d8b2db426f086f66c962c710083560d786ad8b0c0a637984454ebc39a4eb62bf2fe8bf68aec35a8adc17233362b32fe8bf6058a2af05a8ccd8aac16639985558a9ce063968eed8a8d21a487911d488d222453d20a453629f6d69b861759b6d2ddcd0a3198b76349629b071a28d6d3cd0a2e38c5a30a5b4712784866d15b176c59b2e1b49b4d6c5c6da1b59b158a5c2c60e062933428b3a2988af18a3c3520e94a2f343a269287ca2e2878c298a2c40220e86ae35a85498a1ce7615362833ed8fb235f4a570d98051292ca562ff8a4989fc97e2f08dca270627b0fd8dd210c62770d5835a014627331b834189bd1aa38bd23645e4e2b38b8d2a38a516b0d981752a5ca5e2a5501f407916989ac9ca2be62673eb8f321ab62636d49b7a1299b89897ce72155625b3dd892d0d1c546153835e39d8e7a33343330d18c060cc516f20c816e154484f44c923245b484b2138cca21262573948e89894c63611f624f0da83a9892c78a222a2471a0872d890c2d60a8831588fc682219870588ecc561e88f8d88dc2ba88bc3360ce812a1f6562f58ba22e59983c6524622f0f383de4f3562f58b989e0f2944d31dcc7658b989e0f0954531de22e59983be5624bdb2e28bda31d8bad88cc3520ea551b54687aa1e497e5546d5461e2951988bc3da0f394cd88accda33e8b263128d1d889cd72352a2230238431887c28e1aa621b0f98411) (ReplayFast.packedGroup 6 0x8c286a26fd87161b99baa13584ee1cd9b5a6fa88436f58de617991d219a452b48b9095108db860fd83ea0fb83f26d69b6e6e684221359baa14a841a16b9bc21b886e62549b266fd828e8c28f2a14e853e14b883a21188422ef452b0fa9b5a10884d66ea83f26e683ee6db83f68e19b26023828e10c8d4e37386ae6fd88261b99bc1108c3ee6db83f610883e237185b210944230fc9b9a0fb9b6e0fd855a8d284210f8c01221b83e26fd400b6e183f6002852a15690ce1094d971669ae914ac00a0fd852a371842610b85ba0239bc26c986fe1b29bf68df9b9914ac00a0049bf621b83e26db86926fb8d9634f9be26ba815a2a4a2e214a4d3f0fd8096374842d34ecd962a48e9121bc0126fd9bee6e183f68c084261089be23518dba007808e6fa9aea2ab9b262a493f61b686f24b18f166e69baa1cea2511a4c0126fd9bee6e183f63928e4e3949bf26db83e28c084226f880221539aea2ab862a2a493f50f8dbee6e183f616b9bc26ba86e61b386fe6ea9b9a6c9808e0a3842e3538dba374a21e1ab9bea6f88aae1ce873614b8a926d683e26f540136fb9b860fd8dce109842e009802e01580960239aea6f88aae6c98a920048e4a3938e526fc9b6e16b9bc21b886ca6ea9b9a3caa30a1aa8d7e20e852e1ce8dee6f59b5a6fa83e312785e65a440136fb8d9a2a4897a3738e8e47b91f2402901644d90422668b9e064815a6db85ae6f086ca8b39b99002db86120886e6e6907a0029baa1ad86be1b0a28a3989bc26c99bf66db855a10585ba8e59aea6fb90ae42c8e523ff900643091ea4268e0219a8e8e1e28d2a36184426fa84de6d6400b41e886e6e6848213584ee6d69bea379800a1a484163a185ae16c9bc26fb86ca1b38d866c99bf634e83e2004897a34f84466f8909689f8ffe29f91ea3a34d3b34e868611090963ff91ea3a243e36e184ee6fa9bc21359b5a37984820f884424258ffe43543e36e184ee6fa9bee3619bc21359b5a37984821c587226f590d63ff90964708d423939bf20f8844602b9b090f8c6220f850d7430a3913a1c00a13b9bea1359b5a379907a21b9b9a1209b6e8dda3961a190b2401909a11180124359bee3618e85435c4d66d684ee6fa8de6120907a1a49b6e8e590b2401909a1118012003800242d900a47290ae3ff903621b9b9a8dd8686105800a16e9bc26ba86ca1b39b266fd90d66f8a27e29f8191435cd8e3508e563bc9bf1062c242062469300284ee6fa84d66d68de641e886e6e684826e183f64b580220098056025841e0239aea6f89b2625e8d8e1b286da6f09bf61a49b6e8dea36a8bc868642d8a7e2a4900a6fb91ca3508e4a3ac469309f9be2363897a37992ca39985523ac881e29f9bd61c88442425909a3ff900644b90d626686922e78f1a3d352cb6f89aea6fb8aae2a492c94b5c00a13b9bea1359b5a379907a21b9b9a0fd84323608dc63748dce6fb9be26fd897a3c78e864039b6d474d0ca11090a3402909d403c3f610c8dd26f88dc66fb9b866ba8aae2a4967e4fd4e874b58e5242f8d4240691d1002db86002a2ee6db400b15684ee6fa84d66d68de641e886e6e684826e183f68b9800a6fc8e8610c8d4a3608dc63748dce1549bee6f89bf61658e4e25e8f1e6f08d4220791c66f590061c8909a1104e878b9855a13b9bea1359b5a379907a21b9b9a1209b860fd841e0239aea6c9859a16486da09f9bee6f09bf639985522079bd61c88f461108f1a428900e1a4400b8b9855a1359b5a41e886e6e684820fd8e72153862a1899b0a6f580ae1c8843e425909a3ff900644b91d640090d6471800a10c8056025808e6ba9be26c9815625e827e006400b13b9bea1359b5a379886e6e684823608dc63748dce6fb9be26fd897a3c78e2235086923cf8e8600289998b9c55a6e183f60088432433daea371859a6fb507b21b9b9a6e183f6174907a1568e626ea84d68ba9b59398c3f61af86c26c98e626fd507b21b9b9a0fd89466dba29e13584de6ea9bea1ad86be1b09bc26c99bf60238dce10c85ba6ba9bee0568d86394852a42b8ffe47a8e8e380ca7e2a4a27e6f849471749b860fd89466f5a28a6ea84d66d685ee17a9bf26c28e7205985562079bc21b39bf638083e36ba9bc21209b8625b895a6e18fde1f789320c08396090867a0f890ce48090798a2c3f61ad86be1b09bc26c99bf616b8e630238dce10c4e0337389466f59b86659996a2079bc21ad86ca6ea9b2613584ee1d2874e6d685ee17a9bf26c28aeb3d58bba2f08c2a29289820328aea38089e1251c5d26e183f617d85e617c9bf26d69b0a39c84d60599baa15386b616b9bc121bdb860fda2e66c9808e0a38e6288984323538dc688786ae6fb89468bd886e174a38e153a28a0599bd617c9b098bdc56a165910f8bd9b6d21bc48219a90c24318ffe40190ae44392d66db882621b9bc14b5ce5214849478b99b260fd808e3988432353a21e1c58dce6fd828e1ab9b864b59bc2209881a6db9bd68de89466ea52d71b9893e)) (q (ReplayFast.packedGroup 6 0x47091c6005815e6fc86366c250d70029b420f990d5147c00a6d0855e17484020f9a21e4b19b266fc807618d84126c2907e057922e42b851d47dc00a6d08d5e3818dfa6fc9bea36492c524fc7ee03191f66c28f2a24f9bf5109db86433873e47785d20029b4218588266f59bc21618425477c7ee1ce84020029b4247791f611b847e1398e066fa9bf236492c66db882620e9bc26f5858617d84254b1c4020029b420f9855e1788e5614890b6483908610480768879b2547dc73a47bc40200d86a9477c7ee1ce84023578f2a11f9bf60319b0a24f9b6e209900924fc00a6d08da60f985de157815e14790b6483908643540173958dda005473f433873a100800a6d086a61a88f2a0a39bf61c09b25109c73e24f90821098669433db861009b5a43385d217aa29e17b85e66c29bf26f5816639c883a15550cf6e1800a6d083e6433922e41f913641a90d743584111cfc00a6d083e621885861be9bf63ca873e6fb8d9e104a2ca01f9be23728bc23d3473f1008f2a1cf800a6d083e6659996a36f91d2104a2ca36a8d928879be26fa874225f80922f08a1e26f51d30029b42435c06e6ba50cf6d69b8643390d5472c1560868181433d0ae42584020029b420f98716433873610f8d2a34d8dea6f5800200380ae6fc9b0a44d841214990826db923239c862a05990c615588266f0893e19a51370029b42443c58a6ba50d76d69b86100800a6d090d61a886aa3ca9bf6443800a6d087ee0f991366db88261be9bc144dd0ae42585221478d360038445435d0ae6e184020029b420a39b2644d90d60029b42472910f161855e44351cb1fb800a6d083e614891c944dc00a6d0828e42b90966d69b860f98d36111800e44d87ee47191cb6db88268b251c70f9855e14751370029b420a39b2610090d71a98f2a1c09bf5433c00a6d083e61c5873a6d68486110473f1cf82921aa507b36ca37d41ac00a6d08d82369a381410dbe2408cbc23d550174059be1406c0d211e50170029b421b486d66c99bf6403c09289f500b0fe800a6d09bc28b286c61be9b9a6fd873a3caa21d005c5260058d410dcd20e477436f0dc836e01450070909ae910cc4320604fff48c90393fed23e4844e9742d90a28b54e933fe80193a2c61a031854e356847d3a1d09648b90c21994e634008019380c3a207d4d970fa85d211084461c880ae6f586226c246778dc8675266c97a3688ba22664aa30fda2212a6caa22a68ccd2efd02241a442f0fd8dba10b486f01a886d2bacdc6270c3f610b486f09081811fec0ca30a47f725f89c11a4c0d230a401339483ee0568a92004468f031847510cd03a109d23243144230d7837d0f8cdce027c3f610940138b88525002c3f6108800a1fb809e10c855a0f8842e009868e6fd80128c285b216e9b9a6db87fa6f0468f02783f60f8842e0239b266ba805600984321568d3e6f8842200287ee1b686fe6e69bc21a885ae16ea38e6db9bee1a4815a2a4a31214943e36ba8432156809e37183e26db9bee1a48d8234f9be201c815a2a4a32910cc09e6e183f61098dc66fb8d9621b409f108800a1fb83f602784326ea8e626e6868e6fd86f22ef468f0fd971d10cc09e108800a1fb83f61a38dce10c8026023a30a6c99b9a1b29bc21fd9b6e2019bd625988811fdc3f6108800a1fb8dce10c80268c29b9a0239b266ba80960089b861548e666fb859a4b2468f13b9bea027842200283f66fd868e6e68aea6f087f61bf9b6e3809b251a3c4ee6fa8d8a1359b5a379809e120842200283f61a386821b69b2602384323718dd26fb9be225e8e026dba29e3948442350909a48c91c5380e226023842200287ee0fd85528b9900d2bac09e108800a1fb8aea2514bbf6c9808e0a3843235386ad2bac09e108800a1fb87c622049470fda2dd027c42200283f615689466db8aea6e6809e6ea84d613ba29e6fa87f66f085ba6ba9bee0568e52361a25614947f71fb87f66f587361a986a23ca828e6fd86fe6c9409f2ba9b9a108800a1fb83f60279bee16e9bc21b886e66c99bf6210c28e8c2409f1e18aea6e689466db855a108800a1fb83f639488426f09aea0568bbe6fd86f26c9828e1a8a38e14990ae42c8ffe40190c2426809d2efcaea6e6841a8df4aeb2519b6e156842200286821fe9bc216e9aea6fb815a3948bbe6ea86c26fd86be6c98422156894600286826db87fa6f09aea05685ba6fb8e522019bd6105841a6e183f6659996a3808e861379bea3618e8e47a8ffe42b852617785e26c29bf20318e0689487661da8ae93a1db6e39484826d6a29e14990ae42c8ffe40191ea426844234a8e8d2efdb6e12084d613b9b5a8a79bea37984428d88525251c4161568482108800a16c85ae6fb9bc26ba88426e686ca8a289461b386826c99baa6fd84d613b8e026d69bea379844236190aa3a5895340691f5210c422002886612087ee6e183f6254828e6c986fe1b89bf66ea8f2a13584ee1a99b5a6fa87161cd8841254c422002886612087ee6e183f6) (ReplayFast.packedGroup 6 0xae82ea31883398ddcca632a8851419cd16419636f06682618dac12e89c636338b92158d2e2760e0633b04580fe014632b1eb89618c7c7ae8c6cf3e3e363132e3a31d441d23644162f72e2898e2e94ffb3fe872d43bd23e43b50b733c90b58bccf8e3fecffa43b62ef4439211462d23e4628bf18bacf6a3dc8d7d8b9cb8e8c6512744a91258b8cc6a3428cea2df8d258b6d24a459d20a45962473d8879689162d7345890e89348fb8a088f98a7c8da8a6c87625d628b0d493ad42bcb9633348fb23e8852215869642b5bf302080fe89d83896fbc1de0145be32d58af96dbcd16238a24d5a4cb8e5a45b5b3398b6a3495b0b1cb90f748790f5418d21e418500b40292396bacede2bb596b34488f688c59673ea8fa635f567f2e58fa63cd54833448fae2438fe12f3cb8e2f351b733d8b422988aa92f1cb8e2f1414f46e91b5052c14a007814d4fdcec63b48d7d4f6c7921cb53af34588ea0be83a947ac3520e251d30bda29945ec36606e83a543fd12a43f50434109179451ce661535137469910f48f9239435cd023d988a23f150b70ae838542ccd023d988d23f150af1508d7d427c2b60aa8051425c9ca29450871a0870541dd236451506723f82fa893504348d924140ec2e20ce502346e9075406cf8e405d1b646e9225402d23e44550070b8a24d367cd0a8b6441301f8411365cc5e33c8bc934cccee2678bc92a6c0f2287d09648b90251a2ce0e3828c2919cc3fa3839019199c3fa1f6875630a8e0e4fd452335a8d720a586ad057c00a6d09b86443815d103d1ba419415f05790066e1415f6e1815e6f5894e1a29b860579bd617480166e6800a6d083e62879b0a1039b5a18d861a6fc9b6e395852242c92324318671103c7221218666432920e1038a99287db860579bd617480166e6800a6d083e62879b5a1c8848602b86668dc843d287ca1e34c9baa6e1815e0059b9a0029b420f9996a365920e42186d21b59b266fd90026f88daa01f841212d8d9e6fa50033729021367c4e636c87da3d58f461d58efa8b68f263f88ff5365db8617490ca19c4d330059b9a00286ba6d04a1f0059b9a0029b421b186ba6f089726ea468b6e1815e6f580166e6800a6d087f26f08d3212b9baa25c815e6f580166e688066db868a1869b860029b426ba858a6c2821a01b85d22878672431923240e91c9287c00a6d0815e1a29bd60059b9a2019b6e186826a6e19aea1629b0a0868d3212084ae6ea84b66fa8dfa365861e22488961f69bee37e9aea659996a1d487562879be22ab8a924f18d9e5204a1f36d8a1e3914d9f3f88cca0ed4d976c29bd60059b9a2019b6e0ff87f26f087ee65a8e6616d916e154803211e87520ed93ad34cdb860579bd60059b9a2019b6e1a2861a6c29aea086800a6d0806e162826a1fc9bc20f98d321048d9e36486ba6fb9bea6ea85b613993d934cdb860579bd60059b9a2019b6e1a2861a6c29aea086800a6d0858a174908248c90c619b468b0579bd60059b9a2019b6e6e185d20029b420f99b5a1c884861a29b0a18a9bf237a8442425922e41f9aea0029b4212180166e683e6162806e10486d21b58d8236a9b264109bf51a2db860029b426d684860059b9a0579bd61c885d20f980ae10f9096426922e48c907e40091361a29aea01b81561048d32006440f34a83e6427840e110482f3578f4518ccd6a3d1415f05784820029b426e184ae1219baa6d6874640289661f6415f0059b9a0029b420f9882e6d6861618c862e6e19b6e6fc9b0a157815e42d920e42186d21b59b266fd90d63608daa4104a9b0f990864278412000843d20bc82e6db85d20029b420f98a9a6e191d26ba815a090818240f9036483922e42190ae1048d2e1494a9b20b9b6e0029b421579b8520bc0166e6800a6d086266e19bf237a8d96425922e47a907e4439bf20059b9a0029b420f986c61ae9bc26ea881e259882e6fb8d9e3938e8e1048a7e01f901520bc5b622040178a780166ea800a6d0882e8b59b6d20be28a59f9bd66e185da1fb882e20a9b860029b4215780166ea84ae0f986ea1bb9b266fd91d22a6841241f922e42ba36d8b7cdbe3ac4a9b0029b42659996a2a6567f0059baa0029b42206967d89fc16e3334a9b36a8d9e6f89bee0248a9a89f62d7209967d8b2ce0639ca33a11f629f0059baa0029b421ba86ee6c99bf6210c402210415f395860e05785258a2c0166ea800a59f9b41895c0c230a62230a386a310086a15c7c15e18085255a4cce22f3567f1b79bc14fdc0d211d52d70b192cb33c838934dcd363a352c78d0907d47dc4023cc86a944ed1a244e51df0838181471c40235386a9470cd4e433cd6a3ac506b36f8f4524fcdb23d1473f2748051147c15a064442725e8ba226540176e1800a6d080161219b5a120873a10084b66fa8dfa11e80ce0348036659996a1aa8d4e3cb8c2a1f88c6e39140176e184020029b420f990ce1ce873e1fb91de17484266db855e24f91f611e84e641a9bea1478f1a435907e48b90ae))) (q (q (ReplayFast.packedGroup 6 0x8f5a399958c9ca2d28a51957c1361f382ea89c49ab26a82c2365523b48e91a5956cdfa11f65572db8269954c02204f654f05980513a2c1663a2654b27c9189951cfa22308fc5950c6be204653f2618ccd94ec9ee3e465372628aa994ccbfe2bb652f3d78f8d94ac44e13f4e5b3968d7d949cd4244e8991948cfae214651f8c58991946ccf6333651744f9091944cdc226e43670d981e20e9650f2788c29942c1a290e65072e9a3623e1650331aa4ff339a4fb2d98d2593dcf263d164f31e58f8d93bcfae3f864eb2728aed939c2ea0d064e30b98335937c1360cc64db04b8331935cb6e2ac64d33008c260cd64cf3318ab1932c9c688f642b3358c322c7898e90a64c733d91b6298a4c326f8dc22ac64bf07781e6014512b03191298e5ce1a8e564bb33da42592dc12a0cc64b30b8917a474909d92bc6963cd64ab3908b7a292850a024a4a737487f5928c2e28a3649f3278385926cc260d051b345991b1925c2e20d064030b9a401924c0ba13f648f24683a9922e3822eb64870b587920c564539149249920cee23f8647f07aa28d91eccea0e2647738b8bad91cc2fa3dd891a1dd646f1168f7a384646b3dd891a3f8646702c813d312cc4a0a8a335918cbee3e3645f0228aad916cc8e3f0645735f8a6e3b28aed914d1662b4644f42ca2ee88e644b020813d3a4ce9241f51534548ba5911cfa2910cf5e3f163931e8a39190fca6a2aa643b2718acd90dc08a26d4b7733a8b750bcc2fe0bc626f89b8ba590cccf68d263373358f3e8cd642f2b5a2da3f2642b2ea8e2e46a8d1d909c3520e064230bb8051907c3a60da8925906cc068a3641737289b98efe3622e94f572988aed3d2cf563538f498eeccea34963b3364a2198cdcd1e89b8bad8cbc3528b2ccf20e04c970bb8299200c80232562c338b8ba989ec01a35062531138645890c09689e623f2978ac988dc09226e5be3113876d6d1c1466bac0820228bc95c7c2fe48fc0be30a52370238bd10bcc2f20145233024a33548bcc628ee521f318a235486c01e8cb43470ff8345483cc6e8ec40131608011482c78a88f4c3f30fa241481c6fe8ef52032d29ae947ecd0e6f8441336a84113a2c3fe3a251e70fa971d473c3fe8b251bb1269b45468c4aa8b0443f0fa843d44ac3fa89444470fa8445110c3ea11045270fb8525264c97a264499725e89952eccb8a2ec4acf33f8acd2ebcb8a2eb4ba72e28ba5347ccfa3474fc73408fc50e7cd060e74fcb3408fc93f0cd023f04adb33f8ad92b5ccfe2b54acb33f8ac92b4ccfe2b450eb44a90e9415d1ba415502b4839029398d232398513348c9131420d23242051574829155463d21e463519f4879219464d236464428348d8281438d2364384c9748f8c95440d23e44051134449205466d112479513f444913d45cd1a245c5053468905140bd1a240b505b48090593a4d22e3a4519748b91f9412d22e4124d434738d41325d19a32551934678c952fcd1922fc518f4638bf1415d1962fc42834158281904cde6112c3ea112640f20e854a35a8546902c0421ab64070d4a3a70b883a93f3cd023f3623b3d8a2396d6cd0a6d663a331ba3a58c2cb4a8e84d972e38d95266c07a266468f0fe868d474cd16474628f345a28d8aac3fe8aa6287100a309899c3fe8a1625f100a2656e6c3fe89749b325f89b126fc97e26f4f372e58f3545bc3fe45b429b2e6829910ac3f610a447b0fe847911fc3fa11f45470ff8545349cd0a34944770fe847511cc3fa11c446f0fe846d2f5cb8e2f54bcb2e38bc92f4cb8e2f44a7b2618a7926dc97e26d49bb25f89b92bccd0e2bc49e326089e1155c3fe155454b0ff8549154c3fe154454f0ff854d2bdcd0e2bd4aef3438aed2becd0e2be4aff3438afd3f8cd123f85b430029b41005c0166e646af10086ad1acc4021ac46ab10086a91a9c4021a9621f100a21d0eccd160ec43a734583a50eacd160ea4b5b3198b5959fcf6a59f62fb0ffa2f9900c05242782de0cd63ff33a8d0a3198b7234963fb0228aa98fdc29e0e043b734583b588ccd1688c63f332983858fbc29e8faccf60e063e702081468f8c0360b163df2988ab18f6c1d20da89060ebcd160eb63d78bb8f8d8f4cd120be891a88c63cf3c482758f2ccf20b083818f1cc260ce63c334389ca30a63bf1bc87027c563bb0ce83420aba33945ecd1645e51532628a452d6cd0a2d650772718a96284907645463b706e81c60144b5b3398b5a34963b32de812e0cda3af3088a512a9cce62ce8aa58a8e2a225863ab4498961452d21e45263a70b8812e0cd63a33b990118e7cf96484923b48f8d0248e8fc58e6cfa234088ba3d98fc58e5c79e8e4cf623e5626b4569141404cd1607ca2692eacb8a2ea401b00691a2404638f0cca2630cd82ea1f65aeb2729ae9460d1ba460515b48f9159451c3fe4514d332e38d31285ce1a31380e62718b1628550072438d12401624f345a24d134df9a134a2618e1c43a1cc63838d88f8d1dcca62333476f1db8c261dc637b) (ReplayFast.packedGroup 6 0x4618bbe1e183c238ba3d60c580da48595f688c8c063088c4a3e68b023858a0e29497f98f5c2ca0b5a23257d54b354587d21f187869818fea8f5538b52c83ca4e2658b78086a195fcd6a3d35a8704c9a858c3cf5e96a55171f480aa1f1a30e545656f1b2872d8c3e30e23da5c58c3c78695b88e297155230b690ff8e690fe95f551702a95161f487c656183c20f59662523835278083ae07481ba0df887e21d974a15186a254844231089921780c3620bb83a9108d51698080aa54587d21f1959660782a29628352615868298289660ea83ae0bb86a279083d622c949e07497c102acff264b8ff26469e029838ff254587d21f1848202aa616983951612087c61f48ff278080aa1084f932de8275108c42261340ab3d282a227e87861fb8f92984966a60580aa8c386a1984cf3e2599e7a60588b659a5e033fc87c66059e023d8a60e0a887d23fc89fa5458786984661721d984d984cf3e613a48a3348709780e60e0a88f3e3fc95161f187ee1a08f4a79386a61a882923578d6a00d80420d883aa23b9e3611f85567809e1e17597b9325c362325660f1f48ff256350fb22d90f9982c3520df50fb0b690560d390fa408839d981d516980c35e21d837d97fc3520e165fb16285a678c65f7547868254c65f338980f297bd02e47865cb031847d921c3623334ad32978ad1908c2f6908624707483ad555cc3a31395554d8c8ee07483b14d6c5ce8aa85bd421c1f20eb50570b6a5c93a4c35629e8ccd23cc3561a8470b0d788760e1428321f85cd06ac3c254740ab2e282da3418f6297b935a56393626138f3e1a0834e22da24684c90f243e88f24388e2e0a0840e40890565ee90861c28bb2921839e06a841201980aa3a465ef33582da3cf8bae45d90ee0f09532972c8b689165830f593d1952d0220c5839e036a36d1c1cbae9618705806dce615ca011548d84660397b21a095216c2e2fe40f55173fa9515548c8b2144a019545d5221f487c61e195166c25a873908b7a29255175458d1a3d287c6548a2221f4829e1e1a56e30ea53a6a197da61695320b58f3e340a48a27c8cde96098316a1da8694ecf623d798216a1e3d63cf8c3a9228f8e31f921248590ee4438e2e2ec898a6a1835294e982259e86820b588b61cb653b3f1a39a23195f5545c7c654887d20a7878695289fa5458f6295ba53a613654b1f187d20a795221e18f920d489fa95ba5ca64d8f3e3e8a549972ccd697265d35849532973c3c261365a30f096793e4e5d23e48f629684f933e4a5ce61165a3974a5a295ba5ce59a65d395b9816973ccd697365a30b688b69748c7e97b92463f1a5a197bd0f689165b796da5f297b9ffe1679ca197cc55e162858672b65ef15b857273365b796d9ed6714857a7aa65b796d9c4e1649eb596dc5661589c5d913c55e1629cc18f8c01e8f857d30239593373a355560d59259b83ba526552b00880420b155175f78f5e5f44f9396d95825f5952a610960a6148f3e545a44d27ecc4656049f32e289f245d918638b918a2ef92160c589fa3e457d35f597d294ecf3e96a505f02487f52f6c1da09c49f32e28bda2ec89f20c5905e2ef918a48aa53927cc9f2282918a4848f9197ad0f6491a399560cc3a315958137dccde2eb4df337d8df230a65e73358bad421c86a42155f33738f4d545cc7e92243ef0fb855e104523b48e8d1d506d51657c83ba506542f582952a0ee942d96accd69225667599a5a9978c28e0b165df30ea5db3cf8cde92265d72638ba996ecc3a96e65d3973991a971d58696fc3c259855231f4835e21d838a33a8cd23fa829e1f1878625ba376887828e35782c60078082023952296fa5c6973cc3a972e5ca3d8a5b9972cc3a6088f3e3d7a489971d91a523958609882760f08f125988502074847d96fd9221f4835e21d838a0a382c60208cf60a7a5be52798f609da42a2de98d596fccea64b55231f487c633a8cd23fa829e1e1952296f83d664b65bf1f49595548e5be5638c46548a5ba56165c33e390174058d1d548cf5e3d8952196fcc560f5a5b6646a5bb3cfa48996dcf5e3d8981996cd58e96bc3ca534566759994ce0f29589599c3d60ee966596ad39e4f383c252465a73cba21d968d92a3359935899c8528998849967c022153659b0d7a59721d8389964d92e963d596962c3c259c613b33d838943fd0fe4945b0b6c295956a1cb8a30ea54a608959e6168f620b5a23a1a0a48a48492266a1a13a3358cde462840e64d98fa9218b5a27c98dd952cc3a3d7a48a3e38cd6337921248592264438e2e1038fc62ec910e3408b8a8f5a54a8e6a4860b5a58246289f260c654b2218d025f6981660088c62d695f65fe83aa0b2a54a0c5658746090e5960d84e2d6983995fc8ba891657b3cf980d95dcf3e56163f3332a3f195ce2ee8e663d7547959656795323d88c3a3cfa3d56c2d81e64e98568e688ba0b586823d99b0995bd586603992a64898460b58f628e688ba1a09b0b6c2924595ae35e43165673328ca60e063d7)) (q (ReplayFast.packedGroup 6 0x9e8cf5e2ef679f2d88aa96ccde3a79986ba77e51bb2dea789123db3212391ba7a984b26d7679b25f898231b8a4d9e5c40650b85a215b67939e3a0361639ff99e3c55e15da0a19dec2a279953333dda7794c7d3322c28b1e4c753334cc8b124c65b373189b359e2c97e260812e31b8a459e1dcca746856a72a67832de8139123db326e29ee61239f999dfccf22f2677b0ba8c299ddc3c24a3677320686ad9dbc1c229c8af19b0cc32347480f3388bc9202c80e324880995cc16639ca6c18e4cc5695ca3919dacb2261a4edb0f2938d3b3ceda3b38d7d9d9c08e0e3558356093a70f283c24e9543b50e88b650952df4b792e235f676362896320f095499d7c3c2537675b5d58ebe5d16757069965d468ce7e35f43eb0fa91a1652c0ba04e44c365284c19d4c3fe1548d6e014674f693859a6a6674b1d189319d1c74695acdfa11c5a5b3448d0a3fd59eb36e84f2021842965cc56695a57332a49731652d94a65c84b267a594b12d9949656c8e625d44c3671995a1309a599d0cdfa11e673f02e80b218f5627589898e58667134f5889250e5a0f9c49635682c8c65f359b766d9a4e671848a68259b79cf99b612b9a0d9cfc49612199d5004cd9a004673b02e847960acd16684982a23588c257f582b3448d1658d88be60a594b13399499c2c0c611b5a139c29a119cdc8d660a594f6539a0a656848e671594f65384861269949653d94e12c99b55e2d78a06894059ccce4e3a35a133448d16684977e22b95cd684cd12345889222595e5657c72a684995e693848a12ea731684c72a12099c6675849613199b66849949657c48212184ae12c9a0e684995d9ccc4821ca9a0a68499599cbc0ba11d672b02e846d684c0ba37e8475200c8029ca99b612d9a119cac49e12199e9200d9c6696849268247ff1ff88019c9c8ae228889657a56db23196d99c8c896570671f23488ba57f671b3448d165db95d223197959c5c0a69b9671322d98299c3ce0611d471f1c784419c2cd1234588aa229888e585444b02984499c1ca0e389670302c82099bfce5614966fb3768e259bdcbc241766f302b86129b966ef2c29239568d68a5a788c656866eb22b96bd9b9cdea11166e30599b999b7ce2653ad19a42a54ab4e095b652a83d64ea538353a83c20f2938153ad4ea0ee93e99b6ce061a366d7090a5696a4c0c6082472b1ca9a9269384b667562031b886ea7d2472b1ca9a5a12f99c51cac4ae13299e9182c72a833a012182a0f52fbdf3286a84b682a472b1caa202178a0491cac5da17da0691c9c72a2fb87259b4c4b61309b799b3c166186854d061c072264a31606154b337694b195ac15a95a54b336494b29b2c06e88666c728aa35195ace56178866e95a852534dc0ae34d66c318a854d34dcde617a866e8dc844534acd2a34d66bf44f90319aec15a17585259adc8ee89166b331a9b593f2cebe3f266af2718b122b366ab9a89e5e7c886d284166a71ba86be7b366a39a89e461ba9f059a8c6ba1af9ded9a7e69e1ba86be7c2669f7ca86d2843669b02d831a70e63b33b589d62bb4a3728d8db602289bd79ac55a78b9e6a7a185ba77b9c3e01b84b68ec428b3108b1234741630a2816201466972d58f159a4c2fa23a83b12f7d24a49391660538aca2f78d1d9a3cc6204582be0cd668b0aea2c999cdcce7b585a682f66270228db628d89b9536c7b61e587ba5365b533d7a6256cdc2ba2f25b336cd84b612784ce6cc5b376cd84c21249b516cde6726cd5f3f7bc859e7395eb77ad9f3e74b858a82e5eb77ad9cde1619c6d7adc59e1649ee570ec082051542f50b9c3a72b85767175c3b1609eb550bdd327d0857280f456f15b857a1679ec515bdcbe15b9c7101dc07601f806e70e538b50b938a0f583c24ee5eb71699eb59a1c0aa1f866771599ce9461c61e99d50eb46190ea1c4668371d9f6a1669ef199fe2fa39c916e333667b4058f9599dce72152667312a9e9943cc34e41588b643c54ff1e587ba53f5e3b78ea6727c486f277666731bb86ea7935e3b8449e3a1c09ef599be66e715855e731666f15c85667b3666b7299ff61629ead999cdc602750f343c9106202512b3819129998ccda347665f3558d7a3d1665b3548d763d1665723da3b5994ccda2c78d1d993c1ea0788051992c08e2f5664702380962f24f7311f8f723818fe1990ccf22f1663f33c870998ec35e0e266373ca90696fbde028cba2320d483ae0b082f66fb66333d18dca2f2662f3298caa215662b2dea351989cf8e8bb8fc1988c68a11f661f29c8051986cafa2bd8c2233183b534ccc5e34c49f727d91890e4ccf20b08391985ccf247a63b7780a3b5984e2764b263b78ed8a5778083b20eb82f6295660f06f81ca014660b0d68356981c11a04080510dfc37e32a8391971c1323e463d735386a5545cb56075826d52cce26312d19a424438733d83852efcfa248e44230da83ad02ac4225458f3e52c82a202a87d23fc89fa3358bae38b921625b87c688e89fa3cf8cd60a88bae) (ReplayFast.packedGroup 6 0x980ccf23335e571c2958e1c29e5660564f30ee9495795cfea405837e315886221d974e64d984e1ee8f5e3e8834e231a4424909246441919e20488163e385121b697ba25c88e6795623b3b981da2bd622b1eea7f93e6e6328b94cfb11580512b1c166191470b33e870a5348f623118cda1e88f9a9fea22a88e8d1e2b191a588ecb1e5924f9b1e88f629fea22a3e6a23a3cea3125984f9b4848ac74438fea3e6470b33e8c460f0870a2b1a6622c795612b1c7963d891a646b90ee4679056464953298f95851c2cc46a3a8b7a93ca8c248490ee4158fea54c959e1c28ca22b164f33cea31295d50b33d88c4693c506f2c78b264e44f9b584a39a59e4ac723482da3d8906e443a71e42c8fce3248eb60e7a4ea2b1957d33ecf9a5348f9a33e8c463368a7e57d87ba5928b1e3658d1e46991ae443919e3faa22a598967a5848cf23d7a5463e38f965788f3a3858e1a2f595be8d4a4931f1a52988ae63e5984f9b33e8c4633683c23e68cf21c295622c78d1e469910e54c8feaa3d959d406e492142501721f837d3e6d5625618d973118cdaa324cfb33e94d233e95f69808b8e26a8c5e8c48d9625f89a63fa901a2de87ba3ce8c463368f4659e8f9a3d7965e3e38b0a405501b980a3123fa8f3a1ee8c464f4967a88a8f5e40666033fa96621eea7fa3d7967933ee8f22de81aa0f08cfa2e389aa317a312365a63e25f89a63fa8c4633695323d1959e2318fa23e68f5e48e8b0a55f4f9b3db8d7a9db4cfb980a8fa5678a833d78c463368cfa54c958695d834e2318fa2a36923a4908e2e2a08f99a3ecfbea3b68f7231a8d9a3cc3c2a3a68ef3fa959da3ac3ca4e84a832a08ba5a39c8c248e68e33a78d7d2aecc022ae6493924813da37e4423e89611a36e4420f08fa254c53b7231a4454e1d3b60f09385a0ccb4aa0c68d73e8a8d32c99239a33e4b28e868cb3cfa26da31c1d68a3655f957a261417cdc241768c33d8a4f1a2fc0ba050626f2c7898e89b8d1da2eccf29c9676f272a3c29db82f1a2dcdce3d14a1b3868a19a2cc2ba0df68af8d48bd5a08c796a0868ab318a809a29cf3e2eb68a30418a51a27c7c68a7689b11585054e0c48e4e068970aea852a24daea0cd67270d7887a0e257df22788925f755fb9c995fa585688f007802207d50973198b46425688b0ac82c2014688738d8e3e65968833b88916191687f3d88f5e5fb687b58c988e51497ea60981a243e68773cf9899a1cd632a1bd54a0ee9451a1ac35a0e2686780d8f8281968631548d4a8d5685f2608b9230a4e930108b9a3a463bf30ea3bda16cf123c3a0e9a15d6620f39919a14db36318a416a026403301a40188bcc023098f7688b50eb43a8df5863dd0e861a18a2a38f06863684f7398ba270a6007801859a159a051801e0d6160a005a12cd4a3568e450a6c2de0a663c7300a3c5898cc6e04ba2629364bdb2d58bd9a11cf5e8e068437109c221639c299f2c4020fe87794afc2ea4af8341855c26e3c0864178ae0b28308ba278a60af8558956252895e82b61579f2a092256a1559f2c94e250a08d9e6c12e9f2a79957ec89257e683f2428ee293b683b31b83360ce81361f6631b8c6a8370f383de4f4631b59a83c6525519330ea319454d24244188113e6cb8a337919103ecc3a3cfa5da3e3829e485833638b8c2245440f703d800203e4f8b3e28be23e668333b9a4e9a0bd212a0ad10e9f968273f3a2da2b463bf8ef8f99a08cf628bc90559a3db36a02a68e905681f0ba812aa06c7ce0d068174ab92b201468130b9810e0cd680f0ae83818e0cc4e337898e3cfa381a02c2ba8b9624f241a24da01d84e43f981595fcd4a95f68033dd8f6a1aa67ff3198b4634967fb31582a297667f753483c64e867f32ff8d259fbc2fa244a2319c7cd02443918a321a4419c6cb523498bfe3018af233183a5975ccde97555fb222889657e66d39b483c60f393999b4d4ca0f7937d34dc49e34d630f311a30d43cc68243c6337311a335228c8a29c7582b60aa7199aec5669ae66c312fa6d1880c6f288064d733da4d530fc79230f648f335a6c160ac5d260a5557315955590fccf690f52030bea48d104cd1248043e70f98411473c61e47367eb0b89b6d203cc5a20367e73e88896910661f2be8af6276a61d8e0e3822e94acb2c489c62b267e30da83a59eac97e35d8d5233ca7a99f7ca5e9ab62470d4a2459f6c3529ad67d721f85c54afcc021de51b74af887e46d837d9f4e3ce14152bf4af91b692d52bf25f9b369f293723548d763d4a7c64af8d5200ba3569f3c7b62fb67cb3588d5246e8e459f1cf3e4d451b70a7897e6cd91b64d467c325f898633d8b6e2aa51b746d8cd64c8cff24d951b74c8897e4dc8f3e2eb8e2e46a8ff24d9a6c22c0a78a4caa42a0a2934246d93494c8cc3230e8c364d5a3fe4c867bf3c3826d9eecf0e09d67b735d8d523d45b3733c9b352a9c97e2618aa5338cc5a3388bc59ecc97e35d8d523168ce29ea67af25f8d763548c629eacf462f167a73ee8ccd)))) (q (q (q (ReplayFast.packedGroup 6 0x6ada1960c89be6283a2062d5a0da253895a87d90ea8738fd610183760de888297682623338e7a0598a79115e7a6070a262070a7a629f8456a57622f1eba22e605695fa56991a1eba22e605a96a920d8ce337898ea57971188bcf628e098cd115e22e1eb9b3633c8c62a02a68ea14a68a8d48f3a20b82ca0ba82e66ba834a332835e0cc84561f68262066839e41c919e3e28e16140847e18ba481898e262390920da5ac7ce92d696789da689a58c1c23fd695f386a3bda56cf3e646695733c8c62a2567fb4679191941d212464639f30ea505204cf5e0d388c63e8a39e910924249191064678f861b986c220467a7070a7a69fe8396a52a7f6a55a7faa4ca575a55e7fa2dd9562313a94a3f9959ea4c8f5e5618cde2638ba638b92161eb8f8da54ce7a29e4a972c38a95a53cb0e2b3650b2c88a5e942694b9fe9549a51ccea9c9694331696912d1cc662728b46291473f260873d9fec3be9fe693f2639845245cf762458fe1a4ecee63c56883113a8819fec7ba0e5a7f9a4dcb723908f159fee8723f998aea4c8f5e9fe9899a4ccb7e36762b78ad83455f5cf621e68f8d115c8925f540d70358051073c1c262840d70bc845604081ce27680d5a4bd16645f67a7070a7a55f5c89e5f5692b301a7a9a49cd4a3a9855617067bb8b1838120bcd4620b67af85a86f67cc67a756383be62865db9ee85c1070cff2070656f3588d763dfa85d8d2cd7635b89869e95e832618a724274ffb30ea489070e34a6468f3e3d28cde30ea7ae0708fea64d8f5e95b8ffa0a7a48a37d879645d9816443a29e25d984e221a4453fecf5e8d28f4a646a7ae0708ffa7a0656f3d78f3e30e87861f2896e464a5da60592120b688d243ba56e86f4ffb31b8f5e3cf8c3a0cc81360ce97120b282ea1ed9816464a5da85a88d23fe5e836468f3e3d28a7ea4598ce263a38287386e27a069230ba877d3fec6ca3fe691f02c81f59ebe34a3d2887e21d896a9eb991a5d3949605f8f3e3fa984e64d88c6750691b1df876e3db86ad9ebc96a25ca34a3d28876070991a613a7ae3fa99359ebcf3e30e8fa2231a18291087b6490971238ba4b60a78df53e4c12e3e4634b29f81c20ae8c62a4689aaa049b36318a80a37282ba33ca7ae3d18d7a8d2691b0ae9b36a14a8b202289720cc64a7025a4a5a45c9b6024837da44cf3e523639f3d78fa2231a39da43c08e27062ab188a2a9a42c08e95269073528d4e3ee69030a386ada3fc58a74c68fb11b84720338689a3dca2a6ba89b9a3bcc560b38315a3ac172155671f8be8ccd966ce661545b2b0fd83fe16f56ab5aa88c622d98195aad85223497d51c2db2a1c254e793c958d2f6cbda9c747c353987c21e896a9118c4621e0551333aa599539d4e61e795119f2cc02301877533ecc06300877a9f28cf93c9cf263ee46333528631070c3963fc81c1a37cceaa36c87e98e68cb0688acda2bcf263ee8d4a93d543b50e88c623494159a7c0b204e66333d88f5e5ad5b2b0c283126ca5bb39a79e6277d86ba79247631d8875e30a58c72fe8ccd4b2cf2aa2d4bdb36f8dc22f5470b79883066ec464b30e8c4e63141c31c2864a59a94d207092ca3d88bd9951ca5e2c28ebe2f78fcd4b2c2d658490fe98c41c30708fea59e8f5e2f6cbda0d788764b241c3960a6323d781c22f6e22a59841c398c95f63118cda0708d1e469910e4568f5e4ab92b2584a8de3e8a5462218fc25788eb6a2b82762f682622de965e066a7de59268afa28864609b844e1188b7a70e68a302c81bea2241c32c08b1e2c292ae4ac964a597827609b810607066333fa96792a0ce66152464b1c2864a98c8a8221d829e0f0835e3d8879697792ca5614a831c28a8298c68072c2a66192ac13292a6633563870a192a6320d788761e88f620a7a5dea01663398c8649952cdc68d54f9702a8505192c64a0f0951e1c2864a0f08a820a7a8ee3d788768a787861f1a5dea3a8c4633692964a494f256182c2984a54a34791ae4678f963858e1a5588b7a31789d2a28654b2c08b1e2c2a5492a0c3c22a0654b558957e073810609c4a833fa92924a595323118cda567a8ea3d78a822318fa248e8b022c2827609b957e02c81c3070a8895efc1da09b464b5638fea1c297be0d7887664d8f5e192a54a1e1a7faa01d2ca646464b6058f5e236a89e8a787865ee97129fe88d66468cf20b0a7265d3a306192840a7b6676f0d792c9855cd4627057bf3fa97be93c5e5737389c15efde5661382ce315829e0d3a15695287869db99363e897be910676f2319935952d95a60561570d38862605993623988c63e8a442490924e4419022205839e143819a8555e5761397720a7834e0b38c5664d97ba1ee8f5e9519246493906240883160e780da06681ae09c8b5664157bf491924e418a5495dcd7be23188d65dc57bf61488be5ef470b1c2966a795870a9dba6318c4ccf28c4a8ad3d0cdbe3d0676f56387a23d8a7fa98f99199c7e31226e8bd598cc2da1c58feaa019935795c70a7959669) (ReplayFast.packedGroup 6 0x13e64c744188155e0cb1e5e0648337087f591dc7ba1ed94dd898cb76898639f8ad816e15362632daa13a331a4c1227c89e920443f19ba37210f57df44490a9486c8929ba51fb2f2a4162f3518307096f543acd3e1734f8b023a3052d0cb429314d073cfa475316cf6243a905527dc26209d819a2c08acd27acc3a3cfa821268c8ae5f74267126a715073c08e79540fb0738c5a55280faa6698a103ec1ce03e97ea3d882daa02989a30e8b8a3418cd6099986ea1da966a3089ea5a489f6484473f0768ee647e426707380fa5fa8f62a02989a30e8c5a552a876a59a2620a7a5a903ec1cea028c5a552826631aa81e5b5989a9ac98823378b7e3f998ae3d780fa61b898e386a8768e740fb33782ea04ba36a1e180f9099cc5a073954aa0298a26268cd630e826661ba87636598822db8cf6a6896d693e922605391820a28a6262342676268cd60ba8c3a4c4931604b8c6e2dea36a0cd8786a1d829e0ad82aa2eba3368c38e2e62b92163448f8a3858a52292a5624868c0a273873e623a2762c28266620816a33d89a2a69680b31681ce552a80a346a99b9aca97b0709881a02cc5a073954a6288c624c4931633ca4e2a02a206a2598823ce986e61c82ea3368b1e1e1a99a5fa4f870a7833127acc3a2e28f868e79212489918a05389ea347694b3aa85cd284c9c62c18a118e1c2da232a3856d6cdc236f8bc5316c1ce0f098a23f981ce0f098a2a529b5a316989a2d6986e31582ce34198ae3d7a97a0a7a8761ee89f1a52c1ce0f098a20c0a94a620579722f9795a6bcb7a29469ab0f09539a69d96633369970d7a99594dc8da25d518305391823478ba62c0a535a68c12a09d64fb1eda4f9a67ce6645b699b3d89691a65c87684e63fb33d8cc68fea275a64ccc6935698f3318389a62c276a61c0b209b69833a0a786160859a7fe6257032a255a5fc26e09d81be02c8051a5ecb7633aa9322daa3ea331a4d62aa8ea226f808a09d6397313a395a5dcb6e09d6973276a291a4fd832a4f9839a5bd48e51a898e51f64c39308aa9a15c64e19794119e9cb6a36757af5eb81a250464cb3548051920c8a65d655572db95558fbcb6e09b631b2988b422ac55578faa60a09d522b2c1a4c9073d22a07383961eb955692083ce8c699364d7936663ba4e23d788aea15a95a30e9192484910e9f9a4428fb984d93ece1a3e2648355583ce0ef958d555e4fa339a48255583960efa7f593ed556073a48b0f1947d920cc6a93e55571eb922aa4ca4822d6a6b255583be567958695d8f5e22b9192484910e9f9a44254ca3ef31f835e8fba489920c1ce0efa2e255d522b0ef83ce07383961eb8fe68c6935e4d998ee5638cf69388f4aa56991a30ea4826058f6222782da5f59212485922a43b90e2449a24a613835e9c9a13a8fa974e218829e2588712162a44e2079d41920c3ce3f983968c6935e4d981ce63b83be563a4e2a568f4a1eb893a920a7a6a5ac86661364e39a28c620ae9b360d6835626b80528cea4e1a57cb6e2ab687f3028ccd041c99e317873e0418a45a11cfde86d67a733d8b6e9e98dcaa1f9a0a298a845a1fcb6e85a837ea1ec32209d68472db8cf6682826e29aa70209d680f8a88f899e9cb6e33d8cc23329a0a84e64833dd890293b8ef23b7893aa0fa4820e5a4d609d826e29a80fe08265c33398b3a9fc8f55942cceea03646331a8d25682c882624ceaa2ac5693311a5c1372cee224547333cf8f89115cbe691841cf0f38731070e7a60738c6a11582ba29f9b3633a8d265a48dcaa3d83360ba8732070a80e0d783962df8b4ea1e44571cc8456070989961cdb36a1482ba02283311ccc7ae68288ae3d798929e981ce31a8cea3498f122dc8b7e11581c229f98726cda8520ae9692a25a3520228f3a0b283321f685020f184369428c4e3e3921243b8732508650b0f19469682e7a60738c6a33a8d262df8fe60f194a5624e7a60738c6a33a8d262dc8b7e1158a7e0baa89661cc3c652348d32349a09115c1c2a11845661ca87e9e981ce31a8cea349a96662458739e981ce0ba8c6a61c87860d080da0ce829ea118cde30e8b9e33a8d262c081c22dc8b4ea1d8bae45f914e61b898e28489c6623587361c8f5e9e9a8460738c6a33a8d26070989330e8b9e2dca8763e3921638ba95e263986d61ce846115a7a60738c6a33a8d2607098722df945561ccf3e11581c2a11a7a60738c6a33a8d262dc8b4e61c9892263a50aa4ba95da11c7ae9e981ce31a8cea3498b7e115a7a60738c6a33a8d262dc83c6529a84651a69671e597e9a58ca5ea5344573f981cf11583c6073695f30e8cde2e9650721e838d920cff63c0a22f3dd890293b4457115949526ccdc226c620731b82ba26aa8126cd897ea5950eb43ba50529ec7b65b34457a5881ce1158f929e944579e984560ae8f4aa5687ae29e90ea88ba48224087ce860894e82a50eb9e984560ae991929eca7e9e984560ad82ba26d864a3d2a95a0a787ae34481c26468cde2eb8e2e4858f8a633898e)) (q (ReplayFast.packedGroup 6 0x235ccf6a638ab522fc8d622f88c257048d756988d65af4a2730a8a260d06b1b10083fa1db6a07363aa05ac5c36a3eb890e215661b37a8e56181a61953ac44653a8e210edc91e07c8fe23308cca2bf8c220ed65bb1eb8f5e96e6b1304da271ac3c0c6186846d91fc2e691f6b0b3cf87ba3fe6b078be8e6689f8551ac0c6ba8546aff2199611abecb961ab5223892835e5844a174888a15abdca6a4276af30b883a5abbe33aa086aeb247a405ab9c7ae1e2941dab8ead60f1a31759c8f3e59855eb49995cb0f192a9227c89e8c595ea22395c98c5c88a22695cd064e3160646adf08882166b653333449331ab6c2e648f489f224889d7aac5827aa6ad7a44949da1de876629575f6bf8236701575b3cf97b1201d76e57488b65d745ff20185fe1c89759ab4e7ae8a389219ebc2ea0b889219a4cf5e4645e53075a691481de52481a7adab3c6fa7bd6acb1b3aa5183ee0fa1b086ee7be60fb7c586d683e6ac70a3a21e23686adab0ceca93a68fb0d788368ad4667a3e875219967e320986ad914c2e29f84fc33af81a69148fc1aafc7ca8a751531a091528e64bdf3af8a5e2f78fc9aadcbea2b66a17aadaa15aaec0d211d6ab705883a9aaccc6a8ee6aaf23fa405aaac2fa88c676b0b9810e89c4ea33a88d7d47edaea47e652725ea525907cfae22051e715388de1544e973a591e584ac61a37e868d468cb922e58cb632e91a17c4cdb626f5e3f301875278f5e4f3aa8aad78fc67211e80ce30a5ddb907893150be76a51246f700c802205046cb0c8837d1b1c6ca1bd942e1be86c679346cb77686ca7d286da7be46cb1b286fe7c45ddb7769de21b39df950bc6f678f86d679c46f71c086f61b4a12915bd42e15b85aa15f9c4d986c44600385252d8c91e3ba81f298641072d889aa34c899e90f82b2041a8898fdc87e47a508723b9085898e5d6a4b8acd2dacb6a898a13a0df8cc60248aa9898e7a6898515f4578e2e8fd6aa709790230d883a52d4cb52408668f318a206938a68daa8c2ba8cb663f0aea63daa7c9661f76a9b1cd86a19b4d4424f183ce51d4edb9b494b63b69541aa5c9ce2936a9300d804207f6a8b008aa89a89c8dea896a8f0ad9015aa2c166a7a6a873d7a5ddaa0c3f60fe87d213e667b311a679130e8fa11c8dfa1306a7f0598555a9ec50a13faa7702e847d9afcd8e28280f69af8991011c04a01180329846a732ba85c68c141630d0833a02c808205864cb0fda4ca2706a6f021842da9ac166151689331882bea246a673ca86a58fde3f69756a6333d8a622cf9891a97e99633c8b8e345835247491ea9f6a3eaa22887e06e8a6a45aaa2a33362aba9785ce8aa85bda97c08e2ba89c21718d4a059862215569e702c813e00881fd168c5a2a796a5b0398b220024ac71528ac6154471f125871da95ce761546a53a949f1284a86de8446a53a949f4a1aea169a94c6b61b19f31a70c3320d082b63048c1a0b9a9c1a93cd160d4a53da92c2b60df47bf31587be3e36a471f2a379a90ccea9656a3f901a5fe2599039a8ecaee2bd89da07d6a3712da6c977ac0ae17a8445719c0ba136814501dc07677a9c2201e9c6577ac06a01c9de9a3fded27c9849e7a75ddf77786da7cc66730d483ad168c5a299c8586a3f66731689ce2167a671168c5a2169858e73369e7a8da9e671485aa99c69e7165a9e5a8ddeea71c85927d06a331a2a50da8bc93a1eb9519a8ace761526a2721c8975a88cb8e2e58f51a87c93a03e6a1b3d8879e8e165970d4a5959c6cf763f85023075a71a3288caa2bc8c220e94c9336b8e45322c7ca8da42070818fc6491924e4639022322839d081cc9232182060e762db3f3a2da2b66a170b883b1a3ac746a3a417b25e909a4299132398902e264817a03c6a13009802220985ae1548d6a1ab6a0f0d792d5a82c05a3618a92a81ca0a26468eb18b84d611b68131a886a600d8d5e11f5e537949e661be9ddd9a1ce7a15365ab1e5a5a957ee6861f749a326895f9979cc329794ba730c8ba592bcf6e92b464b3118649975cc369755a1331ba81160ada1260a4c5339ea8e927ccc5227c66130e4a61196acc3a96a50772c19075a80ca6639f69ff3aa8ab5a7ecf123c18aada7dceaaa7ccb5e2ac69ef242a4eda7ac5c62ba85bda79c59a71769e3013802e0b169df36e8aa1763c81a1df5c1b706823a76369db90fa889a1fcd0e2988b3ea1f8f55a29cc46a29550b1ee879654269cf38ea9cda75cc061e057cf22f97cda74cf3aa2aa875a73ce3235f69cb2db9a0994fcb9294f69c72c49745a70e27633369bf3cfa8c1a29ccd6a2965070d7a5052e9ccd62e969bb1198639a6dcb5e3c54bcb3908a411dccd0e1dc49af26b8bc9a6cc1ae52269a73898992a66d1324764eaf33d8eae1738dd22ad50af343a3b235fa28242b473f272873da59cd9663769271708f1618aa925a08e60e09864c79319241a07ccc60e06547336a54527dca5e27d680b0ae83319bad1b234753f759f93f5926cc0292666b33cea52d958c44e) (ReplayFast.packedGroup 6 0xf392a975fc13a291480f20397d23385cb333d897e261a9fd2f2c97e2608c662dc8bc96cccc3289b5b074a580e24ca574b5d29e3a1b086d677757cb25f898633da79d15be79615b57235c89eda7ae856671857430b897415deea525deaace83e577ba9486e683e576b0dda3895d0c04a00f97415d6cfa24de57570be804a00fa7ee07fa28d453c3d24984a134538a115d4c3be4ac574f345836a94f574b78e9b321af86d27cc574713caa6d5d0e4068a388ee07f573b2c0a78a4c7572b32e8cae30a572704782755c8d72216285728005723734855e72c56833a9a8e101ecd8a2828079571e27231ba3ad541c5ae209a86153ec4ea79553fb394a6b94f6c3d6523518b30ea9bd450db7e313c22e6c14b8b3fc8b892fcdcca716855e72a4acf271898e2978a1289a8acd2e2cb8a23b88e25de4b8b2fc8b8aa8f88ea23b88f622197c25d68c4e91197c9313cc46491919ea3097692fcc8ee3134b8b23b97b917cc9c62e2898e4628bf2450916617c4c4f54188f623b97ca23b88e24f6888631397794f6c8ea23b97694b4e3d627052cf0d4a13948ae2661538d6a1aa514b0218145321c4fa9568509316c8ba313cf663164b43233a545296d24a4599229122c48a8274a1b2d0972628694fa31395c6296974e0f6a28a5cb4a5b5d49d7e2798b425c98c4e57190665ca82fa28694fa0d4a28a9fba3d233aa2328a3972e5c89756221819a0f48f5e9f993fa492a8c645997469d689c648aa2da2df97422968d9e8faa4c20208275313ca1a31394f92d0ca1a53e8b425718c4f0f083be5d38ff25cb4b432d0974e5d48f6275f8c4e28694fa0b592d24b3914a5cb83d24fe83522d4974633f89c64f6921243b910e462a24a2e28c865ca974a435a3ca5d5890e8ed53db5d48c4ea6fa9325d2514b2d0974e5d48a1a53e82d63fb975643faa425ca4b4328694fa4b492ce0f683d65cb83524fe8b425d5a6568f2974a0a8abb92d0c3529ad972228694fa3d988ce2d0972a316e39a49190f60b586824f64b430d4a6b65c8a99623884225d081d69519745286e8965d38b4230c8c5a57182e24529726286972e9fa972a65a97568e69246467a9be5d44a1b28693faa2583de5d3514ba25974e28693fa45283de5cb514b316a28a5714c5ba25974e286ab912d0ca1a4fea8965d3ab96aa89749286e0425cb8c5a5c98a1aa919749286e0425cb8c5a5c987caa25974eaec973a3108b425d08b1e263a42a923829e5d491ae0cca4b645280da28696812d0cb9e810972e31697261f2abb25cea8965d39752abd83320a782b68cd8b42a716af72e7abb24b492ceabd4c5b5d4abb25ceab8a571a0425cba8965d392d24b38c5a5d2ab22938aa4a25c9871316c7963658c5a5d0a9965ca6bb3aec829e810972e31b812eaed9726a25974e4b3a2065d2abbb5d4a5ab3cf8f6296a6bb71f2a4e5aecc12eae295c6810972e4b383321e187ca5d49726881837e5d288763169729ae2c2e2810972eae2996a5d56b8b810972e9fa972a0b893625c888c2a25974e4b492ce8a3a8cea31819a5ce97469ab9751810e8965d392d24b3a042ae29756aec95c60b8a3daac9aaaea3197225d097265d18f66aca6bb3a2583ce5d36b8b810a8965d39006ae2689794097423fc972e5d48c6a3468fe633aa3fe070975675f95c63d787ae8e082e2a259749810c93a8b8974e22092ce4b483ce571a4b20df5dbf0b8a24d75fe3fe5ce49f7247a24517cca1203689f5176c5da17785f281045db76f85da75f6baf991959176adfc276a860280c6a331a4aa31921cb9a9215fa77f29e9e1b59fa5aeacca639f6ba70b98341ae8eba28269fbe1219f21ae8eba27b884967a86ba312284ae7e56b9f67a80096cfdb7a6d584866cf6b9b43ba2491ddcd5e3de86ae1dd6b970f295c5ae4c3ca4fe4f6b3da86a5a81c066a814ec73b18e7dae3dfc212d9f8941dc98e41d6b8b0f395c5ae1c0820b16b8302489b5adfc8ee6fb6b7b0ca831e30a6b772d2a4e9adccd5e3916b6f20686a5387cd8e27f8992a668e1da8eea3a0806b6b2bc8eeda48cdda38991d614a86060fa649b926a921ad9cc622f166df12a8de62828d9a109e6de0fa407b01e8425ad8ccee9926b5f37994e9ad6c3221fa67bba40a7b9ad5c08a9446b532a2823e5166b4f18c8eb1ad2e90a8c46853a1489b5945cdaa265a5160f9644b9128381992c0969926b474808cca91a6b439088c29abdc0fe0458cf62dba432abda4c127dc9c627d6b3f04a826190bcebe90b6ab7323aab59abcc462c4ab3e9ab915a45991a64928d1e31fa441acfcc463d78c8e31e9239acecb0a9f791b29986b3738b8ba5a8fccf20ae8c62a8f694f8a38d1600f804a95ba7ee07f692f297a92ea53645b0d48d162e4aa4e208a349898ca5e8984acb0a28ebe469915a443a45a2b24b172c5a439accc0860cc6aa70b8917aaa9a339acbc59a6f26b2b22aa5452f7ccda2c28bdd8fdccf68fd64039008341ac9ccf60d4a4b20e06b23938a206a146b1f33da725))) (q (q (ReplayFast.packedGroup 6 0x9d48d4a35a8e661ac87fe1ab835288cab7e9018c1202a8f52333974a33d8096021850635d8e422e089063ba8f7e358870a0c1830e2f749075d28b822418d621c28bde2a18a8e1bc9d0d241c906ab54f7f8519e8e1afa1a135dce16059aa6a07caa568be8352345a2323048cce33da5723098fe2901a28a0668e423df8d750c1c3067994f7f63e980260ea39263d4eeb6ee9b2e1af9b9d35dd54e543956a55c956e549957a22ea6ad358d06e4e68b225564bdf2b48a8e2a49e7d2b4dc3271186c270b490719aab9d1ffcd160d4a23233a8c1233346b321f864a059855225a9e02a9a81f204f83fe25c8d6a352a28aadf86b295f809e5d2412731b81260cd466b0938236736464b25aa67117cc62a9b8447b0bea9190edc66a8dc84410cbceea0ed413f0cb813e2b4887600b804ea83837d04fc5f24d98ad298f937217c813e46d80aa9e6864a9f187ca1e187fe5ce847a46b919e3e38f623d78fea4bb413f17c813e241927127ec1c24ce49070f293651ffe9962b445f35448ad10cbd31604f937203e83c649c413f04f93060cb936617c92b29ec836a00b804e33aa29517cd2b234582e217c87fe27e8c6a24149fb0cb93651ffd2b240185f34ac832e04f92fa3f98cea35882e23458c6aa178d763df8d260d482e23458c6aa17804a00f83aa0e989121d381fe097a4950cbd2b2345813e1ff89fa9fa832e4bc8c6e0d485f10cbc13e27ea7ea2f789e60b88d164dc934a25f8f9e0d4a28a6cd996a46d85f24bd8cd60cb4f9f5d089f92f7c9fa2b2974127ec13e4c188e2419802e35d804e3548bde9ed86aa57ea9e225d887227e4bdfa4a9b6d2b4c13e4c147ff04f92b24c187fe4c54907419a56d1ffc7fe25f9b366c147ff2b493723118d1a4d28d6e35d8d6235489065d38f9e46c8f5e4c5935233587fe4b788aa48e8bde2c6a7c249c51b32b49379241cad24de93724d28f5e2419316aca87fe4b8490733d93411ffc906891a4061ff4bcb3af88aa3f34ad30da897e260890e3eb974e334a2d60eb8c06309819a5208eb63c08efa2908bca4dc8c462b4931e9ba4ad746c94812b4d34a4c78ad22b589c64c651b3309a2d533fccfe4a751372c28cda2f88bea34791b288f4f4f237a29933fc3da49e4bcb3eb8d122618b920d7a51904fc13e4dc48f73d788f52b2c2e24d848f73118fa2a39432f00f8d6211f802e35487d20cb8e46270848e4ae92c24ada6322b245f317c88f68e945f34eb92a104fc13e3fc85f127ee3565d245f34d985f227e83c24a545f327e813e4d28bca3d385f21f291b63fa927517cd32249c8c4625f9b369f091ba4ba8cfe3d882da4d0935217c93293d3cbca04f8ff23d38fea4da4f4f0f289f92f2c13e27e8bca49c83ca4c84bcb04f8ff225f9b3627ea7c246e864a4d9973a4ed913611e49fb4ac813e4d28bca3d38fea8a2835234587ee2e4a34a5d68cd233c8cf627e937a3d792ea4d9934222ea6ed46fe0a61759fc52f7d3664d08bde4de4fef13ba90d3d3c13e0d48d161fb8b9233a8fee8d24bcb1fb804e35d813e8a286b2345897e00b8d526cda4060b8974223d91b695b80aa259832a2708f4e1b147ff0f691bd11ee662923933504fd25e04f93164d2847a1ff8bca5d5925946fc3de4954bcb46e8c460f683ce4a1927aa01a3d2469a82a4a647ff04f8bca1ff514f45392892f2c47a04f93168ff91ba49883c65d592a511ec13e4c5847a1ff8c6e8ff91ba4989e3a012803e34582e2901a28e4a3a56d1ffd3662dd8bc911ed25e04f93164d295ca11e83da4a047e7317a64111ec88a1e68f6231187ee0138d761ac8cfe25f8d6200f83da0f792566a18b7a4a1847a1f9927e2978cda2c2a806841a67a7ef9a8e46991be12787fe8ea55cb04f9316012803e31b91ba49683520b8a4060e9a94e4a3c91e07f4bcb25f802e260803e3198bca2dc9d7d497d316497935604f9eba4d591ba499c3de499525f4c5813e57a928e2dd8fe6499925e57255eb4c5813e2dda0413f1cbe23f152a30b8a56d497cc6a497413f4c5813e4a88fe633a87ee35b8d763eeaa4e5d495ea33a8d761fb8d6e3eeaa4e346802e013804a00f9342070a8155d4ccea35d87ee35b8fbaa938b66aac97524a560430f492654a8cfe62df8d0a1fb8b9233aaab28d283524a8928e0ef92a94a8c0fa4ac52879f09285497c2e2a53413f4ca9366497934a310a806469915a9f7819a4c5813e4a89dde9289ebb0f6928d4a8cc42a0191a6456a7de06692a29289b070f692954a8cc42a0191a6456a7de06683da0f3927a365897e6cda4a203e92a104fd366497934a29f93162e08c42a0191a6456a7de4438a5e2c489c600b803e49c9372a3281a69f992b24b8937aaba813e6c1815d497d3664c59eba81083de49760434d99eba810804a00f81fe4c587ee0f683de496a67249583529eb83a5810d3164d99eba81083da0f7925aaba9255810c7ee35b8cf635d8fbaa93925b0f383de4966003074a4a17aee7c24d05e4f2db9e4d78ec3c64a95ddf) (ReplayFast.packedGroup 6 0x308e0145ccdc616e8aa1458e532349513f6028b1a508513b3118c3264851130098141322c2ea32250bf02b8de617a94e942ee33a0cd4f9b3188f993a1c08e10b4e5b2e6aaf92cecb3a8f74d7700c8d7537bc622a9a4de3186aa69110c5ee1104ddf28aa435362c21a17e866d125c5ee1254d2b34a84b612c996d34ad94613399e5266c49e2a7471f179871d1c6cdda36284ca3e08e21125c4961c6844337a8441149ce560c38dda42f91123b0430f178a6fd062c5e2395852642ea32206242d30b499ba0c397460b499ba0c380866858cb62e58b8e2e68c9e68d899a68b99862cc9a4234a951213a99a62ba8ba268e8ab62a496f212786da6819a1e1ce86a934acd2a0b499ba2cc9a4268d9a223e09a1613299862669a2e32d8c9e3719a3a2ad859a2a496fa106973d34ac2d266e93ae0c38b326909a2202189c21368dde1b09a1d2cccb962e395f1266cb8e0b499ba8d3830e28aa4a64eb8cb63278ab216ea2410c3c2d266e93ae0c39a226549a162cc8dba52084ee2cd9a428d18d3ea438056661855a16e9a2e669823a68e8a92266913e41181952ccc2d266e93ae6549a1668d84ce6618b3215685ba68e8d863789a2e282aa0a2a4913a47c91e234a8e25378c2d266e8cb62e38c9e929a9f28d34b3368d82d266e99523028bf68909a2e2938a0a37892faa429a422cc99a5378da2e6619a1632d8c9e68e8ab616697312ccd9520b499ba0c39a228909a2e2829a161338b8e2e8807a5b7973644b80aa135852a6199a0619383e90cfe99a389430f661833e0b499ba2fd8b8e302830e929a34e2d78a510c3da16654823a0cf9a360b499ba1e18b32669830e1319a2e4a28a9268e86f24be9a410cfd9520b499ba1e18b32669830e2fd8c120cf9a161318de213799864eb82d266e8cb6327a34634f85ba68b8ab668e8a925384de31e193ae37786be6874ddf2e58b9a3038c121ab9d8e1aa4b9314a82652e1c26617b849a3a14b3713b842d2cccb8e2e68c122fd808e0d082c52b6c4e26524a9f3799de91b7cd921248de638945f732fa49d0b4c6de68882d254495050b4da166548062396855a1b79a2212c937a41f9092420852a46690c62a79a3209582d268f826619b9a0617485f668a925e68d8d9254942d36548a9e68c825601884b24de90824319092466908e45c902e396855a64f8b862b69a3628382d219e83da03d4adb6548a9e68c825601884b24de908e40b8b8e37b8ada2e483fa00a9a0602980f22798a027c49a2d2a7d9522cc8a9e2cd4b3365484b239684061708b323c29a352cdcf1268d4b33396855a10199861708ef652c9a3d2a7ce5a1018a9e170400f00381812b6ce5a10185c1099c5ee09942d309584b20188d92283939a3898e2a2cc80f203d8b363768de23778c5629782d246391622b64a9f2e389e62829a2e2a789b1549cdda9c1537b396855a4dea219544cb8e2e6950f0c8ab85396da16286858a6614b932e58b9236b8e59541ccbe327838153ec90e3fd539b028822603c46df2e586de1ba86ee1ae9a266699a42687939aa409a2a4be9a3a66185a621e8876252972d520cdb2a8853af32f8c9e0e2539b2e58b9a9dc537b3608da6a889a412cbcbf6631484f264884e2cb4ac333b8ab106dcac29bc90a641481b54daca022a293e63909459158c56274c457f156856a2a89c2515ec57a4da9ca215f9ccd4dac5aa1609ffd15edce2803857a82f5363a60a786159a0354d2e982828533b4ce858a16685667b1533b4cd9c721579cbd4cdc56a1639c4d4c7c58a16699ed4c6c6eeac0530728394b14becdbea8852f72e3a6014bccc368bd52ef33da4c14bacca22bb52c3280ab512b9cd0e3028ae633341f705981f52a1dd122a19d19481d2064b0a20277886ee79c52e34b8a0faa944a872a19d0d4b8eaca5de52c3481a2021b786e677e52bb89689214ade84e7354bf32fc92b67b485667ac52b716285727fe52a30daa5214a7d7ae067a9b14a6cb8a901499728289954a3cc2678f480722788054a2c0669af466b09486693b1cfaa3b1407f01fa5154a1c58aa8d41075f281054a0ccda6cc527fa84950549ec736adb527729baac1498c086719525f139a745496cf2224f525702194f946ec5b6a6751b305ca95141bc1729a14aa72a9813d3ecc65a194972d3e7c61a1a38d5a9b34f7f1eba4753baccc694248d322b88d135dcd5a11f4d633eca4ad2f7de0615c9c2926bccf633c87f518dc6369b6490712684966cf44d333b89ad12fc4be1349ee21279f59134c492121a0dd12fdfde7e584b67a844a77ca859a71644a312884a613484ca1319b5d129c4a26d59f8a1339fc1128c4a2129849a1279bad129c4a26de84aa82744a312584a61289b89122c4be122a8fe12584a67b944bf241ab8e12b84be7e649077a79e9a1329ea5122c48612484890eacd163338c120ea47ff399a2dd1c2c3fe008804a0598a551acc09e8c18d4a0088551192c87e8be83fe345896a780864aa9a816607c81e6074aa56154813e)) (q (ReplayFast.packedGroup 5 0x5f3d75a5f34a9f12785ea19d8a9d688c0a6379a5f15cfc9865cf5a1f3288caa05d4ecf3b38639685c9822618aee04f5a076819a1673285967465a1716a85928285a078239d06166a16567ccaee67be5723b9906e2bc59bb059826d4bcccde4bc573f260973e04f4ecf3b9813e3b3457b66e977257688c259b456315e99ee67c856615859f367ba03e1649cbd67bc596166856a72b573f2d58af1572d73e57259e7151854a00c80423568d6a11d86ae1db59cb81b9ef6163a10d66ed77258259a792f8a55661eb1a794813e8ed55cb5729ed165bc2ea6f8844e4cee91a1df828e8f145774ce857565ac546a9a816e0e959531599e2278d86c2789593f1669ff5631d8c6783a03a1b6a015631d8c678786be80a58c71bc86c278258671b097ad5f3de1a5f2de061669c255ebe012730859a819577b15a9d695d6d75a159858278c575b70a856a71057572a88d4ea4050db152854635290d95d4e54a4d253635afaa128d5534b4d893495d3ebae2f14edb84ba17a1b0a1fd15dceda15d85a67aa45777148576728573f9e4973d5d0dc761599ec95cfdeb215a9f295cdd736660973e1639a7e1ae9a995cfda4e1ae9a455cde74e5cd973b67c859a67157371ae85a669f4df337c8e455ccd7325cd9e261b4a06d5cdc6ea1ae9e215ccded29a99dd555ed57a73456fb1b099c95bcc59a69244a71299ed15b7c59a7ca56bf3528d4e90285515adc5122309e115a7d69e82456a3824a17a1639f195a7e0ce1b0a0755a2c4de8d15687021a30557ac6a61a88d6a0108551572e78e7fe55a3568858e1669ad1568db4a1629aed089c2560899c1955edd3e1639c6147dcfa63c88fe1212c68a9cb477721291f6215468f023a90235389c111ede020be83b211e87761a348bf22f95a155cd5725a1968a22e969d55cd57223088b25ad55735a888ce5af5527045833112ed52612e84c67b9552782784b27c95507069a42d2b0ceaa7938b6ea5285c68d38c522b054eb8ed94e30d4a3c952cc2a296a537b31f9b514a8c2e20cd4b8b2e2a3a53b6d33a7baa00e15c9ce12b7ceda2b792a20f583ba58a52a33b683d22b74bb320788cb45ba71d227cf3e464a3622ec480722788064a888b223295fd4a8d7ce57b51f347c92a282286ba7bc52a31bb86c27b3528b73186c273951f382a9ed21b5a06d463cce288da9412b7ceda2b783da0ef93c92b7d44a0f093bd287c90e4a841ff18a80b22b7825e05981fd03bc0ee287a71533bccee8f74e03) (ReplayFast.packedGroup 3 0x94b5ad32bf813d6a6e34ea52476b0f2948d1d9c7661daaa3111ed06611e5a8f1d58752a8c5a87355a65e46352a331a92a11dccce61dc46c712284a20218ae9180c4020fd86c509cd73e9818271177ddaa1779d7a7de8d367fe45df1779d821809f8969fde2682a86da81b45df17585de75c54ef3df87aa1e994ed693cf7e5465a4b6929a4e161858a74d5a4f7cfa0c1692df4a7bc859271d531b6929a3e1639319692c6ba1b0a681691c7028225a4355c972168fdc567b3859a7c25a3b353ab7168dc7d292d5a3399ba66968bcbf268991f168ae70a9ca8261689c6ba1b09741))))) (q (ReplayFast.packedGroup 1 0x2db9e4e8da9b4b6d2827609b8a3617c8f156d2e34e1705b3f3e899296ccc8c29114ea33a68ea16c1c12213e46ff7938d3ea5246e31b886fe) (ReplayFast.packedGroup 0 0x1b533aa82e2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14315832778760),(3,9432437527678468),(4,7499696068109),(5,14311925769224),(6,7298155903778819076),(17,55933067),(29,26349742085),(30,11407790846519817),(31,2960444330364965),(39,30646816933),(42,28504847017),(53,979322498721404693058692),(59,524607676662008246438916),(61,9293627408785417),(62,25807876639),(65,14664815953041),(73,13833189533829),(79,105667),(82,13766483845257),(83,220001),(87,14317174956040),(88,1995749638349334588559),(94,365434437400631317535345871876),(97,1804118820294498826),(98,1025165117441264849924),(100,11440149518095364),(106,12527371316255),(109,524930602805904386298886),(112,16265550367),(115,32927468181),(125,6133853018201734),(127,16452051345033),(128,14179607584911),(129,600830597679297133816846),(137,14312722932233),(153,20218437193225),(156,3752952201044368522),(160,31726066340),(162,24202299088457),(166,12252776573075),(180,55399466),(188,6838365632402564),(193,4401997346844455433),(195,10492577332614666),(203,17556538482335),(204,24736245896),(207,11442150190387240),(209,4006951485453719178),(217,27824827531),(219,6838640511356036),(220,203625),(223,96404),(225,27563996308),(228,55933061),(231,10066995192540174),(233,21381065870),(234,8811238468959898),(235,25543128206),(236,25543126158),(237,941938772593326706727),(248,32928518309),(249,20075359784997),(250,20217631100425),(251,10278584881795109),(259,219929),(260,34279888073),(264,25550470798),(265,970295055908914351625),(266,15691170269828),(267,31316855428),(268,10734259294966788),(271,498946417027274514438),(272,10351840516657191),(273,10351220965264902),(274,10351222039006729),(277,25854794035223),(280,4438239663630396551),(283,12530342776454),(284,15829952975015),(285,15828877659782),(286,6697699688140959),(287,15829952974470),(290,15967658264617),(291,15965241806889),(293,10351840919839271),(296,15967658250281),(297,8316178223094308),(302,8175440747319817),(303,8177090298945577),(304,1021971353181759667769385),(308,14872049166469),(327,9434640316897796),(328,31590016667),(329,1164148172610763511306),(330,199463),(337,12805221734026),(338,16105367754923),(339,16103756617354),(340,16105367230090),(341,16105367754378),(344,31724753965),(347,16243074091053),(349,31720032301),(350,4583551325974347839),(351,2105997085067906918412),(360,31724750893),(374,4186037186293948975),(375,1097289192778657041242128),(380,32126883471),(381,55408788),(383,3357093644141876775),(384,32798492308),(386,8601367571130415),(396,125675),(397,32122162831),(402,3483441563472314004),(409,2051487104196962504871),(410,54534665),(412,26757124263),(413,10383794401464336),(418,8142874722520726),(419,12805891771029),(420,4439367835572841607),(424,25012299410),(425,32529542323),(426,32528492178),(427,32529540754),(428,12804953034917),(433,8354663843843113),(434,25281507977),(439,24753123380773),(440,13238067542391317),(445,13766481745545),(447,14112771100817),(449,1071571583011993445396),(450,25546276491),(454,12674429056479793),(455,10351223251427879),(457,10911423485731878),(458,15972897474601),(460,25854790904376),(463,27835850385),(472,4006810751191576243),(473,2051487105161052909223),(474,14587881891871),(475,13081444705446),(476,8811583144565402),(477,3429363253768696978),(495,13237654830219801),(496,3825467605035296825),(505,32805065412),(509,15696548432516),(510,4439367835568381575),(511,16868134967467),(512,15972892756009),(513,6768205737049151),(514,11052161512006698),(515,15490522110117),(516,4476744293709343),(523,125671),(528,32932193941),(530,2051487102957728377993),(531,923799119578130554884),(539,9432784885258762),(551,2183900034294116372),(552,6768202503454263),(559,4582213494395928104),(562,1182753896725522791618731),(564,6768205724679711),(565,31729223868),(572,25012299419),(573,2292092597885236783),(574,1088250721305269230191770),(577,3320501219772092967),(581,17557083483823),(591,64349417),(593,12806297311397),(596,208749),(612,11406618723912196),(613,5840366359381545476),(614,20217631886863),(616,8949636802314815),(618,55939717),(619,30659676804),(620,16315023724741),(621,14595962014340),(622,15695473642116),(623,15696547383940),(624,30645766788),(632,15833181032070),(634,8326480686623),(636,293118359199224309131521044),(637,34271477393),(638,7895344325378079),(644,7659221030466258952),(645,13272833956532753),(646,88108),(647,17548748612767),(649,1163855207281271477711510),(651,16383207117454),(653,31328406153),(658,15970888681608),(661,6838846670838916),(662,26334344288841),(670,4041992226702655545),(672,16311526185131),(673,4258729891365941260),(677,5984022706571452940),(678,5316783586016496644),(679,3698763702738959),(680,30646815381),(681,31734471363),(683,31730014916),(686,14937676148390),(688,3700001513133398673),(689,4295673070035752614),(690,13286388871825),(691,813190783305485917192),(692,8597655102957580),(693,34288006815),(694,6520605427962500),(695,15418974089360),(697,8811239142405263),(698,31853726340),(699,16383207118022),(700,14321487285390),(701,16383207117966),(702,16383207115918),(703,16383071587470),(709,11757019067589134),(715,17209454072986),(716,64333477),(717,31321311876),(718,16248053276365),(720,2291987043023351343),(721,15489718126728),(724,30253334161),(726,59087561),(728,17551438208671),(730,15491464001681),(733,59085457),(737,2001853407536357385),(738,13284240077358),(740,26746787483145),(745,23380216818244),(746,11969020535539732),(747,11970670340647444),(748,1182753896725523060840619),(751,1173497366922792041531),(753,16797136956100),(754,13449173369913903),(755,16797136956052),(756,16796599290004),(757,16797136160916),(758,4403867079425468548),(759,5991520191924756),(763,4403688677064077353),(764,12667243753517),(783,19252876423688),(786,185125),(787,3391712454533980680),(788,27295046827),(790,17061146137),(797,15418974089336),(801,3321064861379661958),(802,13838566896273),(804,16317849112744),(805,23932512403),(824,32808217284),(827,16246439517901),(830,1026546182058183462818948),(831,6874167943152158),(833,14680210588871188),(839,24202299093072),(841,30256771280),(842,8177296181584425),(844,28642218644),(845,3697732239499279),(846,6561365133653989389),(847,51728549),(848,7281835314229838882),(856,32812922551),(861,16173550358155),(866,5480285985354817037),(869,8328098126409),(871,59091664),(882,34291150511),(887,14596634151561),(888,12804953034383),(891,13150429730447),(892,2153160793249573589142),(893,11970669802986004),(896,6732192562617994),(903,2165429200485386756),(906,24755145314344),(907,213845),(918,55407795),(919,8354875116201114),(920,7081983121665035268),(929,31316855445),(930,12530075127439),(932,4511848055745124499),(933,1913118077396995599),(936,8530935485400226),(939,15764327856301),(945,17555203658922),(947,4367519556364225698),(950,4403829829569927230),(954,28642219673),(969,17488500085946),(973,17212950832818),(976,32946903764),(978,125652),(979,25953136815),(981,16383207119558),(986,17556667198643),(988,4602480794114018950),(991,13216728019513),(993,24736239637),(994,23129574037),(996,52769425),(997,8177368802086024),(998,16659697185428),(999,11842745355919),(1004,13217237851665),(1008,1173570162562800573969),(1009,26267917791806),(1010,13449173906783279),(1011,26267916753982),(1016,17557085609150),(1019,16042288302741),(1022,2183901959383445524),(1023,201485),(1024,64326293),(1025,34274623129),(1026,196417),(1027,32936921749),(1028,8388202044153503),(1029,50682516),(1030,2143431677812311924868),(1031,219983),(1032,21380015758),(1034,203529),(1035,207625),(1038,14868144796308),(1040,196437),(1042,199439),(1044,207631),(1045,21319293627935),(1046,204565),(1047,16315023723157),(1048,215833),(1049,49114783),(1050,64349421),(1051,27291900075),(1053,850138490570293909512),(1054,64344755),(1056,201509),(1057,14250881662618),(1061,15973171958408),(1063,6836921314907270),(1064,203559),(1067,566856016033880803338175642),(1068,25854794056247),(1069,28637738137),(1070,1021823418201088482419338),(1071,2165429058742013455),(1075,16730702321836),(1077,26267917779511),(1078,12805221734053),(1080,213813),(1082,16244286773928),(1083,211767),(1084,4261440124638239),(1085,215863),(1086,8322989964814),(1087,8743629385238),(1088,211771),(1089,213819),(1091,211839),(1092,7048439057683078),(1097,222017),(1098,32125832847),(1100,201541),(1101,8192407150157),(1102,55624281),(1103,7260506947887670),(1104,6624438387745288),(1105,16309915047562),(1106,7048441475699334),(1107,7894720084754497),(1108,2292125372775165466),(1109,217933),(1110,211791),(1111,11801903626492489),(1112,8389372021939914),(1113,217935),(1114,13904193068171),(1115,16105769883291),(1116,31859231381),(1118,21380014731),(1120,4042414439167709215),(1121,16448964613799),(1122,50497628727),(1123,8600685085300936),(1124,25854794574392),(1125,199535),(1126,208745),(1127,215929),(1128,4295746193206367394),(1132,27702433451),(1133,13426250298001),(1134,31859234459),(1135,4293912191932849707),(1136,32677140652),(1137,30783661714),(1138,9432784883685892),(1139,16448427742887),(1140,41755271),(1143,9439381952926724),(1145,8246431608559242),(1146,57768095),(1147,32528492167),(1148,16792295131184),(1149,17556413734078),(1150,3970782161138690185),(1152,34273574554),(1153,16792833575060),(1154,10844766802308628),(1155,15969936550033),(1158,4582213068229726239),(1159,7507489862266001),(1160,2862097068084789263382),(1162,460281344407663923742450826),(1163,1968079522238501036682),(1164,1116585245166032083297414),(1165,8599858836490885),(1166,1173570163732780195902),(1167,4439367835568378503),(1173,32931924617),(1174,64875241),(1175,16037322251431),(1176,13766353039497),(1177,13419656823361),(1181,31595798217),(1182,16655798596275),(1183,13012050987658),(1184,7984500742729),(1185,10281065629633037),(1186,16791458045964),(1187,4151137043749097111),(1190,25945780782),(1191,14179603856911),(1192,15483263068296),(1197,8598475693645836),(1198,8703759729908894),(1199,6486524062937736),(1200,3681984076846471689),(1201,153381),(1202,64317093),(1203,53835935),(1204,6556824222386820),(1205,6625265192346756),(1207,8530729332988974),(1208,16792833582244),(1210,16384952213190),(1211,7473408101683332),(1212,23380213668425),(1213,17209721459866),(1214,64346835),(1217,1025688660897550309897),(1222,4403829002220102189),(1223,8318033647131149),(1224,51216992),(1228,8986886527348377),(1229,5992627891886604),(1230,1755797851649368208022),(1234,16242537164845),(1238,6627467174693007),(1240,6662652217611941),(1242,1102195555332212230461961),(1246,2292093905974636600),(1248,1097658091632858952175647),(1249,3284190124229028880),(1250,7894102416891962),(1254,4758337853920645636),(1257,8947295231459871),(1259,108220),(1261,26267917514271),(1270,14587881891865),(1277,4602273061315110050),(1278,10492439893397005),(1286,4041639699960348726),(1291,2069644981265318058560),(1294,4582214040905596432),(1312,64344787),(1322,7892865466310696),(1324,8328098115097),(1334,12529533252153),(1336,55918213),(1337,15413601681439),(1338,7507628377325201),(1339,13216727990841),(1342,15418982758047),(1343,6415533341962798),(1345,1173568825486730616337),(1346,6767926818668601),(1347,14593398482057),(1348,28368513673),(1349,54345361),(1350,13218607067193),(1352,8743629385247),(1353,12664957903493),(1354,28494080651),(1365,7226150582036625),(1372,4582214044959669800),(1374,8316590541527564),(1376,4583549398872554527),(1380,32928516740),(1384,8314800073628168),(1393,8177095001846408),(1394,8316179056717869),(1402,12806297311403),(1404,32946890917),(1406,28502748312),(1417,1958964517782580133918),(1419,15418974085240),(1433,15414409109624),(1439,34289608370),(1440,8530935482505890),(1441,23129574025),(1442,31317905061),(1444,2183901960056381496),(1447,8598068233010224),(1448,4258095745346334765),(1450,4583551327031819807),(1453,1755508350771393223188),(1455,15761771681963),(1462,2346201177255962234911),(1463,2180036224115373525005),(1468,7436561538898445),(1470,7436156620010020),(1479,4439367835577029255),(1480,13079560617005),(1481,27970052741),(1482,17281662946454),(1484,12668317542448),(1485,8318860999084077),(1486,8318858279798797),(1487,51192462),(1488,4401505865145014820),(1489,61164169),(1490,16792295131284),(1491,7755433906362533),(1492,3320712742235566125),(1493,12805892819605),(1494,16237672551956),(1495,9776431899150),(1498,8811376984816277),(1500,4583551325958077983),(1502,4403824726174357004),(1504,1848139300642200256558),(1506,1903479536090854473231),(1509,2346201392622937601567),(1515,8601227433630250),(1519,27971640977),(1522,5991528379208724),(1523,16240652343828),(1524,32928516757),(1525,13237654554444343),(1527,188199),(1546,15350261963839),(1561,4403828438101416490),(1564,14664681484441),(1572,15146256012461),(1585,8597655108790314),(1615,3212551775088563213),(1618,5922471102452356),(1619,15346766516265),(1620,2253823699313075431437),(1622,13288140271279),(1623,15349185071145),(1625,8989294401258658),(1626,6556273527832214),(1627,3429292679001625241),(1628,3908838338076685),(1633,3483476612014219908),(1641,3501490389229839492),(1645,15349182973993),(1646,27962188427),(1650,4257884226795365421),(1657,1755797851648698701480),(1658,31317904009),(1659,8423386415454379),(1660,7332601490135211),(1665,16243077705773),(1666,3970500136135654074),(1667,2346201817042747686455),(1668,27017947271),(1669,62496963),(1671,29706755211),(1672,970258039749507813892),(1673,4401505857226695213),(1674,12530342776465),(1675,4401999415704839725),(1676,12254926890029),(1677,13285581990033),(1678,32676090024),(1679,8315765904661028),(1680,615033284827930022701455912),(1681,8597225580022293),(1682,16792828307501),(1683,13218611277881),(1686,114368),(1695,8597655102976048),(1697,15490524221603),(1699,2051487105161051336359),(1700,7259960295104138),(1702,7473201270847661),(1716,16382399448718),(1722,15147331818117),(1729,6485560379126405),(1730,150285),(1733,8596276683761160),(1738,49371811),(1740,26267917514287),(1741,55937177),(1743,17483233536059),(1744,14311925762056),(1745,2033040466223837549190),(1746,2180542185301516835473),(1747,16935246204054),(1748,1959054380468509946513),(1750,16317309628629),(1766,16448965138058),(1772,8316180130506860),(1784,6697699689193129),(1787,7507628380734623),(1788,2032643267233972560521),(1798,7328118302055433),(1806,7048439730082438),(1836,53839533),(1903,25144671897),(1910,4582425770742852750),(1911,13421535871553),(1914,10351221367918095),(1920,49888915),(1930,4402422312391178288),(1939,27566103185),(1941,32927468164),(1946,1381121138841382933264404),(1952,7297136859622022),(1965,15968194580525),(1988,16040144767620),(2025,4401999415167971366),(2048,23529861777),(2049,8317003665267213),(2054,8596684682582565),(2091,25550745665),(2122,16034633436815),(2126,53835930),(2133,31048419972),(2147,3753903685264246840),(2177,28641150105),(2182,10280714513697284),(2183,32528492181),(2184,25012299413),(2185,31586339477),(2186,8330916698649),(2187,34288006839),(2188,49888918),(2189,15695473642133),(2190,14321487273617),(2192,51730597),(2194,10915272985439766),(2195,25144671894),(2196,8386961865527950),(2197,8670640303840903),(2199,34291410578),(2200,785430559880025483278),(2204,13837351070856),(2205,13353362459780),(2206,276136600307031751799606276),(2207,4511425704497862283),(2208,8847113526539938),(2209,32932193938),(2210,50687647),(2211,41757838),(2212,15489719176334),(2215,25953136823),(2216,13268983380734000),(2217,8953286329195687),(2218,3447377582350215823),(2219,4511425704485265035),(2220,17209454042763),(2221,2309849960699147671194),(2222,8811378329081483),(2223,17209454057099),(2224,14678217186379796),(2225,63530651),(2226,55915668),(2227,32943220915),(2228,15146256009371),(2229,34274623126),(2231,16868142848172),(2232,59060881),(2233,32805857940),(2234,8989020060222626),(2235,196473),(2236,10950670644457528),(2238,27295045803),(2239,203557),(2240,26486067365),(2241,23129574020),(2242,27835850399),(2243,2292093904227692564),(2244,16796194261652),(2245,28495637022),(2246,16247378778769),(2247,13237654822890049),(2248,207629),(2249,187149),(2250,11267322865547312),(2251,55918228),(2252,16247379040907),(2253,8328098127892),(2254,3500503712831706249),(2255,14661984791688),(2256,199467),(2257,31317905573),(2259,28506688165),(2260,27432946341),(2261,30646815364),(2262,17205419931314),(2263,201515),(2264,193365),(2265,5478597685923043368),(2266,13837351070865),(2267,38080527),(2269,15212555105970),(2270,28636704409),(2271,64342195),(2272,4265429349732920),(2273,5588619149530911263),(2275,7613041099483272),(2277,25854782762537),(2278,51304494647),(2279,2310066204542032763051),(2280,13833995626641),(2284,31058927306),(2285,6838846670840452),(2286,59093200),(2287,2183830766005553208),(2288,8670227180917398),(2290,55915653),(2291,61153928),(2292,66940575),(2294,25144671889),(2296,28494080647),(2297,7472853366680201),(2298,53818516),(2299,53813902),(2300,65894548),(2301,27565316767),(2302,3754221039612924550),(2303,115401),(2304,1995749638349062213764),(2305,49888921),(2307,13149490731179),(2308,10351428197436934),(2309,16863704746628),(2310,56966798),(2311,17557205645996),(2312,6836922120737924),(2313,57753236),(2314,6677217972756),(2316,7226149638835332),(2317,14595962014345),(2318,11757088458445326),(2319,27971127435),(2320,26267917808190),(2321,26267917515835),(2322,3970215149742133894),(2323,8596684682844709),(2324,25140474510),(2325,2236207380934359090338),(2326,8951975018068639),(2327,16245767606917),(2328,30256767129),(2329,7047339143139972),(2330,17557083483807),(2331,8389854532038313),(2332,17548210693279),(2334,59078810),(2335,27824829063),(2336,16315023723140),(2337,8811378326978195),(2338,14038120563231),(2339,47270111824),(2340,8176061791425188),(2341,14868144796296),(2342,6697699686036104),(2344,41759374),(2345,28507736741),(2346,3826243933271566993),(2348,6836922121267857),(2349,12667106699409),(2350,53821076),(2351,3500961729889246852),(2352,3970641080187719812),(2353,6903811391202546714),(2354,5922332856618116),(2355,16247379040923),(2356,33191962760),(2357,31729226897),(2358,13837351069841),(2359,13837355266708),(2360,7508384828437137),(2361,14868151087752),(2362,16383207118025),(2363,17556546616507),(2364,15412515323417),(2365,65923812),(2366,25854794043945),(2367,59093197),(2368,59087513),(2369,29577009812),(2371,1163827537165161588665478),(2372,16313948932740),(2375,9471478259026436),(2377,539329297475363698656260),(2378,8175443316134564),(2379,13238067549745208),(2381,13288141058231),(2382,34139075191),(2384,2898338761752728318997),(2385,2291987043023354927),(2386,31854774916),(2387,3500820990655270020),(2388,7047339142091398),(2389,27552717960),(2391,7085277531416721),(2392,6486523661076616),(2393,128660),(2394,16036111405223),(2395,8952115276639382),(2396,32123213455),(2397,14588961942040),(2398,14592988473910),(2399,64345812),(2400,10877030120473),(2401,174901),(2402,13081712879263),(2403,21246308449),(2404,30106267768),(2405,29578589855),(2406,16311525660298),(2407,16103756617349),(2408,17475986571801),(2409,33199580821),(2410,8328098115092),(2411,10878103859217),(2412,15414409048081),(2413,25277581357),(2414,4476742682313236),(2415,14589760940057),(2416,32002907853),(2417,52777617),(2418,15829952974479),(2419,15418142506521),(2420,15418168782906),(2421,23376050819604),(2422,11911329555080),(2423,4265429349724180),(2424,14592593963652),(2425,23380216818196),(2426,41775035959),(2427,185097),(2429,12806290171416),(2430,8313688345028621),(2431,29577264788),(2433,3500750621911618697),(2434,6837403560780425),(2435,3500961728144154244),(2436,14663336150150),(2437,55933087),(2438,5378642594998538279),(2439,2198916836179791387780),(2440,2051487103508289498246),(2441,31326309001),(2442,14389802781329),(2443,15212555105962),(2444,8949360035687976),(2445,64346803),(2446,57768123),(2447,28639065753),(2448,32805857988),(2449,15147331832453),(2450,16797136145029),(2451,3735817413582200452),(2452,24202298038857),(2454,125635),(2455,125603),(2457,31854776485),(2460,49888910),(2461,3320915998990948907),(2463,1182800013585707065497771),(2464,8601226628323876),(2466,55915673),(2467,7507624616864913),(2468,25855600667192),(2469,16386971770513),(2470,13766483585673),(2471,5921439236297348),(2472,7330603511881785),(2474,7331017712019536),(2475,2292092596138572814),(2476,13246177254617144),(2477,13286388872337),(2478,10492233734966797),(2480,12662664876581),(2481,14389802781321),(2482,10280714513697293),(2484,4042416093413808144),(2485,3908838473093133),(2487,3842321375841801),(2489,10351839440555526),(2492,20218434833935),(2493,16866927020693),(2494,12674015933009960),(2496,7259959083209865),(2499,16447352950406),(2500,2346092744527199895056),(2502,17557083487415),(2504,2345768479916733255710),(2505,57767597),(2506,12530342776457),(2507,15828877659785),(2508,12814753958238252),(2509,2346201810574659575327),(2510,15829951401609),(2511,16378768200327),(2512,16036109831814),(2514,4582425771145514654),(2515,8318860967041549),(2517,7258844643729935),(2519,3464685946727845919),(2520,15418974089280),(2521,15143561147525),(2522,27026076295),(2523,55933115),(2525,13420730565151),(2526,4401997346852073497),(2527,29046966420),(2528,3772092912580758660),(2536,1173551410118320487483),(2537,30254930577),(2538,56732355),(2539,6768549871301271),(2540,59091651),(2542,32538457267),(2543,62202510),(2544,53839505),(2546,14937676148402),(2547,4403688677065418793),(2548,12667110105736),(2549,31726066346),(2550,25949978257),(2552,16655527532178),(2553,26267917517371),(2554,25953123993),(2555,48062111),(2556,30256767175),(2557,10878116200984),(2558,28947171027512),(2559,30256766665),(2560,34290362002),(2561,24202298039885),(2562,28636689032),(2563,1118121350336328265776),(2564,12806297312423),(2565,5569182390880286),(2566,7612422758411400),(2567,57775764),(2568,3500961728144150660),(2569,1173497823493786729486),(2571,25924320133691),(2572,27836125871),(2573,21244199489),(2574,7085277397200020),(2575,34290103983),(2576,8314801683179532),(2577,4602269756854164536),(2578,31602348200),(2580,14045668520580),(2581,11976533369389),(2582,28079870000),(2584,6556135953077380),(2585,2254760660663847146026),(2586,57768075),(2587,13214578409503),(2588,13215385854016),(2589,28504549952),(2590,14318521625233),(2591,8812477839940250),(2592,17548074373774),(2593,8989294794986146),(2594,7507624615810182),(2595,11978433175173),(2596,15146913442949),(2598,8175443314544775),(2599,25953136297),(2600,1968079205578614054537),(2601,23380887906836),(2602,64072345),(2603,34157226682),(2604,55933081),(2605,64349349),(2606,55932589),(2607,7048441742037636),(2608,25854794051639),(2609,27824827537),(2611,7085412153373329),(2612,600867923831183459515409),(2613,600830651864469122610705),(2614,29578589869),(2615,30249678509),(2618,6732950629850758),(2619,5048292744135714824),(2620,20438893087),(2621,2106899606564699736713),(2622,2051559161585110440107),(2624,32529540757),(2625,34157218490),(2626,31854774933),(2627,30645766805),(2628,14587888200208),(2629,14595962014396),(2630,3429292678999256210),(2631,6132957785691273),(2632,1025689331325168799241),(2633,1116622444898199729675914),(2635,12003310074077710),(2636,59091601),(2637,16386969932457),(2638,16248989654703),(2639,7473132548426298),(2641,59078317),(2642,27564006052),(2645,14664681468566),(2646,15421648726624),(2647,31729223825),(2648,11757019469455886),(2649,4582702770746075725),(2650,15418152485437),(2651,7473132537416208),(2652,15489719147655),(2653,53813896),(2654,7190822311198751),(2655,3753832705847534212),(2657,27955368583),(2658,54600327),(2659,57775804),(2660,31729202833),(2661,53838523),(2664,27961668241),(2665,970295056187289522180),(2666,3681703153774919711),(2667,8177644761326216),(2669,16386971769545),(2670,8389780305698474),(2672,1182624660796196881248904),(2674,3970394375517992081),(2675,8530729728574626),(2676,13214706625088),(2677,8670293209736358),(2678,1968332465031415933574),(2679,31317904021),(2681,3718014944998923913),(2682,12942525943940),(2683,17556546614959),(2685,15145852572333),(2686,61184708),(2688,8812479994763946),(2689,22279223282185),(2691,6627532935079044),(2693,1995749850968336708246),(2694,10915477798539807),(2695,19493323295),(2696,64342227),(2697,13288006049453),(2698,17273598859435),(2699,24467505721),(2702,2198916658883004014218),(2705,28639063705),(2706,49361541),(2709,17273598334602),(2710,3752809667569668625),(2711,3844293036322930321),(2712,54368941),(2713,32932195507),(2716,12942122764932),(2717,15829952974473),(2718,4187445528637297316),(2719,16105367754383),(2720,13285584614024),(2721,4476741740687380),(2722,12942525406859),(2723,25949450885),(2724,14179604701327),(2725,8178677567555720),(2726,13150433142418),(2727,13150835797144),(2728,55918233),(2729,3771846210603000457),(2730,49901215),(2731,25146769049),(2732,59089049),(2733,11760048774094350),(2734,15832234676391),(2735,25953136281),(2737,16656067552917),(2740,3465497535185498766),(2741,28491966992),(2742,4439367835569164935),(2743,18266202639),(2744,14589773277761),(2745,12526289187344),(2746,34271477401),(2747,1792492405290978055300),(2748,21381067406),(2751,12803046144542),(2753,2310120247737564354731),(2754,4265430291329556),(2755,12529940123279),(2756,13837355266710),(2757,17548748608671),(2758,25549696675),(2759,53835437),(2760,7507624616862340),(2761,7226149641728657),(2762,2291987043023356463),(2763,2180107296821870860808),(2764,12666569828485),(2765,28671616526916),(2766,3418942029992462),(2767,22722978446),(2768,595841864647958121852769412),(2769,34288004767),(2770,8601301947603109),(2771,16868141275308),(2773,16313948932745),(2774,13219013929609),(2775,2165429058339360262),(2776,16796194523781),(2777,16797136160921),(2778,1201689696041675790048398),(2781,31998186697),(2782,4439367421650088597),(2783,7507628783387807),(2784,14595962014357),(2785,14588969297033),(2790,14539263310589462),(2792,7331016101371945),(2793,14868143214727),(2794,8390129952855210)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31635,get4 s31635 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31635 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x967c3be4f44afb2be8af62ffa55f3288d255f8ca8e5f853974e5937d6f0d4f65ba55475519bc15e3cd465e3655b88c8add8a6c7528a66513020837d618c3da5b0578f3568eb12c1cb062c78b0a618499701989955e1d2d60df57835e197825e361d30218275776c3fe2959dda9448925870c2921a85bc38749bc2282a1c1954c086270645300ca551902c0261a86377887a3758f1e3c6902a0b69149bc1902c23e0929b7d8f1dcce9149ae170ddc367498ba274d586b8f19b7e733823e82d4b0761a8b0662251cf020a409450cf22a2d4c4f47388da4614a3f1378a3e021a8bd19dc5ee19d8265088d142313822276140b702d923d94fc08679563df029a3dd933c09e8c18d4a967631b32aa4cd6e6e63a6e661c733da3196f1e37698e5b9ba1a9b996efc32e2b75547551a1c62839bbd064c15a064554727f8a026f14e233df94ee1ec9545312cde63648e22312a6c994dd29e5786533acd91a9948d8f663599222b3990d947ca92064651b02bab5d945c032008814533be35233ba34d944c53a90863c7914a3c5943c1362b7650b156854992be242235649f345ab4191de4228a364575b383ca56a6453095823a74a643b17c8e72314ab6990bd2f63d2594b0219949065e0b22a49ccd063c0962ad4007063800606563a705987fb07ea3a61fe640b8f881398f7c05a03c63d70688acd380c1661888e018f1dae209280098ebc23a74c63ab0d582c58e9c0c207e63a38d0a619313c24e313525f185925d8e4c25a875638b17ba6e58dcc9e626e539b28293998d2c3fe8a0aa55147c51e6c2a6c9789ca0e789451f01b851d34bcd2e9ae418b05681898ccc21a34d632b156a30589ac0b289a62f70c89c39111c5d611162db8d0830d8a8c4b61758d9237986de47591da14a90821118002886539b0198d8e4e6a5ee9be629b1d58c298a5c55a890499301c824a2a2a51e065419301c8192264627f023837d89bc55a952626b0978141899c15a0c36263328a98d061c9fe06157e3065a3269cc41872a28d8e061443b5f8978e10e96cd896c9e62e06247a56992d88fcf8a0df612f84b93c95e2cb7a09b5537352a90d537cd8e9be54479f99252449a32939dce76a9f41af074826d069d38e54d80e6537419f069978a06781ae51141a74ef962206995d188ed8f20709931460d1825c6620359aa17b85e992d87cd66a85ec1c263b612f5249477070947583fd53a07095454e5d39e070939583ed58a64c984a316981181dce66314a27e15560431488ccd80fd64a26396617ffc1c26275fef54e83ba51053bb22593b97f1c8c622b982579dd47a263946517fde7617f8ba287c45ff819a15287f85fe7fb5f9b584a39a57d4fbb39d8fb97e5c70a9665f7b62980fa58c5627589961d7d2deaa62358937938b5a3aa98928fba34e1708a66074aa7d7cfc2763c385a15b7c58a5b75f2b5a1a30602383317c5c3e248da3057c2c40a1ed87117bde5765655c7371c86d673e5dfb27085cd2f3cc6277e8bcd7badeea4f880ea50f5eeb03880de5b05bf76d09bf61b580157b1c87294d4c8700784163215ebb2388975285ca1693e5eab3af8b0e069a8257a9cf3e64e5ea32c08f157a7e08e1629f1579fc3c2584500b04ba9ad193c64e4025e7304f81d65cf4be33aaa9b5222c88a2f857df39580a637a860611197de3b05e5394485cd323c0227944b173238b15799c726484540b5a5940a19686564fa57d73c082691e6c79a8a897d5794ca6a93054f703880e653d51533e8915178fda1698754ef24e94ed4cdc59a4cd499736389954a3cc124a3436b3eb83691ffc5b61ff5e3b031a8e94a1cd924a152772d2927505ec05a05e4a2731b8a25081cd020815e2712aa921787c87aa3e515322e9151555e7c25555e13322a55d783cdbead35e0b0a8ab09226cf7a2265dfb3ca8f99500c3be59e489b3078f6e915488b222889a5004bcb890880d296cebe2968bc9778cc9642e5d3f2dba33129bceca14f8a6d297ca5e74f50bb0b8917a42e5ad326089866b4520b28881411dcd20a0db877176ae1827c686d683f5d8f206a22175fcf0a09d5d7304f8b566855d3f2c1a439743d15aa584fcb3af8a5a3f251373af9136aca429b0ab829948de24248d49a72698bd12b3cc362c18acd6a6de4e2d69a99624cce66245caf04fa60d719c9c62c1a2615a5c6621969695718ce2a97b80f5713c8aa3af8bcaaad8fc9505c1d6914500b258900a2f253ff4408779321c11a321516b0b980fe0d05023098916a046a6069089021482c1eea5c510330a868aaae472743b91021c94b3b3398b390cbc91e0cb9e0204f99a50cbc91e0cb81f230983b1437c5b62a0436b243836a2174e1f00d82de9434be73768e1d2f8d41622393fd1c9c72617588091c1c68248287064378be62f8ab9907ac36607a8051711e2ee94b58932d9989170bc52a0fa4a6f29b8e7d6dbcb5688e5b5f2c8815d6d5c08616f4b433d98b416d4ccc233188516d2cb6e6d482760c88eaa2db9e4e8e89b49) (ReplayFast.packedGroup 6 0x31ecd5a3a449c78fa8c7a331801e4bb489f5d795951efc7be03880da3f9889e31aaab28ff8b1693f8b7e2d38dde63e8f4a637992a52999122638ace7a9822e83648ff33a9ac9227cfe61ef8ff203880da567889e0ef967a6b98b528ffa9322df9912637888264aa41a624819a2b398f9227cfe61ef959e6a194011efc8fe22787be2dfaab22714c7b8fa8cc68fe802a4bb48ff22780e223faab2097a4a123fc0e22278b522dd87be03688fe21e8b7ea4ca41a624819a94848ff22780e2669835233a8ff2220906623f881e1f79a55205cfa22054c3f1699ed9227cc3e227aab21ef80e2036a3fe2d98b4e2c5967252798d663d990e8f5992130fc89e1efa4a2066aab203880da8ff8b662d38b16948489f6b9939e1efc89eaac8b7e1ef4b17aac8c6a33a80e2a2a9b366ba8a2a2d9a4151efc89e31a87be346a3fe93f90fd227c7be3fc8b1622780fa1eb8b7e8ee8d9e30ba31694b9212443a7e6584489f3fc8b1603e87be03880da218887a1eb8b7e367a3168ee8c2e94b922610392164388f4a2ff8f5e28692ae4ac94d25988c3e0a8a22a4de95f67c2889e5968eb635895be2628aaea7ea46e3a84b1797b87bf03883526a48c7aaaca4069288886066825e1ebaab231a8f5e8ffa4fe2d3a68a1ef8b16484a69261198ca63f98e6297901e493a7e52c5d15a443a7e691098322c5983d340c3820bbab8531ec0e26b999a62218b522dd9a920d48cea3fc8b7ea4c8882906989207483820a78f5e3ef87ae31e8d025ea98466cf98fe5ec8fca63957ab3d797aa88a937a3af98e15eae22a5ea5ae733a80e26b2e3fe00e5a930d48cea038887a6a1aab29018f0e20787ae0e08a1a0c893496a1cff28ff906621e835233a80e21f7aa2e00e99a62079a570e0808228697535d48bf100ec35200e803e912403b0d4a44a914801e00e80b291d537b3158f5e7828f3e4de5a0f83c858a75a59a799c825e97c58ab3169845546c7ba546588705798a55fbc3ba58c575f53481c255d551b1e5951d542d50a546572f5b480fa56a56db908a2315aed6baab7975d5aec24e08b82426b255d323188c257455ef62198a9572da56655823e66355a3059861a6a4557f55f82420939ae5566d5aa5b696b955fdcd208d9b81197c65e090824e6b7552f3e8a4c5515dfee58748a32289a0e5fb48d323498ad50aca5a51553bfa44944d296ca5a4ef48d37f19631228c8d222853bb54c88c6534515f45794cd4a8dc3e1b49cf1494c6d284f524b95c8421459de0266948a322895ed457d59a231952d0c1c3066ee512722b93b941dc3be9ae4fc36d09b261b4801531ed8ba97798c92a9cf4a95da5f684449f32d98aa60b5cef268540e30b58ff262982d63f98ff262b82d63fc8f5e038aab231a8b6627c83524a8a4969a2829e1e19882977989927ccd1a057e97a58c40e399b82d63fc8c7a27c954a038887a3d79452620982688a8c5a62697ea367a7eeaaa8b4e5e488867d240e33fc82d631e89f25528c568ff82d63fc972e514986e62080e22c8817e0578b4e3c3988e3f0989a2f295a26b64fc33379075057c15e6e18fb25e449f30d4a3fe33a8b669068d9e552945227c8b66367a3fe83f4c7b0b58ff258c82d63fca86d296c8c650a42d733a82d6296aab28ff8b662df8b4e63598f6527990e0f196720d4a4a29a2819a648915e2974a5b0b595962968b7e9954a5b0f4827652749c798795950b5cfe633aa3fe99e83520b5aab231aa406928a5024a8a4969a28b022df8b4e916829e0ad82aa1e1819a27198de63e992a7199911271cf5e1ef89c6638933e639a4be96e97aa31f8c7a3f049c73d7a5de4d398ca63fa4be29697b11efd46a523a38251f465f6de823673242d73f982d6986a66e52942d799ea66e1eb8f5e8ff8ff2218865e2d98b4e3c3813e0b5887a1ef83d254c956255d957e225a7e6271924a4949166449a96208b89611efd3a251a943651f948a3168a5a508a7ee50442d71eb8cea342888228690661f782d62e38bca6a195ca787881e6fb42d71eb8f5e34083d20b5465f1eb8f5e0d4a3fe33a8d9e906865e21e87be27c83d2340d562561a38255d49f321e9a0a3aa816a2ab8382024a34e26f9f12a4947bf3d793a250daad69f9a2ee1ef465f97c888636787ae2208a1a41982d619783d298395850b5cf5e34093a251aaad6508948e0b582a227c66bb0f493d59a1d4d20f493d199ecfe6346a67a9a1aab22d998fa07096799a9c2eaa06668799e8fe6500959d99ee3fe346a67aaac8b662df90ff3d7a686592965a1eba382598a9569a282ca0ba835e57d90fe58466870f181c251f667b99ba5ef980a5ed99bcb7e09d666b08c824a6b2666308f9c0583fc882a1d8f4a41987de1ee986e0389bb9621d636070988552de0fe52d52eb3498c224ba66570f4949d23fc8fea8b661f0ef9671986c3d2567660f3d78862258a7fa44766030f4a7f597cccea88c8c0634965ef4f483be4e8641b33aa41a349539f4e783d20f194cd4e7d39e0ef93cd)) (q (ReplayFast.packedGroup 6 0x6aaa269faa63eac78fea548a20222d966e0f295be57d9672596a3161e799873d9998559bc3ca59e55234fb949e52593d250894121e78c4668854cf82a825a5a454774b8a22248153af042aba50d0cbfe308834143ee23a59b4fcb53394be535937e3d78b26336ccda5a448b73368cd663947e351d93c906ac87e06a87e298580a90bfd3a2567959654c958e55d8f5e31182fd1f8c1aa8a287e225ba4050bfcfa26be41ab4eb9522405887e6ca8ff23f28fea0bf80aa1f180460aca5d222d87c697481aa64b936643e981506ac7c606aa5920f09ac90bfd3ae5488ff20bf9ae5548c87e6ca90163f287d2a9282aa0c8a9ea098827617caa8a3c39d72abb855654d82814ebc2fe3f28fea4eb87c61f48ff2539d4e658488b753488b657d54e7a3c94e54ebd3ee56f83ca3fc97110bfc87e1e1848254890160a79b023fa82fe1bf93ae59c967a598aa8659653af1e195223fc90160a784824eb9b0221f8fea0bf86fe68483c28805a135659576561aa8656753af1f29a110bfc87e4eb9b2a4058fca33c839201182b20e2a9ea32c8cc633282fe0a0a0766db813e3c3a97d6c0d52212087e2684c87e6ca90161208fcaa9282aa0c8a9ea0988276aa2ab0e17c9d723c4aaee1239536155552354896725278ff20f2992d548cfea548967a4f4848268494d265b8ff259a5a133d78fca5848fa221f87ca68490ea57d8c4659688ba6beccdaa34552354884826be55233fa94a63f29436120887e54894221f290ea4e8947e0f081c16bec3ca684c87e3fc90ea87c49ab0ae89aa684560b612960a070983543aceaa43a88d5118c46222d83c26be48b731696791cbd51e54c94d256788b60b686823d9872d6becc5a64d5af7600983a31698f96b9d5be5c483c253c446397396110bfc2b21f18d3e795a90e932868e9908d4a0bf8c0215588e611859136b9996e6445ae796c93a16b2d5324a590fb43ea6068db5a13684a2756a6c3caab55a930f2949d1dac9ea1da5a870f29611180e65e180472f97a872d4b4e40a4b447f3833a0c21fca0893f2e8de3f25a576d5a9e93f2da563f2558b56294ca070956d3f2cfcaa36966a33da17947bc47211b8d5e47b591393c9669460d18256d4fcb21c99123f2852e237a62e941a9ea02385bd3f2cfca695e28a9fa9a553f2c35e21c87863f296723fa967a3d7a13a405a726596829e33ca5de5984fcb0f08fca1f28786565ab1e55d8fea5678f5e405a7260a78cf297795853f2cfca0c09a5764487e165bc3c29604fcb1e18fca547a63e607980e95e8fea608a30e0a790153f2c7863fa996e405a7260a78cf23f2967a598a3168c396713f2e72633c90160a799123f2971a96a970d3f2d9121f8a72633c913a3348c9e32688726ca90166448786a928f920c783220caa9ea09d826295b853a2c0909e34780ca46991ae30a90ee4678f5a8e18fca5f0596f3fa878665b93d2534967a98f8f6659cab1e598a3165968cd6661cb265a4596f64499861e187e298f913a65b83ca688d49eab5a53a8bcaa19669e5ae4e859870f293ed65bc3ca50444c39ca84c1652ccf29655913a2e80a95d0eb2e6df5113166a0b542ec0364444a6f5a08a6e64443630d890b9459c8ee4594e1f021a4c90d8c2e2345836232583a61a981d63578f2e38750ff8aa82612b2cc5233348eb62494a511ec8ea78087caac682e22b290fe5d0847a0cc808e8f38509644c41a35f522b1e1a6b11ddd22a1dd4ac3793899e2b058e38d49e51492c90e4925893504949e6cc9435492cad6492ab15449c20e9804a5b4498a59312c4923124e231208e21542c55e8a8418b159818915fc59a15f4ddfa3d8ddd4e6ea2e5424fb7133939929bcfb629b500b31b900960fc0e260f588f13699494a3cc1a4a3536b038837d1c1c8661c1423f08f9369387cb9a387588712a9a214cdc7ce65b457f15f933560fe7a66a646c712086c55d0c8ea66150bf9139741149c5e2149490712790bd10dc436241580b07c813e92f57ef96da59a168543f2c7943d5ecc3c257d57ab3aaa9915e4c2e2a85575f33da87d5c9c3de51b55d32c988f530fc59a30f540322595d14dec58a709501f2de97253a4ce920f6901d3a4ce92552522750481f252250ff45e9e728ce50e378ca0d62e8a0f107ac91a90141270b88c9604981e9407c3d65144fcb5a6a3965e84ebf5fe980a29798013a8c3da5344e930f793a12d4d58e0f494952c5d8a258c83ca51449a72ca8b2661749a30388add23fcc5e26948a33a286491efdafa6bd86d26c0415f26888a1038c0e23fc87be057a2e255240e323f8b1623faab22d487be3fc80e2346a3fe2d39886036a4a2066989a61b988e2b3988123fcb5205787be3fc80e234688fe52d4b5305787be3fc8b66aac9549057c3021ef8ff20388d1a3f998a662b8f5e2d4815e62088fea4ca22a6264b533fc87be3f998ae629830233a80e23a4a7a67de989a2d48d0262381d21ee97923af93793a4cff21ef8302038945223f97ed340c352340a28d) (ReplayFast.packedGroup 6 0x7b39ef21b69dd5172c95a82a456f172856e28648a722995ce5df88ae5db48a722a88a69cd48ab58588aa57f479b1e286822198f3e4629e661e64fcb3ab82610e4c392ac84f4f4bd9529334c352421813eadf4c8f3d7a31d1b8cf5e30c8fa20d388c64ed9242491910638b919ea2991921b8a541271ccf62dba97632380fe42789c52efccea038a6392eac0e291e4b6b231952e9114b2b474a6112b0c0e2a2c4aa733a80e247a4a3333a80e22da49372888a3230a487f0aea5fd21cc0d28a6481341986ad1cbcf7a357877e1de881aa404627189821a08c9d11189dda60929c0d118c6ea7bc41ab890a95d047e2425d340936f093f1011cff2024804621f90163fa9b2a04795168a291d221c813e984a4b23f2411f024887e04780463fca201047d7aa84e404702490160a7887e6ca81aa3fa8462047862601195168a2a3f6474813e888a61292a90b61cb9af62049856316981d204c7ba3d791669778c5a603472f56580d75468aa5011c87e02481aa25d88864059b2a3fa872e96883c24ac961259c8c5a3d795f6233995a5988ac2578839201182b2596a546035965d1cbc092405829e21f9b2a06a8fea565929656794d254c8c464ed881249092463858e2e43da8a6415958654780460aca612981a899189d0160a78fea118811ea65a89e9c988729638cd233ca53a5469a120f09e0a5984463047809206a9a3604aaa8246da9a2acf8f123c385069f580c6059909d047cff202481aa047846221f90163d3995a25d8fea8aa90fe020862641044633fc811e02481aa21f90163d3a7da65689763faa2aa43f8082189a58e546872e11897b1189d01621f82aa18942830ba933a1db411f0a0887e04790ea880487321c913d0a0c09206a82823fa887e405897604789367b1a2aa5e28b29047c09221f9b2a06a897640588e279c811d24dc09268a81aa21f897624da72633c8baa5c6a63253c83c223395b12eacf4a96394da1bfa3160f0a5751bfdfca82a8486126849e7cc9bba5d1a1a90a0c87e02481aa3fa89760a0901646d82ba6caa4b224d923a4a6428302481aa25d88863fa86fe3e488da0ba8baa40591b60ae9b2a8aa829e43f826e6fc83262c08b563c38c9a32787660a0868e1de8f5a42d992222d8c462ef91652eac2ea02481aa25d88da2218fea1bf8f922e78c32335901646d9b2a0a790fe8aa9bf20c9826e3268c9e2c08f0e212a48e0a091aa1a38e2e1de8baa3d692f22efa93d4bccb9e42d529b02481aa405aa4a46d82aa6ca9a2aa7a853a8ce82763c484a25c3523b02481aa25d8fea24d9016a9291b60aa9b2a68aa9ea0a7853a8ce82762c08f1292384a246a8e2e9798f3e5c6513f06a9eb942dd8fa64aa42a637411f92c91d2984952a43f9c3a8aa811e91d504356399366058c5a6134b2b2ca90fd189c09206a8976acf86260984eaf0769cad2cae51669585563998d4a95485cd189db2aa7a853218886266b4a33927ad5de58388c259d48f73188d3e9919e56ad948cf3359e090bfc6ce81b40933fc8092233a28a0bf967123ad83660b92f261048cf23382fe64b48cf6a482ff024a28a21f81aa65689ea87c8fea25da29e22182fea9188ce22d88ea0f2965a59e95e2574961123ad41251f94a651a88f650d42ff65b82fd233c87e06a89ea25d8886024a29e3faa28a87c8c4665682eaa918c6e22d833a0a788ce0f2965a59e96122c9a7a1233c8ea41088cd23dcb1e23d49eb024a28a644887e02481aaaa3aa4627a48cf525a8a652340933fc80911dac8ce7aa40930248cf221f91ea2ca966a1da8b2a93c476b2ca876a5634b2b65b876a66940933fa876a21f81aa25d88860248eae2388b2a3f2d13e83e4b2b2ca88b694e82fe78293d93abc87e1da8fea06a89763ab88de539409384e8eaa72c837e6ca88d68f8809289d4eaf24dab1e3aba1f25994eaf963951a3ab83ca8c58fca57d94b25984eaf4e883c24f4479f6a6a3151dac79e3ab90b63fa876a64b913f605991a61399368e6a2ee462476b06a887eaa390b627a8976221876a2cac8b644e993a527985660798f63d9a8d527ae13a3aa9cb26caa27623585ce9daa34d1dacc4642d8f4a06a887e25d8886aa394760fda53a27a876a60897da6038fa2335923aa35913ea9898011daea8e06a887e42d8f4a51d83f627a876a8fd929a0b888b6ac4916653388f62c98b2a62e54cf64aa96663e5167611983a36598311dac7963119a861da967a8c59c467e649eb3119272ab594a650889ea45998928bba8c142dc87ea2c4eaf1e7887e06a89763ab88ee43aa20242d94ce27a83ca59c54cf22d89ea3d283ca8c594ce57d4eaf21f81aa25d879eaa38eae42d8f4a3fa8936928aa8a51d89c23528556a9c54cf3d8879653350b7a2a987242da65e99689a927ad436523949e4f489ea5084eaf33da13aa1aa9ea33185563998eae77e479f06aab1e98fa7ea1e78fea88088b654883ca57d967259e965a8c587966615523523949e508947e96a8d960a7a4de51a479f))) (q (q (ReplayFast.packedGroup 6 0xaa8ead04fc02e120804637c86724ce900a7ca802a28681169ceab22357882e04f86a633f533b00b848200aa74295a801e00c8036abb4df300b80461209f2a1228df231ba84a318802a286933a15d8dae2718eb14cec4827ca848a31ba84a3188f4a57a855205982624cdc3265d24df301184827ca848a66d802a2868f924cd8df22db8f0a61c85763d295ea33f4df300ba84a0118a1a09b827606f8116abb85522e682de15d8dae37c533701184827ca802aa12854a4ca8dae391882ea2a813d4cac04615d8a194c9c96a0118a1a96d85a23998f0e66e91e51e3c78e1ed97e5304cd6a35380463ac40c300b8c1a30480c20dba2ae0145323500979658d531f9d795a93dfcf7e53b96d14c6c24a65c53174c599d26a786d669853174c596fa67f53171ae86ee6a053134de9e054b9d2e666049f363189f24b7530f038a245085c21676553034bf9c5671d86c271652ff4bf9d221b59ce94bfc6ba1bb9d014bcc02e5b652e715999c54a5da325cc8bf21ae86be4a549f31bc86da27c52df6548ad14acd68a18e52af396a0414aad2aa80e86ba80a52ab1bb86d680552a704aa9a23c285094a6d98a66f858a6865297774856670852934d2927215a85824a2526749997ae1fd8ba25f2526715a85824ad457f49992721af857e781527364f9ca5499d75a15a85821af9cc546dd1b64d2523b4d291921af9179453d14e48ea10e1b6a1b148ed14e1bc86be85451b746486c283c9d6a159a065464e08273e8566809517b5d69e19453de9279286c2798513f7d3957a162a0c9228da3e820858a73e43ab21d80460d4a6728a2870a0ea837a228444f01195ea44f96be113a37e377c04657aa28a286840a5afa2fa0388d561bb8702459a9020dd837a4538d6a3cc8b2e0ae8bc615494aa0598262377826d459e5faa10514f01195ea8be8e5a286a9020dd837a35a8f32333855254a87ca169e74e667444f00b804600a8a1a1f1844e94aa5622aea62616988420a380824cda642a46952a0bc45a79dfa2ce35586ee1c0914e1699c31355cd561699a0d453c6ee1c09e6144fc046239a40d43fcc9a32c838143dd76a5ce99810a5c0465af95ea28682960a3869a8b28f529a086f235ecd7a77550eb3d297493d3d9de6788ccd35ec0462868d7377d859aa104d6f670931e65f4d67359858a169a0f21b5a081359cd5671c86d61639cc5355dd6a1639ce533fd1f24c699ca5b79d221b59c592e2df067d886c27c849fb45cab3295249f399da06d25fda2e68c487b7dc859a71e47f78019cb51fbd0be8069ef10eae2fa37baa560ea464f00b91d245ea889180c5c2286402b00a87224c4402b43a9292180802a4c0887a286886225f8d7a35c8d6635583ce0f792ae49a89fa901906676f951622192e64b793461e28f66193402b25f8b8a18087221fb888225f8d6e4ab802a0a782ba4d387f64cfa42a4c98f923d347f70ff83f63aa85c100ac6021c8888225f8d7a0fd802a355840227c934e0f7926a6d28f924cf87f64c9928290a898e1b687027c049f333c8f99180c97e33f86020a7897e34687220fd8402997936e4b88ff627c92e61f7a5aa0ae934d43ac3da25f4f4f0f7926935bc3ce25f4d530b882ba3baa83aa554cff0f392ad2e2c3da4a449fb0ff84020da937527ccf760fe840224682fa1e04983219944525fd35e03889670ff83f66ca89811c8c0462868d7a0ff83f60fe8d56100897e259972268c89fa1c886d63d1a44e7e8496725f89f225983f627c804628683fe00a840221d9a325d486821e592fd27ec3fe0fd83fa100972268c87227a69e961599c4925fc9f225f89660118a1a35e83fe0fd802a35584023d191f268c9a265d4497f4b989f2038ab1a1f2a28a25f935d27cc3fe0fd8987011898396d8a1925fd2920f092ad192c046152864a65a8d5a033847d22be2faa8a8f4e151476b3d98769202c02e0ffa54d171c1662fc451399985610d2c02e0388baa0df82b689d42d721e8a1904fc02e01189c65e3404f141a9de13e404b00b9a3604a82aa0ada82100fe39a490910622e8046286886a1a0803e202834a1448b8900fc86a454402f012803e0b5897e6cda7b200b914e4c3404b33f803e0b5813e25f9b369eaa7b2301a8c627e403f4c8802f0b5a7aa25f9b364a58c0604f802e013804a00f83d649ca8c60f0a8150b5c8ae04f85c62d382d5171c98204f88ae2d39a163b980e233a9b9a171498322b80e2354813e2618d6e26089f23ac8b4e67c856127cc9f222bc8ae4c588ae4d990ea43f90f65cf50ff0f7927143dc13e00b804e012803e07580faa0550eb4d9926604f973e0759ddd22bc8ae4d950b73e0a0f122bd3524dc804604f8d6e3548cfe3ac934222b8b4a365932922bc04604f898626099f222b4cff04f897e2618b3e33d8aa927ec9fa42d80fa33f50b79dd92a927ed35627e92a5421d086256895e859508782f89568284c43310a651415c9fe6f65017238a62d22bc046286802e354a35615d456315885c628648ab) (ReplayFast.packedGroup 6 0x67a53db156a67d4eede6a28653b7156a5714dec55a999537715697d13a2c55a3a24aa31568aa14dcc55a8c0536f156a2f9251c55a2515367156a22516ec5ba28644171058a194d7c55a8d5516f156916d16dc5b628645b316c8a1916bc5ae286453714d8a1914fc53e286453314c8a19027c55a027442b1568429151c55a1514e9f3a78a193aaceaa2864eb31568eb1154c55a154454f156854d173c5ce286441b1068a193a9cea628645bf16f8a190d1c55a0d14883156888114bc52e286453b14e8a194d5d3ae0d253532b18639170c7d609884ea170513f29a805130fd57a30f913d4add6aa0f294392f2cc3a1e649978399e2e1c09ee11f4cb0e7aa8bea54147c713b84ea135855a1f480aa1f1a2422518b9e25b92b62658cf247a855a2f293524d597b297d53571a09e7e54c535315698161a082da582499781ca1168469b967eaa12226585e670b912d4adc7d24ad80a94d1c59675752b71568bca21a8cf247aa5d1438d34643885921659d4a75a8ba271050e343885aa4ad4c1f2ff8c2230793fd4aad2aa7ab9eca1b09eb1437c0467e588ee437534f14aa3a14d1de2a70d859a79ba1ca2e8a1e53d4c0425e1451393385112dac34e2da410700a8f51035c116035810500bc02e53a439300b83912cac02e2ca49ab00b89a929bc02e29b534300b9de14cfc02e993436300b83614cec02e5e4412700b81254c9c02e77652a700ba34948bc02e927510b00ba475226c02e226510700baaed1dcc02e1dc502300b9021433c02e4fd50b700b968142bc02e981509f00ba40141cc02eaa9506300bab25410c02e908500b00bab213f1c02ea334f9f00ba9c1058c02e0584f5f00ba9cd3d4c02ea974df300ba68d377c02e42b4d7f00ba60935ec02e8fe4d5700ba8a1347c02ea214cfb00ba8890bcc02e0bc436f00b836d2f0c02e9844a8300ba3b5295c02e29549c700b9bed23ec02e92c48cf00b922d205c02e8ce444f00b909d0e7c02e23e42cf00ba2e90a8c02e659429700ba275081c02e8a041bf00b8d7d014c02e0144107a6581061c58ff20129041041c2063fca996605984e8a2966a231a996613a28a59a834e012958e0b387ba8fba976041819a036991a0e782a241c9062a3b40d700b81160818f5e01281be33da9960d4a28a0e0a22200aaa5e035951e233980d035c04a57e80d63d788ce62a41bf0458296081804a0118a1aa65844e06f881625a93ba5c848bf00b802a3d28bc2a7648171138046890a95e152c04600a9172555a66506fc046a65a2fa06fa59a93541bf33da996113854a06fa3ed152c04615190de74f444fa658046286a13a0d697ee0b6c37ea42a4ad0a5c1160818f5e233a5bea6587ba0f0961231697b2041c02e00a810601280462868b6e8fba97602ca3fa8faa3ca0ac9c3a20287c65d442073fc804a64d959e968802e012959e4dd8ff264daa5e8a2992a94e88cd045d8fa3fc98ee08181163fc98ee0818f5e8a288ce6bd994a63942070129575045c3c2596404f0b68205012c04e1f48049013c04e00a802e938844d013cff2045804e3e497125bf96e65c38d965c6404f00b8c620118a1a00a9f160e4a8aa9a29e0e18c916e15d404b01288160a5404b00b804a03f80320a5802a92c82b60aa8d1e0458046286aaee0988546031804e3e2854a15d404b00b829600aa4b20ad82aa3478116011804a27e92a61528eae9ef454b01189fa2a08046286896a3fa88be5c8404b00b829600a909e0ad8d1e0118a1a012854aacf816615d8cfa2a8454b0a582ba0aa8d1e0118a1a3e285761528d4a35a86ae3d48cfd012c29600a89c63e480e20ae829e045804a5c496fe5b9a42a5c349c700b829600a82ba113cf92271429700b837e549802aac8833203fa4320119a367caa4da34781163d2974a5c68d565af82969f890ce5d280462868dde35e84a61bca6810a5c0462868042151a59a11382961294d570118a1a5d485761fb86ee37c86f23e09df1347c8760df8876205ea4a25d80464c9a54a8899f2a1588816acf4cfb00b8d4e351812a92d82aaa408d1e3faa4e633ea906acf85620dea2b1347c02e92d82aa04a8046013ab3ea08a5c9322e0ea42da0a122dc04688f481705991e511ee0ea82e85aa737413f1858475045c13e1f284820119f2aa918f4a28681163c3847a19ccd569a0447b00b804604f87ca1209f2a4c9a29e28686720458f0e15d99e60a0861a1438b02218aa46322802a2718fea11ea3164c3881622d839a1ed9d8275b858e76b48b71ed96a1205c8b6615993a0d38fa22318816442910605392423f18d1d045c13e1f284820119f2a4c9a29e0a0aa463d28fea11e8a1a09d826e0458f9e5d487ee5c8a3161ed9856231993937cd78e324498725c848904fc482011813e261aa4a8c1498704f86720118a1a1b29f3d1ace57a607467312080467ca867104fc87604f8972120804626186b214449870118a1a16880463c3898666ea59919cd32625d413f37c848268a802a04f833209882b6)) (q (ReplayFast.packedGroup 6 0x4df9e820e04b072698b0a2c981ae52249a706b8aca0388b0e64189121cf8a66038a30a59a49131cf8a6606b8ef22c085b603889a62c18b222c3964262f82d62d881f260b98d2190a4a2244955a31697f12c1c1ae1cf80e252589a72998b262c28b1e51793c207ca4a20f693911cfc1ae03880461cf89a650b8b2650f49a71cf804603881ae269944a2c3988a8c29ffe58a49a70118b26514473f01180e206b8eaa61e94422698b1a61da30a0f2961d06bc73e29981ae2c080e23bb473f06b80e201198a106bd01e2c78b0a2c081ae0388046408873e5ef8b060f08f9254f473f588873e586502306b8a660f6826e09d81da58f812e530501f2c081ae0118eaa407961e0f694be3e4826e58e81da2c49651407ceaa0118a666204f970b3a9ed3c2d47e06b96593bbc1ae59a4ed303895b629996cd39fc2764f74e6f03893ca29994491e7c79e4c34e6b20995a937fc82e11f4d036c59b39334e9aa61e4c934dd83811d9c76629c97692b2c0e25254a7703897b929acf3aa2a930d0abc2ae0144a670f383c60389496a8780e264b4a3700a85b6a6e90b526cc63215449870b08b8e33e910a032922d22bcd0209847c33cea8aa1e7464f3cea8aa8c5464b2438fd62b245ff0899c1a0849cd9177e81e2ad436b5eba0f21609ce5075dff6464858273141c72db81c609b41d336e8f15071ccf607481c634f9579071c1d207180260758b6e4dc8aad075cdc610a8ea9071c1d206e81c62db83f6014809655e937a2ab41d31778b6e0748f1613ca975074c5de06a81d23b480465978ff5074c5de06a84160fd8b6e0da81d20758eee06e90423f7a2310dac1ba0718e6e39a8369177ceaa2dba1d289b441f3bc8fe10dacd1692183f601480962aa417736389fe376a9a5046cd8e2829885026c8760d4a6b68a281060128d16011809a22b811a474857659e847e011857625c8f0613f85fd046c02a023896a2a0409b041804621da28a0d4a6b6192817632591d200a83821708052407802e0da89b259e847e107809a04685de17fc046261896a3fa9a41177c10601188768a283529ad864a05d8c96474802a0e085c2014901e00b836a26c967a11f841e026811a324441f011937a02180aa09d8f0a141436b041804621da28a0d4a6b6192817632591d200a838217080520da8ca2959802e15d808609d95f21078d4a3568e7e027847e3bf8f95107c04621da28a0d4a6b6192810605d8c96474802a0e085c21078051170c1ba687441f01188768a283529ad864a041857602185c210791d2351847e36ea29605d804a00b95fa3fa934a12895725c687c225a926617f45c301188768a283529ad864a04185760da81760e08ca2327804a00b91d200a80e234581be4d7809e38d901e021902202a8c723fa934a141a62244a83a217094fe5d9977664e8c5a54045c327c86090dac8768a283529ad864a041804600b91d23538d5e470847e15d935e027808602aa7d105dc9461a991c215d402f00a802e0d4a68a33c8106474951634583960e0864e33e8c060be83a228d85c24bd882205d836a334888105dc02a00b8cf20d4838219383a24748cfa0e5951604194e29a28c060be8a36170817634592f601185323f59325170cb7a00a8cfa0548cf208391b229d8a66011826270e84823c385c2180a6c613c92624e685de37f8a6a7fe9cca82880128254a6b19b90c2431904a3ff8a6937fdda276b9c0e0049d7929ac1b200080ae4729c85299c11e24d857528dc02a00b8cf20d4838219383a209b49376d68eb10dad2f605d882254641070d491d200a8d162db8cf68fa836a0418cfa06e8a6a05d92f620d9a090dac3528fa802a4188b6e5458d1654aa3ee09d81d20208a820b190422e6836a2aba4d628d8a663c58fde3bb8d4637f893626f436b0d4a3ea00a90622db82760208a82978a3ee074952a3aa914625a88820da96a30388ff54d4d4d2286c3da58c455b1569351170c5c2286451315685114d8c55a4d8524b156924922bc55a22b51c315691c14acc55a4ac42db15682d927ec55a27e568b15697ed321cc8628641ab15681a9047c55a0475687a7d8a194d6d35a2864a6f29b8a19011c04628656836388a1959ec55a5e34777156877559dd7aa286566f1569751313c55a31353274c98a194a9c55a4a94be32f88a1948dc55a48d565f60f8a19451c55a45156371569685585c55a67b560b15699f157fc55a5af480f156880d57ac55aa7755df1569755436c55a43655d3156a39d573c55a5a25187156918556ac55a57a48cb15688c92ecc55a2ec559f156ab0537bc55a37b4de31568de1564c55a9664fb31568fb142dd0b62864f8b1568f89561c55a8d1557b7938a19555c55aad2552f1569e0d548c55a8b743e315683e1479c55a479551f156a41d546c55aa8a5507a988a192b1c55a2b154f38aa8a1941bc55a41b54efa528a1953ac55a56454e79418a19536e94628654cf9768a1952cc55a8ad5447156a90950ee72628653ff156a8614fdc55a) (ReplayFast.packedGroup 6 0x866a3423bd830e86948ab84f9cf684d845281f40cf00a80ce02e850a37f868a4408f2242d45db4be83ee3c1881200585b600a80461768daa22a80d2033845e42d8f2230a8dff2ee8f4922ac04616d80160fb8f0636a92fa22a8c02309875698848ab0fb8ea600588aa37f841f1d1a4f610748ab01180160fb8e7e22a87460b5892539fce9e0b58f2522ac04616d80160fb8f0636a92fa204802a22aa23299c976a0be816a11f8cfa3578f4122ac04616d80163c188123aa900e39f82d622a4e7f8319d3a87b845242b4dab3458d1232b8cb29d2885e60a9ab1176c016176882e11d45db3a98f4602e80c63aa900e0058d5e11c87463c38eaa00585b609a8daa17696ba39f4dab292a0de737a0d24b09b8934bc6660ca87e90fbcf060fb451f3d2804641288110fbd0ce2048eaa16d83ee81f9cde80286d61aea0ee827900e8348daa2a2851e16e848701184850fbd0ce2048eaa16e80460fb9fae72486d61ae9fea7f0900e7f58452121c482ad6848d0fbd0ce2048ea63aa85b612183ee09284523d385d619b90ca430a2fe8d08d2d3d3e0221b58f4d114c24a2a284520f943ef12188123aa85b673d9cba1b59d664039d460fb907e4d38ef275850cf3c190ce3c39d51433ce82433a85a83750cf4338f0e7f750cf16d848642bcf0e3bca0569b5a209264c9fe363899135fd40a5b3481335f88128cb8f493f0cef291a8ff535fcf0e01180e235f8ff51efc7be08a8fc217fc2320879ad908ac22a17f47bf1ef8eef70682569984edf47293a935fc8123d2906a01182d63aa801600aa2ca35f89aaa55a7ae3bc91f535fc0462048f4a8b2835a3318cf2005802a0388ade09d826e35fa70202c8edeadd8aee2ff9b45312c0e23448ff5204c2d600a804616e96a259f90b63a98e9e0b390ce5d286d23aa8016038a5663f88f0e28b8f060968c4a204874638489d627390ae19587ce31d80fa28696323bb9589195c0e27de8a6649895b619595d9498ca6649895ae19595d5498cb1e2c2963d42bc0462698e6d312c5ba1b480465a8802a3a98f0e28b825a433967e42d974a16d80e2325ab460d487de1f683820b88c4a328a83a8ec9496269c9a62c78b0a517481324888062044eef0f68eee5538b1255a4eef2c78b0a5544c4b3c394ce09b81ba42b48ab2299322500888e29995e51b4c8aa1b49e221b59e351b4c6d269148133bb8c491aad27a78088121aa52531ce91ed48bc0c698851cb29993e1408e8764c383deab54d2f34ba6c91d4c7461d4a5593b3c0462684b1b13f848a4084b0f3969315271c2b6113aada42748f33c8906920acf2ea4046eb09d8add005ceaa005463f88387027a144536c2800510ce6aaa99864106bc82a23c40173bc801610c85b606b873a1cd863906bc4321148f2a00589c606b85d216d85ba01187da1f784821ba881a18f8fbe3c38bda3c1901ea68879e8398a372c69d591bac04610c84523cb8f320388fe23fd463f2068929114c01610c8ea616d802a01190b649e8ece28d84521f6401710c8ea68df843206b85ba3c38ef2190828e00586ae887881a28d401700585b63bc85ba06b8f0e19084320119a5a0b5863d190c64277b9f621bc9f21190c6427a386ee79746431ba8702868463f9cf802a0a380820148f322e5a2225da816a190875a18f40173c1843219f81ae16e80e2011850a3c380163fd8ef23c384323a989c606b85b616e80463ef901e8df8b0e12c90212f6ccf21a8a2220098bd910ccf0e10c5193020a78270e486f020a2f60c8a78110cc1ae16d8f0610c91924a8922e472907e4238ef28d0a32221b9e168999e8948be07a1b49e2d21bc6d2807815a21b51cb218928649493b9464c5ba06b8f0616d80e20118ef24078fbe3fd443310c8f4a0ae89c616d85ba00a80e20118ade5338d5609b512b0909971412c2ba1fa443310c8b0703880463fd446709b8add10cc5ba06b85d216d802a0118fbe3b8967e42d8f0610c901e2c1848212f84661f6501f71a9ebe7b89f5a7d7815a1494b074078b1a2c1a0e5407dd5a1b59cf12c6c06e090866e432a2fe88692862c6443347c92aa2e292fe407815a01b824210c866d407c4ae12da199404d01258c94d20f6901d408d5be29996d5286ca1a407c0e259a50130388a6655283c26284ed33b495be299a75d3d3e04e9bda0613c2cf761e04eef3bb9f521b69efd3bbc7021b4a131312de4277986d679e49c727180e20118ef23fd891ead18ad69624b632d8870277f9c3e3129e85271c1ae16e80462714a2f28b9f627c186da77b4b63756a20e3129fe528bca2e85186d27a34b1b369a20d271c02a0388ff62478ee2ad18f0eaba89c61f7939a3d2a1067c886d68684b0f7b8a0e61bba0992b3d6f65b8970a2b397052c1c6d681e4a2f1b58702791473f3338f4e69b86d66ae41af03881ae1cf8eaa63b473f1cf83de06b873e2998b023aa8f09269ceaa244d4722c4945906bc73e29981ae3bc8b0200a89122698b262c18a2e93a901207b8ca233183da)))) (q (q (q (ReplayFast.packedGroup 6 0x7148f0e7b88f067b98ef27bb81760618ea600580e201188f23fda4f61078fe105dded247c900e7b780722a281761ed8be5061cf0616e81860828489061c07e06185ba71b9ee609085b67b099723bc9f65082c5ba1218811061c20a38588123a98e9e00585ba00a80e2011824a0f9831e0c887ce1238f0e3bc84e23fd82ce3c2ab460618fd6117967e0dd837a0aa82b678f8ae638490b50f9c2d6011820a03883e60fbe3d23fd43e720480460f9824a16e8e161fa8502544820a00580e20fb874e24b8d123c38fd62b7976a0de837600a80e204c810209b816a33ea70231c8ae630a43ef0388f0a3fd43e73858046092820a3a9802a0388c22309874a3fd8ef238482a23f8424b0828e1601f85b616e80e2011848a13f825609282ea3df424b204802a1de872e3db90b5082ce1601f881216d85ba038804608284fe0928f4a09582ba69342570119eb27b49c5a3bc8ff60569f2e3ef8525092c0e201185ba2048e1608284fe01f8ea63aa8e9e00a91f23c38ef23fd8b8a0b3967e42d8e1227789d6273a2360929a4e7c78992716424b0d080820508eaa005802a01188fa195420b1f687de0c8850101fc5ba01183ee385824a0f9825614087da01f802a038804611985ba0fb8e160f9825614080e2011848e005820a3de84422758ff68f4845f3b782025ae44433bc8e11095c24a20480160388046110831e0ca8256117846e9c384761d58746383972a9c68ff5117c2560928812110832a0c7807e00a80d2117875611a972a3cd90b5117c0461f6425701f802a0388046095845e11942570928812110831e1f3801611f8e0a0ca8e0e5ca84820f9820a01f83ee3858eaa16e802a03880460b583760de82ba0aa82b6417aa963c38ff63448f72988aad22488cb64cf873e11c8a0e12482565724493269946111cd94265884526554443082824a03880461d487dd0f9c20a092881202083222b6824a2048322020820a0fb85b612484b60f986d63bc8472379844273f9ca6395950a3a589e69199c09110cde612d8d9201192868cc907e424852a46687de389871627984429199d9911cdfb27dd847272043e70fb84920928812082807e3a98eaa16d8ef20f99f827279ff211cc15a11c92850f9c4b60c88082364804614783e69b29d4e730a2362799509147cde641f909214a919a2668e2627987de91987161109dcd124c07e0fb8d9216d8ef214786d68049ce683d84927e8451f3649f868219cc67fd8493124934e41fa6c9138c5b616e8046ad694cd082c0e20118ff616e881216d94ce3c3826e02c824a0c88ef201f83ee3858ea63aa801600a804659f90b61fa87de91ba5c68f48bfe275a236990952a082424b01f83ee36485b616e91f24bf92aa12d806e9b2815a423a322477807e00a80e2011824a375846742d967e3fd424b20485ba0fb8e16092850a02084fe01f91f24bf8d9212da6ca424919a38989e6406831a0c985ba4c5802a03880466968ff61a2967e42d424b16e80160fb807e47c92fe16d92aa0568d9212da6ca41fa3420c390924668eaa00a80e20118d7e3c38ef23fd967e42d8dd6389824a884a1421b0a19d092c24a2c793e501fcef201f88f220492fa0fb8e163a9801616e80e2011882e41aa4f63d28ff62ee8d1247d8466107850aa9e84be3f084c304ca50d107cd123d28bba20b92fa107aa9e11f831e1a444bf344802a02eaa761d98cf911cd2c60c3446711d847237f8872033413b3c38ef27f89c9a1149fd901fc0e20118ff63448f4a20482ba3bc8f0e2048f4a2ee8b9e16e83ee385846613f85b63aa900e04e844623c92fa005804601f8f7e12ec44636484ae1b784ba861a1926e99e2680b44bb28289fe6ea44af7ef9f8a7ee8452721407f385804612b9a4e12e89e61b7807e7ee44bb70ea69a48f44af307877a290a699119c3ee20488f24be8e163a985ba00a80e20118dfe14785020c8a4f63d287de12b971e3c38fc25da8cfa05a846512bc0461f780163458c1a34487820b5892d111cd9247591da14a90820f9a6ca88684ae7239cb60008de611144af0f9a6ca73541874128f4904ec8f22048eaa40392fa0fb8e1600585b616e804612084b612484ae7e4848a12388027dc9c7e37f8322020815a1f5971e21b813a12f820e06144af12d848201184ae37f86661308cae32c8746217982a69444af1208bee9b043ef204801616d85ba01183ee3c184e212085da4be88aa2fb84ba6eb84ae6e24bef20ba72d22acdaa37f8665176c48222a85da1b5a10a69d9a7234b45db1209abe83b8bee6b084b21999bfa0c987e9138c3ee3c1801616d85da22a8da61b5a06283b9d6686a8f228838ef68859972178823a5a684e26fe4f233c185da36986d6759a0ee16da06209299723bca215369c5da3c185b68539cf681fa022369806e056a21a41fa3420c38ef285248ab1ae86ee85345db3c188123aa85b640385da39f86ba73da13681fa02222a815a0f98ef641fa2da8524e7f827a18a745a0320f9815a114907e) (ReplayFast.packedGroup 6 0x4fd83e23288caa8eca8322bb839e39184ee68183424e643e314b8ee62d38f164fd816607682a618880e20f89b524b2830e0fac0e2023809699290e22d1948e639986a05f83e62c898c90f9dd561659cd90f8cee62d39161074cdc6074430f4d7a26e07442a70ff8f563398b3a2988c0a2758dc62aa92a6025877108ec0a62a68265089db1a1599acd05ec4420898009006c17a00687868a593764b28f4a0a9823a11b923a54b854a6cd830d0cfc3823c3a2d10c3c0e28cb99110a9e2964dd8f4a9df8bfa33c9b36373a4f618c92caa88817a00687869f28bb248e952e0a988820d7a2c90a9c78648e80e28a2854a644417b05e94ea008927e00687868a583e23d28632154854e2079be211b823b6cd939905ece82006937637392ca15f401b05e8019075cd86946401ba2d8f2a006417b0c388820f8846a135845a53a80228a5937649f881e11784721f7401b0c383e211a84ee135843212094ea02180568a5823a0a981d6801801a160887a3668a928029b66379aa06282833d006c4328a582a6801897a0fc83e211a84ee135848253a8086015937645ea00e6e39f9e83a827e0568a0a0298de636383e6006817a1a183ea1468d4108ec4261668566107823a6dc44271219cbe6bb9d4a7259d5e1758a0a3638de6109448715a887a1fd9cba6b5a6de3ec811911ccc02a75430f0f8846a0c393768b280a911ac46a10c934a11bd4ea008887626c446b10c934a0388ff653a8022373863215388820fd82cea0f446766696f26a5445f9df8f49116c30e9a28f49111cff6a0f8881110c22699a4433373843233d86323ac4433324830f8a58caa331830ea2d91c23c38aa90c3c30e18c916e25c9349107c566801a05e7df811a6dc43e70f8848253a80868a582a66e3a0d67e7a0ea029a4123638a0a05e433b3328cb232f8caa20c93d90c3c35e22042a753a80866b6937670a805600883e28a59cd625e9ce2366a8b635a8f1a3ca9cc60fc86be09f9cca13b84d67379c7e0a980a637985d21539ca2394851689e42fb13a96350a9d2568a59ada9b79cd509ec27a188861a1db427b3148e765da42574ed826d082ce223df41771e1897d05cc1721bb86ba6a2417368086c267340cf6a886d6675407f4b8801647c8172033807e3c39f2105cd2e22fc801501fd1f24b880164c5974a05c80ce675817601f888105dd2e200591f20339f321718b0218980e221d826e43794961f09911033c58a4bf407f20d9769005c2d6005807e3a98e9e00a8ef22c182ce0338fe104ec2fa870401701f804605d87361f6807e05d873676385ba3aa881aaa6802649e8f2a0118bda92080762c18f0e09e801624881863ef8f0616d84821408ef2aa78302928813604aaa922af820a04e82a60c3a876095aad50c3e0f680486067e842a792880e25e09226095c2460f78a6a739413b16e85b63c1807e2068b063ef8016061817649e8f2a1cd9d8e3aa8bdaaa6827a3c3802692080761208ef2aa78302140812a082825a16e85b63c1804601f881a005818605d927a3ca87363aa8bdaaa680269208482aa7850204a8922928aa922afaad64898ef2092813a1789f6d092df8217ba06904ec5e21758139082d01e265863e2d88d92886908a416820a3cf8a3688485e2816420b52382a60909c3d05dc01601f881a0618f0616e84fe05d41871d6a81105dc07e3c1801616e81861228175061c75a47b41772c18fd63bc804605d96d61eb878a061a46a5ab418729987ae56e41770118f0616e8b1a03885ba16d8f062c1825601f881a0118016061a7ae05d8fd63bc8f0e3aaa46a0d4a4a2763843206683820ce8332a0e8ca22ff80da90d8aee39f84ae2b384461b78b122c796ed061c1762c18fd63bc8f0e01f881a3c18eaa16d85ba03880463df82563b4a46a1a88036009a48239f84ae11184ba1b789e605141772c18f0e01fa6362068eaa00aa8aa33c8bda24681763178186ad5a5160528bd6a618cf9061e8aa16d85ba5338ecd05dcb0601f8eaa20680462f6891a1d7802a3a98e9e0b38d1239680161d8a2e6990a23628882768f0845d033cca63cca7b901fcf062c1804603885ba16d801601f818605d820a09288123a98ef20c392fa033882e41a8f4a93d847611f91f62ee8fc214284c212f430f03885ba16d807e08281762c18ef20958fbe00a92aa59f830e37590b5095c2567c9430f0f985e23958ec247fa35e0c3815a71586c271d43e77c386c27db424b3448d0e660995e66fa2a667e931a3c399e1082c18601f801616d85ba011824a0828d163448cae32ca74a217982a676424b05d818601f881216d85ba00a8b960b49512651997e42d823a3818dfa67d8d2a65c420b0618812005802a03880460828d2e3fd967e42d824a11687dd082cef23a9906a23c8186204801603880463fd841e47d417703880463fd820a16e8eaa204807e7148f0e7b88f067b98ef27bb817667199c2061802a011967e42d824a1f7845a1fa424b0c7832a1a2420b16e8eaa204807e)) (q (ReplayFast.packedGroup 6 0x12e8046116837e12ec04621d91c212e8dc645c801a4de935e555802602a86ae114c9f263192de114856682286be82a445327c845274844bb01191c212f87ee12e855e15c87024c4457321d804677486da1bc859e7ab455f12f84ba01191c221da90225c92a912ec04612e856615791c221d87ee1619a32a40a2c61ab86a677580268a286f215c966d161c04612e856619f897247c44bb157804616191c221d997e1aa837a0dda90239784ba25c93011aadc5201191c221d84be70890be1b686f268c859f2fca2c61a986aa15cc7ca8b28699157c046470887615c855e16784be2f78702739459f66385860de8376a408e5e68c84ba1b59ce5161d29a4b985721579991114c9f22b486be740440b1029e9e16785927b4440b7329d061619c59045c046045840a1be86d68479cee81c8452846411701181167b39efa1649c55045c3f21b38f1e7d19ed67ce9f367178dda09689fe01c8a8a949884e2f981163ae94a515ec57a48146c7503941e52894925218b4251e468b50d9a86613457bab192e105dc4ae035d32a25c8f0e3fa896a011868a2fc972209b827602c80d698d84be22f9295035c27609b80b2012887600a80e201187ee05d869a33ca7ba4708a7e35e80d60e0915e355857a0f089e91a6e3164c383c27bd4693a2ba42d1a2c68a1a48cf20ae8bce4a546931e78f4a1fb468b03899110c2c57a4e2868a1a483d60c293d65ad93b11a4d4d623094ad1a2c8c64e946871c885cd199de024cf8a55195cc624ce463f9da844d110c4424a793d1181ccea1818ba9189ccf684e860798e835a15145ff89f8429176c0820a545cf33d848d172cdc60238429171db8e16ec5aa6b645b73718eb116ce32a027802647142170859ce5168d4460df45838a28352011a59623890161c2877515fc1664514577012921d114c58a114455b3058c1d152cb9e8914527a9c84ad046c066046451f1f18045146c9fa00545172258981107cf32107450b4d885ad13fccf221f44e33138045130c57618044bf54b801512ed52200544b7479804512be5b616f44931d0a5a5123c2960e244031008f2a06f43633f188fa40e82e288c93421cd837e2068361122c02a48c44731e28705084d17e284917e4559176456898e3378a960848a5d11bc5a217341972ef8aa61228472065848e34684720708b7e3678b769f9924238b964a598a5d60a79369065d672117819611b448f34681c2584448b0658d1a11c939e070a685065c4723ef893a117aab28ffa2e23c48b4e3c38ac22a98196123815e24a8f4aab880e2346848a86f448f31a87ce00a9355065c0e22b0a916123878625590862578195123c0e22b0a9163ef893a123892a1f6a0ad123cc6aab88f4a03884863d280e23428d1a122a1de830a1ce6ab9a8e7f4849e5c681c280f448babf83c6070886650c4487172a16911cc45e11ca2e22a9a48a59644732a9845e596845e11bcd1a0ef889d11ac02a0d4aaf254a9109117cff211a845e28c945111aca3211a845e2a9a59d11ae50228c93a2117caa62d9aab208391263fca871110c20e110a535043c10e9178051116c562511a5b5110d29e9d5443355ea34e53b44273aa8aad069deea069441f2118fb90fac3ea739825a75643eb0918242839421f1899cca760821e826422b02c880905ec22a002817a10741d30388ceaa6381d10d0c3425f141d32d381d20a9c3ea2bb41d33428b4e07482a60598cea10994da17c442741b83463029609107c5fe6bf42a70a98bfe2d3a3b90a9cb4e2bc8ca20a98d250f8c416173434357981c263e42a72d38c6a8a48aa609b8d1a449a59e4e540e70399b5d074cb4e3b981d22be422b08a8eed074cb4e3b982a605981d20d0439f5b08b225b141d307482a60388f0616843433c58bbe56442a714b81f20a98342074861a1888ee697080463f9815e1208b4eaac939a1f784fa13fa0927c6a172989a16e1149d090a9c34214d8ee62d383fe0e783e23db8b4e0fa81d20a98ee62d38aee3308ca20ff83420e785360f88622074861a07b8166140841e11c87823cd82f26ba8f49107c0e21a6a512202439f275839d0f8d0b606f8e3e3c5439f38da46d0d0c1d218686223b983fe0d083e20e78b4e3a9889a01187ea2ae92ea1df43e303885cd0e7cb4eaac4343011852e3f981f205781d218686220768ee62d387da0a98f161b183420e7aab26939f1a7429ba285da1724c1a17d0e7eab205243432d3ab76319a55d0a9c0e23c185cd074c1663b98b4e03882a60d08f160fa8aee3288cc6074a76610b41d33b98b4e3f981ee076862218681f207482a605983423c58ff20e783ea2bb8ca22ce85360ffa93610584ee38d84f233b880a06f83e21a6876d0f8c15e0f8a4624e643e37429ba20f8a1710facbfe8ee43e34b0a16d0e7cb4e3b981660a983423c5861a18881da15693f649d81660d08cee203a57e33a81660d08b3a0fa93fd0d0d59216c42a72d38ee6074816614b85420a98eb214b8b4e3b981d203883fe3c58ff2) (ReplayFast.packedGroup 6 0x404456b15a9bb21299a3e16686bea10456b162858e74686ba228456768f86da35c44ab12a86f21afa08912ade361b09e21112d34a46d928a15a986649c42fb0be9d021af9d210bec6f21b69ce905fc4ee561407b159859a819807a7868aa2353a2968148da20388f8a57aa05e05f934aa1986c2809a902887881a8119066252887631da37aa1d417f8a5a0520be817e6dc407b8a5a05236886f21b6a03680982fa6dc817e56185b281787161ce807a7df912e37984aa14a844905fc48213b84d68179f7e2828de605f8e25121c166130444358ba3361f843ff35b90f50edc5b625c87de038a7ee2b78f4a0ac82c216d89721fa87de038802a3aba8823fd434b334961d0d0ccea0388d0a50e838a32f8cca088a27e0388cea0e289660a58b7ea6242ff221a71a201422316fa07611b41e7229932222394020d0416305886e61b0a071058c2fe823404faac8c6a33a80e22df845e3c48f0e2d38ac2088804e0ff91b24da82b63d2863e079a63a0e2834a332835a4eb93fe1a38f9e0c6816202e83b6110a0c28779dba7f4a33274d43b7121a0aa0ed9db1110c6b6255a08a0ed9d9d0ffc0e2aac8f0e15843b708b9451088c3f60ff856d013c45e038a3fe2b0a916aac8b4e3c38f123c08b7e2a98c6a3f98cea3428d1a088888611085d23d2863e173936a0aa950e6ff9b926f39c026f99bfa65d85961918dda256a86a27b8a0651495ee589822e6c4862e1fe9b623d6849e01383b5173c45e038a3fe2b0a916aac8f122df8f4a18f85ce191866228286aa83b46631aaa0d9191e3fe18ecfe661b819663745cf18f845e8ff8ac23d280e2a45aab23c48b7e3f9a0c2873a1de0938a0a514819651b4443088845e038a3fe2b0a916aac8b4e3c48b7e2a98fe6080a74a3d2863e173863a19184427659d76772824e04646470808645088ccea038a63a08846471109b1118ec2021109dc5088c6ce18f8ac23d2aab22df8aa63f985f64da82aa5438222697824e65d42232a98fe62348d0aaac8b4e8ff8b7e2a98fe60578c6a6a387ce17d863e2b08f4a3c080e20658222080863a8e9874261688921fc86625704223088864621988a51b3cac2aac8b7e0388f4a4da82aa543863e6f7a0ce86f86ab093895a514463f1178ac22a98fe6346a8768c5819663e9ea60709925173c0e21b241a7a9285cd030c0c20a1a2d5030cfae243a2d6030a67101ac06a0699bb60629b69069c06a1bc9c020629b7503adade6b386f26bc40df3528551024c1a6065809203a946e037956517dca5a9c4942916dc2ba3d240eb02494f603a93a1167d7022c896e9161d48a2c2a12d150e3f28d6410f0ff85423e540b7014810e02d8c6226f457b0f183de56d4573328aba9157c55e1e987ae1e296ad157c78e5b487965a943674ab88c90d3c03e4f542d3038803e526428b00f93f107ccee254789161f6417f28291da478913240baa0605fa3dd079c0e211b41df2199531054e3d22b7412732f80b60a5403f00f88765148aca0e3803e2b2802a218835e0b5815207793d2aab82e2901a4a2508a24e221881a208819a3d9878aa1594122589116448915a443814e7138fce5228eb691f8366113812651a8c425d7947d077c03e21d9451054c03e21d8a66514403f218815250d803e0d39152508403f05494224f49436077803e50d8c5a4e8403f00f8881077d43631693a201194368e6924e05388624548c8222e81522b2802a3ef82e2901a4a224985d207c81e6077844ea0e82d2521828a51942d30668aca489a6ae51a415350d81525148aca0b4948e30c84bb527a82e32342d305482d2aa884675148aca0e3c3da4e842d30548a5a4f48aca299944e311a4460f092464e3919ea2a922a8de41532b2a28a50d93d252786e20f0948ea9193a1045c1162e3a4a68a58cb63279685045c11605480860b494ea89b82fa119857a15c997a1bc99a10b4c1162798b962e68c9e1618b3200585ae0b494e61ab838e15784ba064cd9a2a48191161c11617d41532fd8c0a2938152390958515ec46666c86f26b145733a0859a11999aa1bc9a5d157d97a66886da66544bb66c9ac61b69a790e3dab666b86da69a41530fd8bf63028a4e2918dba3278cbe045838e00585ae3bf8e3246841170fd8cba32d8b8e2e68c0a3278bf602382c60458a4e2cd8f9d045cb9a2e3808e0b189e60fd8cbe32781360c8812e3e2a53e2ba89c20e2863e0118d8205481166ad99a29479ac5045cb8e408407f045897212e811621d80463998eb257f8dc6564936e47087fe01f93165d281721579769045c11612e8e6601191c23ac8dc636f857a25d411712e8e66011811602a8cf230489362fea63a2e38046567855f3fa8fb9045c37e01191c215ca90215784ba3998eb236f9a4a36b9eb63708d823bc8fea3c3811515cc96e0df804647085860d7855e12e8e663ac8dbe6928dae15c458747aa28a8dd45730e29bc62ea8f0e33c828e887a316543aabe1ce82764e0455f12e8e6616d804512fd3760df44bb))) (q (q (ReplayFast.packedGroup 6 0x4381923be8d123ef806e00580263928faaa1281ae12084de5d185ae197aa0288d818a7219ade74797de72a418b0628056828a1ae44aa035062e09680b912a86440573668a923a3a3260014013009817e59f807601b802a00481f206f4013009810e5d2817216b98c615a80164538efa37e8e3610b8d3e01585b22a4801206291bd07cc10e009974a16b8efa005817e3b18572a074193009967e344810e005802a2798f5e3908faa07c974a45385ae34f819107cc10e0098e8606bc0164c5860239e9769064d8c605c819216c407705f807609480e206b417f09496a101dc02609480765d18332009a8aa09480765d1808e10b84de4af817e3c483ea1ac878aa1d417fab9945101dd1f24c08242257945101bc0760de837636c8dba04380160948026038860205f93164c080ce47c824201b81f22b793a200f94521ea83da253949a76a891e19241f301b807636e810e00586020b58d4a3c48e3a38f827609b9c3a072aa7d01bc07636e810e005802a0aa806e3c4827609b8486205406f36ca8aa01d802636e817e47c9302090948e033931604380161808db636082d609480e23fdaad63c48efa1098e3e07c855e7cca1b286da1a201b97e107cc2aa0ad829e00a80e291c827a9b4844278f858505fc0760dd829e36c82520388e161e18ff63c48e3e1f687ea480a8aaa1e83a60fa948e39b858a58b407736d8db236e8d4a04380160b5825200980e25d28ff63c48efa38e8e3e1f6860205faa7e09b807505fe566372407701d8016180974a1faa8aa28b86d20b58556a9f86f692887be18f83a63b784b21aa410f009810e05f801a57a817215a859a3c1914d043cf0609480e2130810e36c948293d8f4a18c925a31288823fd8cf2a0f95d1043c4c20438026359867215986d1043c0260c2830e3598d6e0de837609480e22208ff63eb8d123be94b20438e3e07c430f0de8376094948236ca4f60ed9a5a52c430b0de837609480260388cfe5cd8db2520a4f6496844652c4253009804625c88763c182521308cfe5cd82fa4db8db2520a4f65da42533c1896a25c8046009974600695ea8a5914e05c8452061859a0eaa31212a8f1209d879e82a402741e8026011897221d8f06094850a0c1d36e0a4ce5a19c8292a408f325da83fe1bb85a50a4c66212986f235c9dd5094c0263c1896a21d8972011907a03884c236e974657395ea8a589464d783322aea28a4d292363c48efa3fa82764ac869a0c28609061ccf617740275a8818609488262068f123be8f0693ba802009830e13042532208185092cba2523407b5eb836a01e977906bc1524e6418741e8306a2a81861af81863c4907a0fa418706b83065a882d63be82923c48016061824a8da826e09da84a68e97461a9a902180a566372aa7d092c18606b83065a882d63be82923968d1209282523cb8a2668e42533968d121a986ae3dd8a2642e424b89c833268ea901061d07a0c1a8aa3c4a9a2ab596a200a8d1e0c18efa0b585d6061835291aaaf21a9824a35aaa7d061c0e23be82d65a8802a34785b60c185d60618e4206b907aa2a8f122488e6e09484e614285be31486426c192ee2bd858624442533be82d65a8802a34785b60c185d606181ae005824a094850a13e45d7aba945229993d1139d07a0c1a8aa523801619fa4a239b85d60a784e610184c1175c30606b801618097460cc424b3be82d65a8802a34785b6061907a0c1a8aa5238e4206b801619f8e160928e6e09484fa1018f86139c8621c3a58697942535d18486a47424b16d8186a2a948e221a46a88886a2514a4ba009aa92ab9a8522afa1960929e7506bd07a0c1a8aa0388efa3c482d65a8802a38587861ae87da06b86a688886a213b8e4213d84e63478d6a0099f1216d8426221862eabcaaea09daa92a9f8abe0949452ab5948e092946651e9282524424b2189226a03824a17885d67fc425309486bfa1d83de4c3462f0b5a222a2a83a61af825318b89960949b911afc27639b94525238a664f093c636593cd1aecefa0b596a21cd85b63e9a90295943a71938a66a1d43073be82d65a8802a0c187ea1f7873634785b50c1d07a5a882d60058f123be86ba0a486be0d4920288c83a61a9939a2478d6aa9fa32e130974609d865eab583064e846cf2a18a8a86346bf5a882d600580e23c48efa1ae8d12268826e09da5665d185b61808486188aa7e31da702314852203e950649d92f628694ca52e94be36594c51aec0e2888837616f920213097461ba45bf3968d120a383760dea25e333891631442930a4a1c216fa25e9c646b70a58381182c60a87da1fe812801275046ab71d9f6e7da9f5636697e1198c7024594647124a4d118fcd026c59b9e1c09b2118bc25a0939bf5173e2ba18045bf1d7a1c116dcfe29c68f6916ce19679686da840458f4538172166856b12a9a7d0bec56a5cc41730be8ad1033c172033458b1cca362a2940cf0339a6515bcfe627d804615b81ca8fb8c7603e9352880456f00a89f62f08046) (ReplayFast.packedGroup 6 0x4e640170418d1600a835233c802e8f4a32e0b0832e030803a88c83ae4bc8666301870a05a92f63e98fd2220801602f80123c584c201da8b605fa9e500ecfde00a81068cb8cf20b080c2220a3d200b80be00480da2f88039036c10633ca3d200b80be036803b00e8075036c1068cb802a33c82c203088820058b8e345832e0d4864a13084063f780123c58fd64bd8fda0a7a3d200b80be2188c5e261816a8a382ca01d80da9b187e63ce8712439840e05c8e92038813a5508316315989d04ec13a29d417303893a251483da0c58c56524413b1969ffa829860e7604107041890e02f90661088ad64e68ef20b593b64d241073d280be0d48106480939a408a0aa748824211941233d293a2ab5a77a523410722080163d28d1602f80120389516474a3d24e681ae06e813a88c8fda3f78f162de825e31c810639686a630a8d5e2784107004801688c8fde3c58b7a3f68fd627da3d247481065458d1600a819204880522e68c9630a837a31e89e1048c5ae08380163219a2a34f808e631856a453812205c419327d835234594ce5d28b0e0de864904ec1ba27da3d2474888200a8c260bb83a204e9042321821e09d8f020648fe1087ce1e020974906be28e09888ae04e837a5d285ae021a28e00a904211a85c290941933eb951e39da566005808e180418b276836d061cee69a540bf064802a00480e23fd8d1202fa4060b8a4a207aaaea8b58fd63f7819a220818a005818606b8c46094821e0f7948e54590623f198fe639ab3a632425360380160f79422928819a00a95164188fc63c58b0292391a64568ebd087cf621eb8f3e3359ea25a441af615801621881ae901888600a913a607878a0f7896252791225459062053990ea0198f506be40622188623c58b0264897c2607a48e1e286821c991a5061e406221802a0388a6a0618a76196992e60587ae90188865258f620d890623f18c2e3e3921638b88ea1e69919061c0e264b80e221887ae258911644790ee467845660580e23d8918a892984102fc0e20648a6659a819206b8a660049672061966202f95f63d890b248490eea0d85769a282ca48840bf0388ff6299801206180be5984187299967206b818657da83659c81ae087829e8cda8a62c08e2ea68921656fa4fa3e49649087d672784821e5928d96596418729990b296a92160a7a83638b81864838ba6596898e592418733da3ea331835e22080162ac81862c0898a94ca48d087ccf68fa8cc60d7a9c902fc02a02f41930388ff634481920ae8cf23e68fa608781ea062421f03881f1064c0e23fd819207a81f1064c0e2628989a33598a6a748ff600497ea1e58f625a481f290190063f7888206441f37de8b1506bcf3aa2a83a502fc2ea2e382ba33c9b368de8c6237c9332a2487ce0cd80be48241930059ea1062c35235492f505fca2a2f1415b148855501ec6f201e415346d92924d2844a1b0859a0da410f04a9635033c82614240b79c895a501bc8264db8365015c15606c40270af82ad004c0e2009825204382d6005801201580b63fd8f1209d826e5d1860201b974a3d2863215baa7d01bc10e005801209480e23c482765d1826e12180b23fd80b6015806e009802a33e8f4a0338e3238d9c39033d67e033974a00a82a206b81bd048ce5205685b201c818240d90468d089524fe8d3a7f240b7015801209487ea13da3cd015c10e00480160b5825203880563fd8f123e4a9a2a1e827609b87daa12a5665d18dcaa9f8601015c012009802a01580b605481220dea4b610b90e9054c01202d802a01580263d28f12a68827610b9335048c01202d802a043801645a82960e0844e04897461218f1209b41238f3801102dc2b6549405733c900a3189aeaa024013004810e3d2815231882ba0158f1233c806e93d801600a80b633189aa8c691fa3e740b7004810e3d281526cd82ba01580e20948ff624f8efa47d8f123448cf2496863201ba4f652080160b5802600a8cce0a6817e1738602155862237285d608787be157812202da62505fdb3633c802a5d188f6025a33e390a8520b9913d054c2520388ade009825204380125208f4a33c80e23fd8d12015893e3be91f6005835291c891e19286025d180774e680e219794524e883da525405709480e204380123c48f4a33c8ff60b5805601d8eea6824077004810e3d282520388ff60158c626cd82ba24f8efa47d8f1200582d6009a6260cda38e9eb84ee175860238087bd004c2520388e1600487863fd8152a2a80762b2aad65238cd6514a8368f487da390949e162a3be0a7a4baa5b4153038825200480563fd40770948f121af83e9015c0e205487dd004c06e0438252009802a385807605f967e3c48efa064801206281be3758dfa38d8e8647c93027e9824201582b6119405709080161808fbe0b581f2015827aa2aaad686c8e4e86d427b05284364fb41f30de802a038a23626f9a0a3ba9bbe314405707ca1ae015a19107cc5ee3b091fe4658ffe430800619b86ceae8418b)) (q (ReplayFast.packedGroup 6 0x7649f9e02b8b6e8d4a0d6363ab5e12f8c89026c01225d806e00588e618888de23b802201f84da01193f601a893a012809a0dfa2223fc868a058886a83040ab7e39d86075a0bd026c01201184be01f4017011802201f8016022c08653a404b022859a1659d2e722804a704408b02282421649fce8768a9e76d408b7079c96757804b08b8a9d005c04601b8016436807d005c01601b802201f8086004897620f80464d78d4a3d484b5005c02201f8086011801201b8136a2a810a8d386860df82aa4368582202804601b804a0048606a2aa2021f08016a5b82160f28652578407f004806a11b4023004806a11b80220118f8a01ec0120df40230048022147a76e02a402301b801225d802201e826209d816612d8d4a3c4804614185fd01ec08a5ae8012011806a01e93a20cc95ea01f407b681831201e8099022c04601b808a41b807e004897605993b637b88e23c4aa39022c01225d806e18896ba011806a681807e36e80be01e808a4e8407b0c480c201e80cf1649aed030c59616e40bf01f801225d804601b86225ae806a6818dba02293a20c4809b5d09ae1022caa20cc407f008801225d806e14184a201f86225ae93ed01fc04600ec012144402301180120088dba13785fd008c06e00489761858046189806e00489761858046181806e004897601a84e23c5806e004897601f96ba098804601a9a06185906e1388fea022809a238802212d8d5a11f80d22bf8b821b1a76a00e40230118032008847e351935d026c54635da509022c06e0048976185804623690d901fc04637b88da3a2407b6e38312828406f004856201ac01201f80460dfa13a33d835e32f8cb2332959e116403b4e887a24e19419006e4a62d6a34d005e0da753859287340130058046004801a3fa897200e804a01a91720238aa235388760de83769eea906054936e4ff8b2e047952901ac0160118012006806a0e58972026806d00ec06a00580463fa8012006839625c896a00e809a011806f00680c2163403b011801a45c803a21d95de054403b03380462a88f8a0239172006839603888760de90da4ffa9066f8a2be4ad811e3b6969e1e7859a75040130058fea01a83960388862035850e00e806e004966621d938a2da958101bc06e005806a0e58089004c06e005806a0e580d625c8046004803e21d8b6e4db837602f828e8a1829100fc2563c5403b005806e01a83960358fea25c896a00f8f0221d804600e83ca038886229a807a64c984a2318c3d01ec3ca012850e0e5807a2da868901ec50e0e5804643e98522cf8b5e43c990a634981a0688a16a9182825c58f4a378a2525dc9dc100ec04a00e403f01a80160118fea01b8396035897225a80123c5833a39c887600f936e46180be0a08e6901bc01601a83960358fea25c801201f8f0e3a691ba01b803f012804621d8cf64db85522aa838200890020aea4c257181361e783ea0a2803e9f394a101bc01601a839603591ba01f8e9a3c38fea011887633d936e1548aaa0e08032059952a267826e91296ba4e883c20b4406b005887601a801625c896a011802a0dd837a01b801a45c808e5778f8a4d98aa205493fe0ea936e0108feaa418b2e04782c68c5804a3e7834e13683ea3c08ac501bc06a005897225a804601b807a88c83aa0bd932a25f807e3c388bd01ec06e01a83760058046035936e01e80bf0058972011807e3fa8cfe5cd869101ec01601180d64db806e01a837a25c807a2ad900233f407b00580d601b806a25c80463c395923faa43e05990028fb91f24c082420d3406f01a837a005897201180120388842a40a2223968d6a3cca28a035936e154806e94282920598d121caa49201f8f0e8fb834e52a95b61f083e901ac01625c896a011806a02f83aa01e84c102fc06a005897201180be006858e01180c3033807b006934a01e97cd02fc06a005808b25c8046035808a5d288260c1408b011808a8df882657f408b0be804501ac01625c807e3c38ef202f806a0308f4a8cb8089030c01625c8f0e3bc80be25a80465d2809a2fc870a030409b0058fea25c8f0e3bc80be5d2807e01180d6107882633d8e5a43f959d01ac01625c8fea3c38ef202f896a01a804a0268642036825a901834d026c02a3d2a63619597329a8825a0d3406b005806a026801625c8f0e3bc80be01f808b05d91ba8fa406b00589723fa8f0e3bc80be01f801201a808a190803a09680db03686f21bb9dd5036c46278d408b3d2a63634c97329a8901a096828a1ec93a101ac01625c8fea3c38ef202f807e25a806a3d2a63613497329a8a7ca09693a200f8792509406b00589723c38ef202f8046008974a030807e29f806a0228cf60cf40c3209959102fc07e29f8046146801a89b80220218276ad880da01a8876564406b02f80ea0309b9201a9b2d036c65e04840c31bc80be0899b1d02fc66a0c493a101dcea259a402f09da70209b401702f901202f801600b87dd00ec03e529402f03883ed005c0e23fd80be005a3d2) (ReplayFast.packedGroup 6 0x6f2a0be0938059021c0126f2a0be093802685990860c4944a4e88332a02829e523a336513407300480066f2a0be09380160098072859831201393a101cc0120019bca82f824e005805200980724f8804e4e883be2a993a901cc0120019bca82f824e014805b03a84ee135a1da7f385ee099811a14aa1ca4308096374935e19b40070058012158801282f805203a805a74c808a7f38dea01c808676d9dea08681564268ffe0014087004808613a9e56879802689aa69e28e8a2a0c8a1ca79b8bd20908249022c01203a9d32021a0be01480266a99aaa13680ba623a8be28f8c6e2798a2a876a1ca363a6fa46690d23629db620282de0294073004805a74ca0be022909a3ff807276d821a055800501cc0120169d32022852a430a0be17ba16601480728d9a1b901cc01282f802601c408b004a0be17b8dea8598052009871e9bca1ba76d807318890860909405016c01203a808682f93f68768dda01684ea136a1667f3807276d808a879871a475852a1c7849686ea12620e8ded022c08a03a407300480ea26690aa466871a53aa1e5016d63603a400700480ea060800601c8a7e9b1a1c9014c01282f80ea0169bca027a1661328051027c01203a805a6f280d200480ea02b9db682f9d32086805a6f2809e0119256879808615884820098d4636ea1da34d9fce02e988e04fa8be0c8a1ba23f894e4ef409f1209635016c01202b9db682f9d32086856217e848203a80a213184ce126805a859a1da7f38dba37e925e3fb809e0049e6e86e84824a380ae76d9d3205580ea0fd8eb6009804603b852e14d81be03c873a4b440f3004a1ba009926e84983f209f8e6241381b20e585f647d967d03bc01249485428fc83b20bf85f502bc01212080ae6f2a0be048856102bc0ea004802612080869a780b20508c6e6a99aaa82f856220282de0299fce1278051029c61a212406f0099452004a0be421894e497a1b9018c04e052405702b861206d40535d1a1d900fc49a02985ee03b4027009805609a8056009803e01b86360148f15015c012015a1ca0099bca01b820e2df8b7a3c4a1da3c08a0a363a0be87884ce5b8a6fa478902e005986203d40570048061014c012158a12a09a4027004806e11b80868ca801200f806e02e846e02180268558475009c01200f83fa03c806e2de80ba11b914a41c808604c8056872825e76d8016158a0be185853286e8052253839a0b796262338c6200992562f440f300480f23c5974611b40f3004803e02e806e9c3861e158403f004803e872806301b8d3e11b4057004a6c611b403f0049fce03c801287680626f2a0be0159db60979d32158803e264a1d5015c012363820e02b85ea2668a9e24190a624e905274c80fa01540f3004846e0049fce01897466f240630048062126a0bd018c01201b813201880f22798152872a35211b4153004820e0468a028768f1287540630048066018815903cc012029806e08380f240c919a054a1da04686de056e1ca34f9f41054c20e0048efa878823a82f406f004806e11b411f253a1b901bc012083811e0549bca056a1da01b84d605b9fcd056c0120549bca047856274ca0be12081320838e42137a3527f3a1ca3c4a1d609a8a024eda3de8788b92409406f00481526f2811e158a0be04c8e16141816a76d826a2dea35201b815905ad3b63a28de23c590662d595a1054c012047856282f820e13684f213a9fce87681522a79db64ed825e3c541530049085047c01274ca0be011811e6f284da13c84ea7f3a1da8cc9db64218151047c01210683e274ca0be1208132083817219e90ca0dc902a05da16605a811e876416b05a80f61ee8e2905dc01212084ee135a1da7f3816a8f7417300483e282f8132083817285984ee135a1da7f3811a872a5c68d44173004841a12087aa1eb811e876816a718416f004a1da046a296872416b00489e628289ba872415b8728fb68784153004a0be083848219e90ca0dc83e204ca5c65a0a1ca0548f123c0825e876a1e26f28a0a53741530049d3287582762a284f261789fe8764133004813211b413b00492cd04cc0120fd81aa55e96760258dd22708cf60e19d3e04e81320408cfa10c413b0048a7e08381aa74c81c682f800640f902a871957a0258dd227084821588b6e8759bca955811e568a1da7f38a0e8f74123004849a1339fce84aa1d9047c0121208efa13b84de878a1667f38b8617b80a61e2843d041c01249240eb004846d038c0124b840db3a48b5262840d7004a27d034c4ea95440bf05b815902ac1ca02c994e8e9409b222945101fc37e8ea838901bd3b65f5406b7058242762404b0129bd687a8a0a87e404b0129bd2283a1ed012ca0241540233fd8017005801201a88b611b4017008801201a801613a846d005c482008806e004897601f84da00585d2188809a04c804600893f601a893a0049a06012847a02f837e4dd80aa3e09ce616aa0c102ac0aa16a9c060759c7d02fc01201180224fd806a24e804a11e826e))))) (q (q (ReplayFast.packedGroup 6 0x3468172012417b05e80ee09f81860d0417b00280ee09f8b4e026cf164ed8059002c09a009800a03b827e2d38f163b28ee6016817a585854e272804e914409b2d3826d002caa6002401700580990bec01651542f7005931d07cc01607c42f3005855d0bbc016915404f005804d0bac0160d2420b00582090b9c0165cb42df0058a79057c016057405f005805d0b6c0164e642d700594b5067c01606742d300584390b2c01620142c700592b90b0c016ab442bf005a8750abc0165b342a700593090a8c0165fa429b00598790a4c016514428b00598890a0c016625427300598a108cc016620422700596c9081c0165b441e700596d5074c01654e41970059549062c0161fa417700598ad02ec0165a340930059631021c01662740630059825002c0ee09f8b4e3c58eca07983f6002841a10580622bc818a3774063005a7fe07980ee09f8b4e3c58ed60fd800a29b841a08184163b28ee63f9845e3318a722b8808607480623d2a876358893202e869e09c83ea009406300583f646391421009b4e05d82f224c400b03b8b4e00289ca3198d3e290400b03b827e2d38f160028ee60d0400b00580fa03b8b4e3f9845e0098062089800a386aa5a61f819663e400b00580263f98b4e117804e024800a16781960e7422700580262d38fe601380926e29b0e08c9be9018c01601841e703b8b4e09f8fe63c58ee63b5805a9fca43903bcefa2d38d262ff8225012c01624b81e60124087005808603b869624c427f3bc8b4e06982a509ec0161f7426733d82663318051099c25a3aa8ab1096c05232a8cbe32c8cca095a296015835e56742578a580e9045cb8e045a34d036c0160364093005809104bc12e03e425329280f904dc13603e424b9ef80e906acf0e00440fb09681aa2a998ce03e825106ac1aa59240fb06a964a03e9832901888609281eaabaaaa20968fe6633913a63598ca5e8879a5fe41ab096825606a40fb09680fa095c01618e424b0058256096824a09e98cd092c2560969726095932e0968266593807a23e824909ec04e55983be2a9964d095c25a0658255099c3ce096c01661b425763383de51a98ce0f38256592a00204e82e2a3198c25e8913662e42530f6956103ec25203e98ce0f79469094c252243a406095d5620f698cd094d64a06ac3ce63340fb005825206a951603e41ab63382526308256637813a419a3da62e8c4644da8065d892da46b81aa467918a5e6425700580fb03e9649094d8ce09483ce591425363698ce0f783da419946655797f604ea0025058f6662d979eaca98c1092c3da559421b2828121077c21a0774247a0d9495090c16e035805508fc0d610b421b0f6a969043cfca0d040af0059a4d01bc0161f64067005806616685aa6208b7a2df8f1201e802a01b88fa02b83da55d40af2df98ed01bc1b203aa35203d806e62c965628283be022810e55b406f03a807a0f683ce4dd94be19380ad019c0ea29f8a8e086a62a01b8066000423b005804e117957508bc01662942270698aed088cca633280f1087c0169d8421b2a485aa16680f5004c012551407f004807d058c0120584217004822107fc01210241d7004848d071c0121b241bf0049bc506ec01216841b700482d906cc01211e41af004839106ac0122ca41a7004a261068c0125a241930049475060c0124d6417f004a3c505dc0126d44173004a63905bc012149416b0048a1d056c0122354157004aa0d054c01253c4143004a0ad04fc0122f0413300492d5048c01274b411f0049d25046c01285640f7004a0b103cc0120e240ef004885502ec01221440b7004a16102bc01283040a70049ae1028c012857409f0049ccd022c0126df4087004885901cc592166800101bc01201b911274a406f16a83e5019e0e21649d55017d59a48680b5015c01212b4053004a139011c012069403f3998eb1009cff23f9803d003c0120df838a327ab79001c012a2c40030008fe600180020118196009893a003404700080060098ff2514403f5148196003c04e2a990764e840030058012000a1e2003803e86e8fde3fd403f004894e82f400f00180265144007004a0be0038012001a0be000a1e201681fe8eb9bc9003c22e76d40070049d32091a1d5000c0120038002001a1d601480ea3ad80263c593f61379bca4dc9d32a7e823e872400f00480527f3a0be003803e6f28676047801201180067f3a0be003805200f9bca19d893a0008eb60099aa66aa8056016c0121584057059862237b906e0d1aa3a33a94f9011c0127f3800e001a1d60149db6015815674c403f001800203a8eb64fd8f15003c01282f80068e4400300480068759d320918012000803e7f340030049d32014a0be17b866e43290c64288ffe8e28002003403f00480460018eb6158806e3c5400700480160019bca82f8b0201480ea009824e01c808601693e24fa894e0f383da86e93aa4e8a4a213f9e3a5239fce30c8cd6923803e46a805e019a2c1016c0120148b02001801601c8086) (ReplayFast.packedGroup 6 0xa7a3362c08015011c0fa00e804e00a808e581984e03280e20119602365960d03ec04e61383ce01840f73e887d103bc20e89640e70838201005c27600540db0368015038c12e00540df2db8015035cb7e00540cf0408015032c0fe005403b00e8015030c8b22f240bf30d821102eccb204940b727989bd02cc9e626d40af29480f902acb4a03e40a726780f9028ce4203e409f31780f9026c9d203e408f06b8015022cb7203e408304a801501cc3c60ee82d5015e4a68d483f688140030158001012c10a0114043010804a01c80f5019c1b201c9346048405717180c2033404b010807216aa0d5010dcd67528596047403b01e802a23e800a010a3d227d835203c8cf254a827a00e81068b58c86410403b0d48baa03c8cf2010a3d201e802a23e82da09e800a9718c723d2952a04eab8203e848254589f632791d2345820e8888192012808e2a0846a410922e3f68c2a2788d5a38d8556141803a02881de0afa03a7489972a1140430d48baa008403f3c380e900ec35203c8cf201e8082097846900bc06e07a8189007cc6e03e40130fd8cf603581d5003c11a03b400300b800e000801e00e803e03e8012a5780663c4821a047403f00b82762de802d00ec256003c00e06e8055004c27600b400f00e802e3c38012096800d00edd7e00bc01600e824e00b801500ec17e0078f0e00040332d780f900bc236027401f022859a029400f09a809a370803d002c07a00a803a002803204f9529002c02e00e820a090801e01e800e020802a069800a02ca69e09785f202e814604fa4ea05092f23d295a20af86fe0b9400b00e807a0038082002802a442807500bc00a00e8022090807a003808206981720558cf200d80420a1828e8f991ce464a2d606f841209b862200b403b090801e01e800e020800a00a83260088d1202a81423f68fde04980f232789c602b890a88b853a00e82f207f40af003807a0c6800a008801e02a81423f68326344802a020812603c8c9e30a89c60ae82420aa822a11a80ae3e2868e14c855a0b040af3d280ea0928f0e005aae20fa40ab002807a00380820ae82420aa822a11a81f101ac53e14d8069007c00e0718189003c01e01b8242003805e01eaaaa41980b9003c01e003805e002802a01e824205980aa07681ee113991102ac0be062400f007805e088800a00a807a02b82aa0ad832a0c7824205995a220280ca02f862218a9106005957e02d800e02a80de303806e4cc8021037cfe21e0815d02ad5a21248e5a1a380a9003c07a05c835e06f8c9a124800d02fc05e01e82aa0ad824220280ca02f80de05c835e326800e191816206f40df0609536a9f40af062801d01fc05e00a980a01f401f007805e01e824202b80b902fc03a15f80e902ecdee05440af090801e05c883a33c8f4a02b823e03840af05c8cf633c801e090883a017800a01e829e02b802205a8902ac384a246096b25c683ce96a95b102bc1e6128ab0e2408021007c01e01780ae03182f2926820902bc05e0908166007802a01e844e082401f0078142017802a01e813e02e80ae113816605b40bb197801609d8b02002807a0a780d60af8f4a6eea0aa7cc84b20ab82268cd820502bc65e005802a050800a2a0821d007c65e005805e01e801e00d91d202b81ca02e815605b80be04c40bb197801601781ca0318032007814200a807aa02909e37f82be7f2a0aa1bfa18217980b902bc05e031876e02b80160bc865d02bc05e031876e06f814200d801e002802a01e8eae0b280ae06b916a37f82be0bca18102bc76e02b9ba28249fb612682f60b4407f3f29911017c26201f400b2ea800a33a804e00a807a020829602c805e013a3fe2df8149017c26e3498c66052400b2ea835a2a9805e99b80165ae800a07e407f5ae8015017c02a2ea80de0d5801e043807e32f835e33a8cca2a9835a01380160158d0a08596ba188957e07b85f203a81861fe8fe23198d223aa805e03e817e03989420be41873008f0e349406b08382c6050876e06782ca01a407f01e80d607389c2035804e33a8dd2338807d037c35e0d6807a06880d6172842a037805905ec2ce00841631d3806d01dc076087411b34683da0ba40b715e82ed028c11a02889fe02d41133c181a901dc1120ef8075044c1125634013292801203e41130f3807503bd4be0f381d1036cb7a03e401b3678019012c16282a402704480f9005c0ee012926a00980da50480165298292013949604e947e44d948a91fa4a2078844e01e40db76f804b2a980d9009c0264e8804e5258292091aaa25238c3250d801612e94a5009c30200980d9005c2925278026061802601294960e3800605e8016311948e50d94221e69411061e3d2091404b06193a20f68049061c04e401824505ecd1a0088d1a091aaea0e340ef4f482920f3804b0099495002c00a09f80e9002ccea2d3827e03ba93a05e800a2a9804a42580b207d8059012c17a0028aa62d3827e03ba93aa23804e919845e8d480fa2a980ee2d38fe6)) (q (ReplayFast.packedGroup 5 0x602933e0a7819a0018f3e00c97fe5e98f6246280c23fe92120388c7e44390d663c40333cf8c3a00180029778df62fa8f6245d9d0e601402f004878692882b600a82aa602829e007a406221aaa2001800201b802e5a58036219851625898f2647911a3378c3a341400b04d8009007c006021803a00f801e925903a04d82de00c403f004aaa200182820a9829a9288002263807a0a782b60aaa5d64cf80be0a2403b1e1807a00cc012aa880060a08c3a0a68cde0a9a4a206680020a782b60aa933e3cfa5de0a28bae2faa92d006c01a00083de0048006880401b07c80070138006565804e2a98d1a00194d20708239001c012000804e2a98d1a01c800e00140170f78001003c3d200040072a98091000c03200e801a00096720f3992d000c00600e800201d400700e800a001808201d4007004807a0a7803a00680162c08006003886603fa20233c83ce8cd9661003c01200680160368b0201e829e00a803a04480ea101a1f200487ae00e83ce8cd80421c490e60538c4200f800d010c64e01d401b00c8019000c01200a808e002807a02082b600580da3c380b20004033035802a002807a2ea801600c85d900fc08e639401b00e81f1004c01200682661094037aab8045009e2d6011401b00680063aa8159006cf0e03a805a33d8052331835a0d7818e4ff400300080422828f120194013014835a33d817206d81a1001c03e0018e9e00680129298dd2025a37202789ae34f81160fd813e03c802632c8056017401b0018f0e006400734f800601680620fd809637489ae004a4a600da372012880a02680c602880da032404b018805d00dc0360ac86b5001c062004a4a637480968dc809e0018d3e01a803602680a202b808a02a807a04c805e0d4804901ac01292983f604f4063004a4a637480968dc8d3e0fd802604f405705ea25500cc0ce0054013004800601ea3e20298dd202580b6004803600180323aa805a08a9506117813204ea31a037804b01f80e500ccbb63aa8d3e0169506117801200d80060258dd20fd815604c805e04e80ba03384da034882a01a8179001c09637483f626b80563aa80060a586b69a282aa02d803212240070fd8d3e015804a374809603e806200180b5018c032028806103fc17201140fb0078c6202d40e34018045032c0ae0948502027a4a5018c09a02b404701880460f4804600e83be584404754c8046013984d011d53201183de0184047013984e00e802a02380fa5818046583807a) (ReplayFast.packedGroup 3 0xe001827200083d6002400f003800b0028fbe0018021002c00a0058195002c01605d8012006aaa2002800207a82320a882be08b8b263d887963364017005800b001958e006801e002807a0ca832600987ae1978001002c01a01e8012aa8a4a200180020ad82aa00a933e009802e00280ee3d2a95a0fa4027004a4a20ad802a0aa980a4cf829e007a406221aaa20b8800600098ea64599025ed8026604a3d200d80f664c4027004800663a8cde000876a64c8026152847100be4961e1801eaa8800600ba6a6646801292882b600a82aa))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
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
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  intro h16 h26 h62 h70 h78 h88 h90 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31635 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 0 1 (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,22,28] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1473,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1473,Z1473⟩,⟨bk107.2.1.1.1.1,(zp false [3,54,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z173,(zb 28 0 (by decide)),(zp false [24,27,33] [] 0 0 (by decide)),Z173⟩,⟨(R Z1038 u88 88),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1611,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1611,Z1611⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z350,(m.conC 3 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),Z350⟩,⟨Z1160,(zp true [14,28,37] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1850,(zp false [17,57] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.2.1,(zp false [9,18,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z565,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨(R u26 Z1327 26),(zp true [19,37,62] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2049,(zp false [3,6,24] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u128 (R u120 Z2874 120) 128),(zp false [17,24,33] [] 0 0 (by decide)),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 5 4 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z958,(zp true [7,31,37] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1509,(zp true [28,41,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z190,(zb 35 0 (by decide)),(zp false [24,39,54] [] 0 0 (by decide)),Z190⟩,⟨Z1083,(zp true [11,31,47] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u16 Z1628 16),(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z367 16),(zb 62 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1198 u88 88),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1884,(zp false [20,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2673 120),(zp false [9,24,30] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1390,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1390,Z1390⟩,⟨Z2079,(zp false [3,17,39] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [17,29,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 1 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.2.1⟩,⟨Z989,(zp true [7,37,62] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zb 41 4 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1105,(zp true [11,41,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z429,(zp true [11,26] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R u26 Z1255 26),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1944,(zp false [24,57] [40] 1 0 (by decide)),Z1944,Z1944⟩,⟨Z2734,(zp false [9,33,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [7,11,19] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1412,(zp true [22,31,35] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2097,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z2097,Z2097⟩,⟨Z3067,(zp false [18,20,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 23 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.1⟩,⟨Z1005,(zp true [11,14,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1587,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1587,Z1587⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z330,(zb 48 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z330⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [14,19,62] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1782,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1782,Z1782⟩,⟨bk113.1.2.2.2.1,(zp false [6,30,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z503 78),(zp true [19,62] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1311 26),(zp true [19,31,35] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2006,(zp false [51,57] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R Z2809 u56 56),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [7,14,35] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1433,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1433,Z1433⟩,⟨Z2201,(zp false [3,29,39] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z3232 u64 64),(zp false [18,27,51] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 0 4 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.1⟩,⟨Z906,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨Z1489,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1489,Z1489⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z177,(m.conC 5 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z177⟩,⟨Z1044,(zp true [11,26,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1615,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1615,Z1615⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z354,(zb 59 0 (by decide)),(zp false [39,54,57] [] 0 0 (by decide)),Z354⟩,⟨Z1167,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1167,Z1167⟩,⟨Z1859,(zp false [18,51] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨Z2626,(zp false [9,20,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1333 26),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2054,(zp false [3,6,57] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u128 (R u120 Z2883 120) 128),(zp false [17,24,57] [] 0 0 (by decide)),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 6 4 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z969,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z969,Z969⟩,⟨Z1515,(zp true [28,47,62] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z194,(zb 37 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z194⟩,⟨Z1093,(zp true [11,35,38] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1636,(zp false [3,20] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z371 16),(zb 62 5 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1204,(zp true [14,37,38] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1888,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1888,Z1888⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,27,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1394,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1394,Z1394⟩,⟨Z2084,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2084,Z2084⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,30,57] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 17 5 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),bk65.1.2.2.2.1.1⟩,⟨Z993,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z993,Z993⟩,⟨Z1575,(zp true [31,38,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 42 3 (by decide)),(zp false [27,33,54] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1109,(zp true [11,47,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1754,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),Z1754,Z1754⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1280,(zp true [19,22,37] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z1962,(zp false [27,51] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R Z2759 u62 62),(zp false [9,53,57] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [7,11,35] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u26 Z1416 26),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3076,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 23 5 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.2⟩,⟨Z1009,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1009,Z1009⟩,⟨Z1591,(zp true [35,47,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2329,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),Z2329,Z2329⟩⟩,⟨⟨Z334,(zb 48 5 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z334⟩,⟨Z1148,(zp true [14,22,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,27] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u26 Z1315 26),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2020,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨(R u120 Z2818 120),(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1456,(zp true [26,28,41] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨Z2205,(zp false [3,30,33] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u128 Z3239 128),(zp false [18,29,57] [] 0 0 (by decide)),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 11 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z930 u90 90),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1496,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1496,Z1496⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z181,(zb 31 4 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z181⟩,⟨Z1064,(zp true [11,26,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1619,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1619,Z1619⟩,⟨(R u128 Z2478 128),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u16 Z358 16),(zb 59 3 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1188,(zp true [14,31,38] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1867,(zp false [20,27] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R Z2650 u56 56),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z605,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z605,Z605⟩,⟨Z1371,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1371,Z1371⟩,⟨Z2062,(zp false [3,9,24] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 11 2 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z979,(zp true [7,35,47] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1519,(zp true [31,35,38] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 38 2 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1097,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨(R Z1647 u64 64),(zp false [3,33] [40] 1 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [7,47] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1218,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1218,Z1218⟩,⟨bk109.1.1.2.1.1,(zp false [24,27] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1399,(zp true [22,26,35] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2088,(zp false [3,18,57] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 18 3 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨Z997,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z997,Z997⟩,⟨Z1579,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1579,Z1579⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z309,(m.conC 4 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),Z309⟩,⟨Z1113,(zp true [14,19,22] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1769,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,27,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u26 Z475 26),(zp true [14,41] [32] 0 1 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1301 u90 90),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1986,(zp false [27,57] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨(R u120 Z2772 120),(zp false [17,18,39] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z767,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z767,Z767⟩,⟨Z1423,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1423,Z1423⟩,⟨Z2175,(zp false [3,27,30] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z159,(zb 25 1 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z159⟩,⟨Z1023,(zp true [11,19,37] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1601,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1601,Z1601⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z341,(zb 51 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z341⟩,⟨Z1152,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨Z1833,(zp false [17,39] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1319 26),(zp true [19,35,47] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2034,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z2034,Z2034⟩,⟨(R u120 Z2822 120),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(zp true [7,19,31] [] 0 0 (by decide)),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [26,31,47] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk43.2.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3263,(zp false [18,39,54] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 3 5 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z934 u90 90),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1500,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1500,Z1500⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z186,(zb 33 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z186⟩,⟨Z1071,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1071,Z1071⟩,⟨Z1623,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1623,Z1623⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z363,(m.conC 1 (by decide)),Z363,Z363⟩,⟨Z1192,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1192,Z1192⟩,⟨Z1878,(zp false [20,39] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨(R u120 Z2660 120),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [37,38] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1385,(zp true [21,35,37] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2074 u56 56),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,27,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 14 2 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.1⟩,⟨Z984,(zp true [7,37,38] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1547,(zp true [31,35,62] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨(R Z2294 u124 124),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 39 4 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1101,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨(R u128 Z1664 128),(zp false [3,51] [46] 0 1 (by decide)),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,18,27] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1225 u56 56),(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨bk109.1.1.2.2.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1408,(zp true [22,28,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u120 Z2092 120),(zp false [3,20,53] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 20 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨Z1001,(zp true [11,14,28] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1583,(zp true [35,37,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z321,(zb 47 3 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z321⟩,⟨Z1128,(zp true [14,19,41] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1778,(zp false [9,53] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1306,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1306,Z1306⟩,⟨(R Z1993 u70 70),(zp false [30,51] [46] 0 1 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2785 u126 126),(zp false [17,20,27] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,14,22] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1427 26),(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2179,(zp false [3,27,53] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,24,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z164,(zb 26 1 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z164⟩,⟨Z1031,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1031,Z1031⟩,⟨Z1607,(zp true [37,47,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z346,(zb 53 4 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),Z346⟩,⟨Z1156,(zp true [14,26,47] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1841,(zp false [17,53] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1323 26),(zp true [19,37,41] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2044,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,19,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1467,(zp true [26,35,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u43 Z2225 43),(zp false [3,39,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u120 Z3310 120) 128),(zp false [18,54,57] [] 0 0 (by decide)),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 1 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.1⟩,⟨Z883,(zp true [7,22,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1477,(zp true [26,38,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z174,(zb 28 1 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),Z174⟩,⟨(R Z1040 u88 88),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1612,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1612,Z1612⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z351,(zb 54 5 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),Z351⟩,⟨Z1161,(zp true [14,28,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1851,(zp false [18,20] [40] 1 0 (by decide)),Z1851,Z1851⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u26 Z1330 26),(zp true [19,38,47] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2050,(zp false [3,6,29] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u128 (R u120 Z2877 120) 128),(zp false [17,24,39] [] 0 0 (by decide)),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 5 5 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z959,(zp true [7,31,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1510,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1510,Z1510⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z191,(zb 35 1 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),Z191⟩,⟨Z1089,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1089,Z1089⟩,⟨Z1630,(zp false [3,17] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 62 2 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1199 u88 88),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1885,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1885,Z1885⟩,⟨(R Z2678 u124 124),(zp false [9,24,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1391,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1391,Z1391⟩,⟨Z2080,(zp false [3,17,51] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [17,29,54] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 17 2 (by decide)),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.2⟩,⟨Z990,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z990,Z990⟩,⟨Z1572,(zp true [31,37,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 41 5 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1106,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1106,Z1106⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1258 26),(zp true [19,22,26] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1955,(zp false [24,57] [46] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2744,(zp false [9,39,51] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [7,11,26] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1413,(zp true [22,31,37] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2102,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2102,Z2102⟩,⟨(R Z3073 u64 64),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 23 1 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.2⟩,⟨Z1006,(zp true [11,14,41] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1588,(zp true [35,41,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z331,(zb 48 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z331⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,33,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z509 u90 90),(zp true [21,37] [16] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1312 26),(zp true [19,31,37] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2015,(zp false [53,57] [40] 1 0 (by decide)),Z2015,Z2015⟩,⟨(R u120 Z2815 120),(zp false [17,20,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z785 16),(zp true [7,14,37] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1444,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨Z2202,(zp false [3,29,51] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3234 u64 64),(zp false [18,27,54] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 4 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z921,(zp true [7,26,28] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1490,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1490,Z1490⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z178,(zb 31 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z178⟩,⟨Z1045,(zp true [11,26,47] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨Z1616,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1616,Z1616⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R u16 Z355 16),(zb 59 1 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1185,(zp true [14,28,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1862,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1862,Z1862⟩,⟨Z2628,(zp false [9,20,39] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z589,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z589,Z589⟩,⟨Z1360,(zp true [19,47,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2056,(zp false [3,9,17] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [17,27,29] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨Z35,(zb 8 1 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z35⟩,⟨Z970,(zp true [7,31,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1516,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1516,Z1516⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 3 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1094,(zp true [11,35,41] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R u16 Z1637 16),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z372,(zp true [7,11] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1206,(zp true [14,37,47] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1889,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z1889,Z1889⟩,⟨bk49.2.2.1.2.1,(zp false [9,27,30] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1395,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1395,Z1395⟩,⟨(R u120 Z2085 120),(zp false [3,18,27] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [17,33,57] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 18 0 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.1⟩,⟨Z994,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z994,Z994⟩,⟨Z1576,(zp true [31,41,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z273 u14 14),(zb 42 4 (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1110,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1110,Z1110⟩,⟨Z1755,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1755,Z1755⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1293,(zp true [19,22,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1965,(zp false [27,53] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [17,18,20] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z724,(zp true [7,11,37] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u26 Z1417 26),(zp true [22,31,62] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,24,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3077 u64 64),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z139,(zb 24 1 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z139⟩,⟨Z1017,(zp true [11,14,62] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1592,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1592,Z1592⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z335,(zb 51 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z335⟩,⟨Z1149,(zp true [14,22,37] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2575,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [22,31] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1316 26),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2021,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨(R u120 Z2819 120),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,14,62] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1460 u90 90),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2206,(zp false [3,30,39] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u128 Z3241 128),(zp false [18,33,51] [] 0 0 (by decide)),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 3 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z931 u90 90),(zp true [7,26,62] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1497,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1497,Z1497⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z182,(zb 31 5 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z182⟩,⟨Z1065,(zp true [11,28,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1620,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1620,Z1620⟩,⟨(R Z2483 u80 80),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z359,(zb 59 4 (by decide)),Z359,Z359⟩,⟨Z1189,(zp true [14,31,41] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1873,(zp false [20,29] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2651 u56 56),(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z606,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z606,Z606⟩,⟨Z1381,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1381,Z1381⟩,⟨Z2064,(zp false [3,9,39] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,27,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 11 4 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z980,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z980,Z980⟩,⟨(R u26 Z1520 26),(zp true [31,35,41] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 3 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1098,(zp true [11,35,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1652,(zp false [3,39] [40] 1 0 (by decide)),Z1652,Z1652⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1222,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1222,Z1222⟩,⟨bk109.1.1.2.2.1,(zp false [24,27] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [9,27,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1403,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨(R u120 Z2089 120),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 18 4 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨Z998,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨Z1580,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1580,Z1580⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z310,(zb 47 0 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),Z310⟩,⟨Z1114,(zp true [14,19,28] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1771,(zp false [9,20] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,27,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z481 u14 14),(zp true [14,47] [32] 0 1 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1302 u90 90),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1990,(zp false [29,53] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨(R u120 Z2773 120),(zp false [17,18,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,11,62] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u26 Z1424 26),(zp true [22,37,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2176,(zp false [3,27,33] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk109.2.2.2.2.2.2,(zp false [18,24,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z160,(zb 25 4 (by decide)),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z160⟩,⟨Z1024,(zp true [11,19,41] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1603,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1603,Z1603⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z343,(zb 51 5 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z343⟩,⟨Z1153,(zp true [14,22,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1837,(zp false [17,51] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1320 26),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2035,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨(R u120 Z2823 120),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1464 u124 124),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,33,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u128 (R u120 Z3298 120) 128),(zp false [18,39,57] [] 0 0 (by decide)),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 5 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z936,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1501,(zp true [28,37,47] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 33 2 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),Z187⟩,⟨Z1072,(zp true [11,31,35] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1624,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1624,Z1624⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z364 16),(m.conC 7 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1193,(zp true [14,31,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1879,(zp false [20,51] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2661 120),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [37,41] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1387,(zp true [21,35,41] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R Z2075 u56 56),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2942,(zp false [17,29,33] [] 0 0 (by decide)),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 14 4 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.2.2⟩,⟨Z985,(zp true [7,37,47] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u78 Z1548 78),(zp true [31,37,38] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨(R Z244 u70 70),(zb 41 0 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1102,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨(R (R Z1672 u80 80) u88 88),(zp false [3,57] [40] 1 0 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,18,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [7,62] [32] 0 1 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1226 u56 56),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨bk109.1.2.1.1.1,(zp false [24,51] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1409,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1409,Z1409⟩,⟨Z2093,(zp false [3,20,57] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 20 2 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.2⟩,⟨Z1002,(zp true [11,14,31] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1584,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z323,(zb 47 4 (by decide)),(zp false [27,54,57] [] 0 0 (by decide)),Z323⟩,⟨Z1130,(zp true [14,19,47] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1779,(zp false [17,18] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z496 78),(zp true [19,22] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1308 26),(zp true [19,26,62] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z1994 u70 70),(zp false [33,57] [40] 1 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2787,(zp false [17,20,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z776,(zp true [7,14,26] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u26 Z1428 26),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2196,(zp false [3,27,54] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨bk109.2.2.1.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z166,(zb 26 2 (by decide)),(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z166⟩,⟨Z1035,(zp true [11,19,62] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1608,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z347,(zb 53 5 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),Z347⟩,⟨Z1157,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1157,Z1157⟩,⟨Z1843,(zp false [17,54] [40] 1 0 (by decide)),Z1843,Z1843⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1324 26),(zp true [19,37,47] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2046,(zp false [3,6,9] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2869 120),(zp false [17,24,27] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,21,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1468,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 2 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.2.1⟩,⟨(R u26 Z894 26),(zp true [7,22,47] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1487,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1487,Z1487⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z175,(zb 28 4 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),Z175⟩,⟨(R Z1041 u88 88),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1613,(zp true [38,47,62] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z352,(m.conC 9 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z352⟩,⟨Z1163,(zp true [14,28,47] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1853,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z577 16),(zp true [31,47] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u26 Z1331 26),(zp true [19,41,47] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2051,(zp false [3,6,39] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2878 120),(zp false [17,24,53] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 6 0 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z960,(zp true [7,31,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1513,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1513,Z1513⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z192,(zb 35 2 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),Z192⟩,⟨Z1090,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1090,Z1090⟩,⟨(R u16 Z1631 16),(zp false [3,17] [46] 0 1 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z369,(zb 62 3 (by decide)),Z369,Z369⟩,⟨Z1202,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1202,Z1202⟩,⟨Z1886,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Z1886,Z1886⟩,⟨Z2681,(zp false [9,24,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z618,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨Z1392,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1392,Z1392⟩,⟨(R u120 Z2081 120),(zp false [3,17,53] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [17,29,57] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 17 3 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.1.1⟩,⟨Z991,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z991,Z991⟩,⟨Z1573,(zp true [31,38,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z270,(zb 42 0 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),Z270⟩,⟨Z1107,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨Z1731,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1260 26),(zp true [19,22,28] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z1956,(zp false [24,57] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [9,39,54] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [7,11,28] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1414 26),(zp true [22,31,38] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z3074 u64 64),(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 23 2 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.1⟩,⟨Z1007,(zp true [11,14,47] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1589,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1589,Z1589⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z332,(zb 48 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z332⟩,⟨(R Z1146 u70 70),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [6,51,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z512,(zp true [21,37] [16] 1 0 (by decide)),Z512,Z512⟩,⟨(R u26 Z1313 26),(zp true [19,31,41] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2017,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R u120 Z2816 120),(zp false [17,20,57] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z786 16),(zp true [7,14,47] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1445,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1445,Z1445⟩,⟨Z2203,(zp false [3,29,53] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R Z3235 u64 64),(zp false [18,27,57] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 5 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z922,(zp true [7,26,47] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1493,(zp true [26,47,62] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z179,(zb 31 1 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),Z179⟩,⟨Z1046,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1046,Z1046⟩,⟨Z1617,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1617,Z1617⟩,⟨Z2435,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2435,Z2435⟩⟩,⟨⟨Z356,(zb 59 2 (by decide)),Z356,Z356⟩,⟨Z1186,(zp true [14,31,35] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1863,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1863,Z1863⟩,⟨Z2648,(zp false [9,20,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z593,(zp true [35,37] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1362,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1362,Z1362⟩,⟨Z2058,(zp false [3,9,20] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2893,(zp false [17,27,30] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 9 3 (by decide)),(zp false [20,39,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z971,(zp true [7,35,37] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1517,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 38 0 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1095,(zp true [11,35,47] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u16 Z1639 16),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,14] [32] 0 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1209,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1209,Z1209⟩,⟨Z1890,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z1890,Z1890⟩,⟨bk113.2.2.1.2.1,(zp false [9,27,33] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1397,(zp true [22,26,28] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2086,(zp false [3,18,39] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2999,(zp false [17,39,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 18 1 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),(R Z87 u70 70)⟩,⟨Z995,(zp true [7,47,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1577,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1577,Z1577⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 44 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),Z300⟩,⟨Z1111,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1111,Z1111⟩,⟨Z1756,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z455,(zp true [11,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1296,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1296,Z1296⟩,⟨Z1975,(zp false [27,53] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨(R u120 Z2763 120),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,11,47] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1420,(zp true [22,35,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3078 u64 64),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z141,(zb 24 3 (by decide)),(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),Z141⟩,⟨Z1018,(zp true [11,19,26] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1599,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z336,(zb 51 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z336⟩,⟨Z1150,(zp true [14,22,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,35] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1317 26),(zp true [19,31,62] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2022,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z2022,Z2022⟩,⟨(R u120 Z2820 120),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [7,19,21] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u128 Z3244 128),(zp false [18,33,54] [] 0 0 (by decide)),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 3 2 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z932,(zp true [7,28,31] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1498,(zp true [28,31,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨(R u107 Z2241 107),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z184,(m.conC 11 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z184⟩,⟨Z1067,(zp true [11,28,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1621,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1621,Z1621⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z360,(zb 59 5 (by decide)),Z360,Z360⟩,⟨Z1190,(zp true [14,31,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1876,(zp false [20,30] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2653 u56 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z607,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z607,Z607⟩,⟨Z1382,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1382,Z1382⟩,⟨Z2067,(zp false [3,9,53] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 11 5 (by decide)),(zp false [20,54,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z982,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z982,Z982⟩,⟨(R u26 Z1524 26),(zp true [31,35,47] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 4 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1099,(zp true [11,37,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R u128 Z1655 128),(zp false [3,39] [46] 0 1 (by decide)),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1223 u56 56),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk109.1.1.2.1.2,(zp false [24,33] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.1.1,(zp false [9,29,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [47,62] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1404,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1404,Z1404⟩,⟨Z2090,(zp false [3,20,27] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨bk107.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 18 5 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.1⟩,⟨Z999,(zp true [11,14,19] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1581,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1581,Z1581⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z314,(zb 47 1 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),Z314⟩,⟨Z1115,(zp true [14,19,31] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1772,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1772,Z1772⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,27,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1304 u90 90),(zp true [19,26,41] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1991 u70 70),(zp false [29,53] [46] 0 1 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2776 120),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,14,19] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u26 Z1425 26),(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2177,(zp false [3,27,39] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z161,(zb 25 5 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z161⟩,⟨Z1029,(zp true [11,19,47] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1604,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z344,(zb 53 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z344⟩,⟨Z1154,(zp true [14,26,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1838,(zp false [17,51] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,17,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1321 26),(zp true [19,35,62] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2041,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨Z2833,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,19,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u128 (R u120 Z3299 120) 128),(zp false [18,51,57] [] 0 0 (by decide)),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 5 1 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z941,(zp true [7,28,62] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1503,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z188,(zb 33 4 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),Z188⟩,⟨Z1076,(zp true [11,31,37] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1625,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1625,Z1625⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z365,(zb 62 0 (by decide)),Z365,Z365⟩,⟨(R Z1196 u88 88),(zp true [14,35,37] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1881,(zp false [20,53] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R u120 Z2666 120),(zp false [9,24,27] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [37,47] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1388,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1388,Z1388⟩,⟨Z2077,(zp false [3,17,24] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2946,(zp false [17,29,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 15 3 (by decide)),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),bk1.1.2.2.2.1.1⟩,⟨Z986,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z986,Z986⟩,⟨(R u78 Z1553 78),(zp true [31,37,47] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z251,(zb 41 1 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),Z251⟩,⟨Z1103,(zp true [11,37,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,20,27] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z406,(zp true [11,14] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R Z1227 u56 56),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1939,(zp false [24,53] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1410,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1410,Z1410⟩,⟨(R u120 Z2094 120),(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,20,27] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 20 4 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.1⟩,⟨Z1003,(zp true [11,14,35] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1585,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1585,Z1585⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z328,(m.conC 10 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z328⟩,⟨Z1139,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1139,Z1139⟩,⟨Z1780,(zp false [17,20] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [19,35] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1309 26),(zp true [19,28,31] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z1995 u70 70),(zp false [39,57] [40] 1 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2801,(zp false [17,20,30] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z782 16),(zp true [7,14,28] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u26 Z1429 26),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2197,(zp false [3,27,57] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R Z3153 u126 126),(zp false [18,27,33] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z167,(zb 26 4 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),Z167⟩,⟨(R Z1036 u88 88),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1609,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1609,Z1609⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z348,(zb 54 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z348⟩,⟨Z1158,(zp true [14,26,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1847,(zp false [17,54] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1325 26),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2047,(zp false [3,6,17] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u128 (R u120 Z2871 120) 128),(zp false [17,24,29] [] 0 0 (by decide)),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1471,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1471,Z1471⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3317,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 3 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.2.1⟩,⟨(R u26 Z898 26),(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1488,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1488,Z1488⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z176,(zb 29 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),Z176⟩,⟨Z1042,(zp true [11,26,37] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1614,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z353,(m.conC 2 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z353⟩,⟨Z1164,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1164,Z1164⟩,⟨Z1856,(zp false [18,27] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z579,(zp true [31,47] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R u26 Z1332 26),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨Z2053,(zp false [3,6,51] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u128 (R u120 Z2880 120) 128),(zp false [17,24,54] [] 0 0 (by decide)),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 6 1 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z967,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z967,Z967⟩,⟨Z1514,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1514,Z1514⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z193,(zb 35 3 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),Z193⟩,⟨Z1091,(zp true [11,35,37] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R u16 Z1633 16),(zp false [3,18] [46] 0 1 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zb 62 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1203,(zp true [14,35,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1887,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Z1887,Z1887⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1393,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1393,Z1393⟩,⟨(R u120 Z2083 120),(zp false [3,17,57] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [17,30,53] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 17 4 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.2.2⟩,⟨Z992,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨Z1574,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1574,Z1574⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 42 2 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1108,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1742,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1261 26),(zp true [19,22,31] [] 0 0 (by decide)),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z1959,(zp false [27,39] [40] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2757 u56 56),(zp false [9,39,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [7,11,31] [] 0 0 (by decide)),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1415 26),(zp true [22,31,47] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z3075 u64 64),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 23 3 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.1⟩,⟨Z1008,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1008,Z1008⟩,⟨Z1590,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2328 109),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z333,(zb 48 4 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),Z333⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [14,22,28] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,24] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,54,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1314 26),(zp true [19,31,47] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2018,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨(R u120 Z2817 120),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1447,(zp true [26,28,31] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨Z2204,(zp false [3,29,57] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R Z3236 u64 64),(zp false [18,29,53] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 10 (by decide)),(zp false [20,24,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z925,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z925,Z925⟩,⟨Z1494,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1494,Z1494⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z180,(zb 31 2 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),Z180⟩,⟨Z1063,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1063,Z1063⟩,⟨Z1618,(zp true [41,47,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R Z2456 u64 64),(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z357,(m.conC 8 (by decide)),Z357,Z357⟩,⟨Z1187,(zp true [14,31,37] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1866,(zp false [20,24] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2649 u56 56),(zp false [9,20,57] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z594,(zp true [35,38] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1365,(zp true [21,22,37] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2060,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z2060,Z2060⟩,⟨bk49.2.2.2.1.1,(zp false [17,27,33] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 11 0 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z972,(zp true [7,35,38] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1518,(zp true [31,35,37] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 1 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1096,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1096,Z1096⟩,⟨(R u16 Z1642 16),(zp false [3,27] [46] 0 1 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z386,(zp true [7,37] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1215,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1215,Z1215⟩,⟨bk45.1.1.2.2.1,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,27,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1398,(zp true [22,26,31] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u120 Z2087 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,39,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z88,(zb 18 2 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z996,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z996,Z996⟩,⟨Z1578,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z308,(zb 44 1 (by decide)),(zp false [27,39,54] [] 0 0 (by decide)),Z308⟩,⟨Z1112,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z1768,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,24,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z459,(zp true [14,31] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1299,(zp true [19,22,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z1981,(zp false [27,57] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R u120 Z2764 120),(zp false [17,18,27] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z750,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z750,Z750⟩,⟨Z1422,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨Z2155,(zp false [3,24,57] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3105,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z158,(zb 25 0 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z158⟩,⟨Z1019,(zp true [11,19,31] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1600,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1600,Z1600⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z340,(zb 51 2 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z340⟩,⟨Z1151,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨bk107.1.2.1.1.1,(zp false [17,39] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.2.1.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1318 26),(zp true [19,35,41] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2032,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨(R u120 Z2821 120),(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,19,22] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [26,28,62] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,30,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u128 Z3246 128),(zp false [18,39,51] [] 0 0 (by decide)),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 3 4 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z933 u90 90),(zp true [7,28,47] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1499,(zp true [28,35,47] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨Z2242,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩⟩,⟨⟨Z185,(zb 33 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z185⟩,⟨Z1070,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨Z1622,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1622,Z1622⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(m.conC 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1191,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1191,Z1191⟩,⟨Z1877,(zp false [20,33] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2654 u56 56),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z611,(zp true [35,62] [16] 1 0 (by decide)),Z611,Z611⟩,⟨Z1383,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨(R Z2072 u56 56),(zp false [3,9,57] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,27,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 14 0 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.2.2⟩,⟨Z983,(zp true [7,35,62] [] 0 0 (by decide)),Z983,Z983⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 39 1 (by decide)),(zp false [27,30,33] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1100,(zp true [11,37,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u128 Z1658 128),(zp false [3,51] [40] 1 0 (by decide)),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,17,27] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (zp true [7,61] [32] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1224 u56 56),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk109.1.1.2.2.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u124 124) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1407,(zp true [22,28,31] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u120 Z2091 120),(zp false [3,20,39] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,54,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 20 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.1.2⟩,⟨Z1000,(zp true [11,14,22] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1582,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1582,Z1582⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z320,(zb 47 2 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),Z320⟩,⟨Z1126,(zp true [14,19,37] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1775,(zp false [9,33] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.1,(zp false [6,27,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z489,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨(R Z1305 u90 90),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1992 u70 70),(zp false [29,57] [40] 1 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2779,(zp false [17,20,24] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R Z774 u80 80),(zp true [7,14,21] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1426 26),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2178,(zp false [3,27,51] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk109.2.2.2.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z162,(zb 26 0 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z162⟩,⟨Z1030,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1030,Z1030⟩,⟨Z1606,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1606,Z1606⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z345,(zb 53 2 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z345⟩,⟨Z1155,(zp true [14,26,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1840,(zp false [17,53] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1322 26),(zp true [19,37,38] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2043,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,⟨Z2839,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1466,(zp true [26,31,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u128 Z3300 128),(zp false [18,53,57] [] 0 0 (by decide)),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 5 2 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z957,(zp true [7,31,35] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1506,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1506,Z1506⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z189,(zb 33 5 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z189⟩,⟨Z1077,(zp true [11,31,38] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1627,(zp false [20] [40,46] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z366,(m.conC 6 (by decide)),Z366,Z366⟩,⟨(R Z1197 u88 88),(zp true [14,35,38] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1882,(zp false [20,54] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u120 Z2667 120),(zp false [9,24,29] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z615,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z615,Z615⟩,⟨Z1389,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1389,Z1389⟩,⟨(R u120 Z2078 120),(zp false [3,17,27] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u26 Z2962 26),(zp false [17,29,51] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 0 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.1⟩,⟨Z988,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z988,Z988⟩,⟨(R u78 Z1559 78),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z263,(zb 41 3 (by decide)),(zp false [27,30,54] [] 0 0 (by decide)),Z263⟩,⟨Z1104,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(zp false [6,20,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,19] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1254,(zp true [19,21,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1943,(zp false [24,53] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2731,(zp false [9,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [7,11,14] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1411,(zp true [22,28,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u120 Z2095 120),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R Z3047 u124 124),(zp false [18,20,53] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 20 5 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.1⟩,⟨Z1004,(zp true [11,14,37] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1586,(zp true [35,38,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z329,(zb 47 5 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),Z329⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1781,(zp false [17,20] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z500,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨(R u26 Z1310 26),(zp true [19,28,62] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z1996,(zp false [51,57] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2807,(zp false [17,20,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z783 16),(zp true [7,14,31] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1432,(zp true [22,47,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2200,(zp false [3,29,33] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3211,(zp false [18,27,39] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,(zb 26 5 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),Z172⟩,⟨(R Z1037 u88 88),(zp true [11,22,26] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1610,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1610,Z1610⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z349,(zb 54 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z349⟩,⟨Z1159,(zp true [14,28,31] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1849,(zp false [17,57] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,18,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1326 26),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2048,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2048,Z2048⟩,⟨(R u120 Z2872 120),(zp false [17,24,30] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,22,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1472,(zp true [26,37,47] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,53,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3318,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
