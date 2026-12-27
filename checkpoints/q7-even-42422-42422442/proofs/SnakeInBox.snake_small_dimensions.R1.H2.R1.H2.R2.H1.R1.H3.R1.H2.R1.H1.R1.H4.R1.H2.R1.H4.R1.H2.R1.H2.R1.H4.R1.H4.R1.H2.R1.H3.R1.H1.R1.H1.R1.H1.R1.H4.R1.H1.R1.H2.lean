import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 94569275629700) (lf 113260972589096) (lf 94569275629700) (lf 94569275629700)) (node (lf 99135754527527676485877768) (lf 9002749775282748817420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1876133)) (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020201997) (lf 8855392020763685584954) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 90169885884436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175112397)) (node (node (lf 44531361882121) (lf 1294366) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388723) (lf 1004400584444756004) (lf 16577388723) (lf 16577388723)) (node (lf 9002984002601856041108) (lf 8560054952304818077732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104933028069)) (node (node (lf 13745439023113) (lf 139650460008506) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 936836692550746120) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827019) (lf 107764890763326) (lf 1827019) (lf 1827019)) (lf 1148555360443678942))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 9150485875051465343020) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 8560081960708442816524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15503777959)) (node (node (lf 13624254603) (lf 138548129792016) (lf 13624254603) (lf 13624254603)) (node (lf 35737416572945) (lf 8265096221399022469198) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192781) (lf 9003056024455457079316) (lf 62128917192781) (lf 62128917192781)) (lf 62129856929871)) (node (node (lf 114908697043081) (lf 109962437656616) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953395353) (lf 1004400585250062384) (lf 12953395353) (lf 12953395353)) (node (lf 2023635) (lf 114360215797796) (lf 2023635) (lf 2023635)) (lf 16712130791)) (node (node (lf 14563877001) (lf 139651399532616) (lf 14563877001) (lf 14563877001)) (node (lf 1581121) (lf 7674611221371986198536) (lf 1581121) (lf 1581121)) (lf 8389369933) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 15637749927) (lf 136351925076026) (lf 15637749927) (lf 15637749927)) (node (lf 12249052440094493458444) (lf 792721504877281294) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 136905372803301)) (node (node (lf 95117487743109) (lf 8265060158517142978576) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080969475564863656) (lf 1004399483322499084) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912724066449) (lf 1044926383753330726) (lf 114912724066449) (lf 114912724066449)) (lf 62129856913457)) (node (node (lf 10403094675) (lf 136350985551916) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 14966980688) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 7674638261661448142890) (lf 6510288921) (lf 6510288921)) (lf 16712130805)) (node (node (lf 86441664369572064459407374) (lf 138552693194836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 8781587002582412951560) (lf 125908377215173) (lf 125908377215173)) (lf 1843297) (lf 3522847))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 107761669537806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1958123)) (node (node (lf 113810124972175) (lf 131951596797976) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089973376620322962) (lf 14966489108) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1728659) (lf 11946688562) (lf 1728659) (lf 1728659)) (lf 16577896691)) (node (node (lf 116558434312324) (lf 112162400469046) (lf 116558434312324) (lf 116558434312324)) (node (lf 532525) (lf 5460875831733246869512) (lf 532525) (lf 532525)) (node (lf 761939) (lf 7674728336952530599984) (lf 761939) (lf 761939)) (lf 17114816699)) (node (node (lf 123705863954577) (lf 123155906297886) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503794375) (lf 81373255860236) (lf 15503794375) (lf 15503794375)) (lf 1892581) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 138549740404776) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 91268860657676) (lf 110514274869385) (lf 110514274869385)) (lf 1892455)) (node (node (lf 7379382255801213173892) (lf 92368640737296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 9150539929242110165056) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 7010555462912068419604) (lf 53331750412365) (lf 53331750412365)) (lf 16174915757)) (node (node (lf 79724190736521) (lf 109961766567966) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282290327) (lf 1044957720103157796) (lf 12282290327) (lf 12282290327)) (node (lf 729111) (lf 7674638258362913259556) (lf 729111) (lf 729111)) (lf 9298276040563618513108)) (node (node (lf 10330573011789929414664) (lf 116561118134336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117047) (lf 6125057697579801018376) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 134153170223166) (lf 2056403) (lf 2056403)) (lf 9408965512754617893054))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 9150666019036560490540) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 8560090967907697573900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528037642313)) (node (node (lf 11476885643) (lf 9371702673355143708688) (lf 11476885643) (lf 11476885643)) (node (lf 11215908654132547092496) (lf 950356287525617672) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750363153) (lf 765702107344224292) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735783)) (node (node (lf 97317584773257) (lf 123156577386536) (lf 97317584773257) (lf 97317584773257)) (node (lf 105565331456152) (lf 1044957720908464176) (lf 105565331456152) (lf 105565331456152)) (node (lf 1826967) (lf 6494019617145101828134) (lf 1826967) (lf 1826967)) (lf 17114783975)) (node (node (lf 3959676955) (lf 131955086458956) (lf 3959676955) (lf 3959676955)) (node (lf 12953575585) (lf 7231916385199915925512) (lf 12953575585) (lf 12953575585)) (lf 14832804045) (lf 3293455))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 113262583201856) (lf 11342749833) (lf 11342749833)) (node (lf 13758980237) (lf 6493992582353198022670) (lf 13758980237) (lf 13758980237)) (lf 128108474212521)) (node (node (lf 918813498284261508) (lf 8855446040869469945872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8855301943827363070096) (lf 1004417075508805644) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085524113) (lf 11409817642) (lf 123709085524113) (lf 123709085524113)) (lf 1657386792661942320)) (node (node (lf 7748434236364146507923) (lf 1572928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 15973736558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 8560145027595900534826) (lf 15101272277) (lf 15101272277)) (lf 16712016089)) (node (node (lf 105014166282391) (lf 138553498501216) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840311429) (lf 134149546344456) (lf 125907840311429) (lf 125907840311429)) (lf 1585320401457348688) (lf 3309861))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944578930204810) (lf 139653010145376) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858300615) (lf 127552879132686) (lf 114912858300615) (lf 114912858300615)) (lf 16846282987)) (node (node (lf 927820697673220230) (lf 86871619387416) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3422855189) (lf 116010423418930) (lf 3422855189) (lf 3422855189)) (node (lf 102762089264516544363790356) (lf 13959954512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315699)) (node (node (lf 3691241495) (lf 131953610063926) (lf 3691241495) (lf 3691241495)) (node (lf 1423205656265441324) (lf 6493893499862860808200) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 680011) (lf 9002947953457562779696) (lf 680011) (lf 680011)) (lf 1711436586065756252)) (node (node (lf 123708011454617) (lf 8264961087021922041886) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503777927) (lf 855771899526365196) (lf 15503777927) (lf 15503777927)) (lf 1990887) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 7822257249148155150376) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 7231889365801174908940) (lf 114912455598217) (lf 114912455598217)) (lf 16040927463)) (node (node (lf 7379454317793767399556) (lf 105562780467216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 8265060189303468556360) (lf 11879686285) (lf 11879686285)) (node (lf 62127843434569) (lf 97866467393556) (lf 62127843434569) (lf 62127843434569)) (lf 16980222125)) (node (node (lf 88520417992841) (lf 123155906297886) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802505322663) (lf 14966620196) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 96768029491236) (lf 974871) (lf 974871)) (lf 1135041812513980628)) (node (node (lf 10805780631) (lf 139650862661696) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866527) (lf 8560027915313891016712) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 9003056057440805912656) (lf 2056347) (lf 2056347)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 131953610063926) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 107761535320076) (lf 13893214411) (lf 13893214411)) (lf 108807751488355205487820840)) (node (node (lf 42334217707533) (lf 116557896908816) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751766673) (lf 14161084424) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858316945) (lf 936838893184614436) (lf 114912858316945) (lf 114912858316945)) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 139649252048936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 136352328122520) (lf 1099000916571226162) (lf 136352328122520) (lf 136352328122520)) (node (lf 9076798002143725928598) (lf 96768163708966) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2039929)) (node (node (lf 12550627475) (lf 116562057658446) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 9002803816279254106120) (lf 1613893) (lf 1613893)) (lf 794719) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 123158724870216) (lf 15637815465) (lf 15637815465)) (node (lf 14027432077) (lf 6567833601843698991118) (lf 14027432077) (lf 14027432077)) (lf 136904835670185)) (node (node (lf 1171471) (lf 100065759117336) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 14161133582) (lf 102816619585683) (lf 102816619585683)) (node (lf 8265082710607389065360) (lf 936845490254381104) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16175194321)) (node (node (lf 5704458261) (lf 1736788) (lf 5704458261) (lf 5704458261)) (node (lf 1126002723126591642) (lf 6051162634893771505672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 8560226092389193351210) (lf 15101272265) (lf 15101272265)) (lf 8523833451)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878649892996) (lf 6493893502061884063756) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 123709622460577) (lf 3227943))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288703019) (lf 139654889193596) (lf 3288703019) (lf 3288703019)) (node (lf 114912858267791) (lf 801728704534691860) (lf 114912858267791) (lf 114912858267791)) (lf 15772246187)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 7852040213) (lf 116012436684880) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771141) (lf 16375873652) (lf 134704738771141) (lf 134704738771141)) (lf 68727597867093)) (node (node (lf 12282175639) (lf 105565599039546) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956091) (lf 6493920521460625080328) (lf 69823350956091) (lf 69823350956091)) (node (lf 614427) (lf 130853695766576) (lf 614427) (lf 614427)) (lf 2089087)) (node (node (lf 1008911880453079192) (lf 8264979101420431556638) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 40136939708425) (lf 10738565132) (lf 40136939708425) (lf 40136939708425)) (lf 7047258149) (lf 3506497)))) (node (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 126456052383911) (lf 7527172396562072010796) (lf 126456052383911) (lf 126456052383911)) (node (lf 119311039013001) (lf 6567833600744187363340) (lf 119311039013001) (lf 119311039013001)) (lf 16577847527)) (node (node (lf 2885804043) (lf 116557896908816) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 8855446071655795523656) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434513) (lf 9002893894868871446548) (lf 62127843434513) (lf 62127843434513)) (lf 1135039063197843628)) (node (node (lf 114909770817679) (lf 139648580960286) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711688375) (lf 14966636582) (lf 16711688375) (lf 16711688375)) (node (lf 1777863) (lf 104464611000356) (lf 1777863) (lf 1777863)) (lf 8121147447)) (node (node (lf 10268876937) (lf 123158724870216) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588751548574) (lf 8560036922513145774088) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 130857453863016) (lf 6510321741) (lf 6510321741)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 11342766245) (lf 105565599039546) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 127552744914956) (lf 1679437) (lf 1679437)) (lf 132506789404841)) (node (node (lf 9887797121270128132100) (lf 8265006115321614434320) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132504104607913) (lf 122606285062156) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353743) (lf 11007164452) (lf 132506252353743) (lf 132506252353743)) (lf 1144046262788341966)) (node (node (lf 7674638256168252850312) (lf 109962706092076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959840811) (lf 14966833214) (lf 3959840811) (lf 3959840811)) (node (lf 8120901717) (lf 127554489745446) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 10551960965571011592206) (lf 139651802185806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940565910847266820) (lf 8560145008904202862600) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1843423) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965354539) (lf 131955086458956) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14832738445) (lf 96766553096206) (lf 14832738445) (lf 14832738445)) (lf 9150634525732254580904)) (node (node (lf 87420906365067) (lf 112160387203096) (lf 87420906365067) (lf 87420906365067)) (node (lf 102266796662930) (lf 1004392886789505044) (lf 102266796662930) (lf 102266796662930)) (node (lf 8855446076609772716176) (lf 855781796473192498) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175145169)) (node (node (lf 83572884127876) (lf 2064508) (lf 83572884127876) (lf 83572884127876)) (node (lf 8389140539) (lf 7231754255613330292744) (lf 8389140539) (lf 8389140539)) (node (lf 14564270233) (lf 7674647272159237783600) (lf 14564270233) (lf 14564270233)) (lf 16980599019)) (node (node (lf 88521357598865) (lf 92369580261406) (lf 88521357598865) (lf 88521357598865)) (node (lf 5302198343) (lf 720657313635139596) (lf 5302198343) (lf 5302198343)) (lf 1013431976714698912) (lf 3244331))) (node (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251149) (lf 9371810780636921724982) (lf 3020251149) (lf 3020251149)) (node (lf 131405532684431) (lf 6272631656766815633428) (lf 131405532684431) (lf 131405532684431)) (lf 16980467917)) (node (node (lf 26939175854089) (lf 138548666662936) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503480342) (lf 1004393987374891044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 8560036937906308562980) (lf 134704470204565) (lf 134704470204565)) (lf 8389566549)) (node (node (lf 12282224791) (lf 123157785346106) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 792721504474628104) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 114361155321906) (lf 1810643) (lf 1810643)) (lf 14093884494345342271550)) (node (node (lf 1351717) (lf 9150359772062875484200) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 7231862344203410636812) (lf 57729259970569) (lf 57729259970569)) (lf 15638241477) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 125355869667493) (lf 123156577386536) (lf 125355869667493) (lf 125355869667493)) (node (lf 99135754527527676485861384) (lf 90169349013516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443547845)) (node (node (lf 110512261177481) (lf 83572547584016) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292645) (lf 7527172407557188288576) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 8560036929110215540756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175112365)) (node (node (lf 44533509398541) (lf 100066161770526) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819292327) (lf 1004407181514620964) (lf 12819292327) (lf 12819292327)) (node (lf 9003002017000365523092) (lf 93469494558756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104933028053)) (node (node (lf 1261021641035644936) (lf 109964048269376) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691405471) (lf 1044923083607834632) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056415) (lf 8560226103384309628990) (lf 2056415) (lf 2056415)) (lf 1148555360443547838))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 7600977387255553949740) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 8781442889593360089100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9076870068535266164902)) (node (node (lf 10403045515) (lf 139647641436176) (lf 10403045515) (lf 10403045515)) (node (lf 62126769446953) (lf 8855446074954330406990) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 127553281785876) (lf 53331750395921) (lf 53331750395921)) (lf 69826572574799)) (node (node (lf 97317584773261) (lf 112161460944936) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711688361) (lf 950363986791481392) (lf 16711688361) (lf 16711688361)) (node (lf 1728663) (lf 127554355527716) (lf 1728663) (lf 1728663)) (lf 16712130743)) (node (node (lf 7969714099905612644488) (lf 113263388508236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592305) (lf 8560054936911655288840) (lf 4362592305) (lf 4362592305)) (lf 15101305045) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 11879653541) (lf 138550948364346) (lf 11879653541) (lf 11879653541)) (node (lf 14027432139) (lf 936836692953399310) (lf 14027432139) (lf 14027432139)) (lf 132506789388489)) (node (node (lf 112709673787525) (lf 8855355968876922372112) (lf 112709673787525) (lf 112709673787525)) (node (lf 1080961228892078224) (lf 950363984375562252) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353741) (lf 11141382182) (lf 132506252353741) (lf 132506252353741)) (lf 62129856716849)) (node (node (lf 12013707411) (lf 139649520484396) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 15570985064) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 8560081977201117233194) (lf 8120901705) (lf 8120901705)) (lf 16712130793)) (node (node (lf 88521357615247) (lf 139652204838996) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111478853765) (lf 114358336749576) (lf 117111478853765) (lf 117111478853765)) (lf 12986944728738600517712) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266125508746) (lf 139652204838996) (lf 102266125508746) (lf 102266125508746)) (node (lf 100948774286038799349235726) (lf 8560226076996030562318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2056427)) (node (node (lf 113810124955787) (lf 136349643374616) (lf 113810124955787) (lf 113810124955787)) (node (lf 417829) (lf 122606553661476) (lf 417829) (lf 417829)) (node (lf 1744981) (lf 1044939577892864062) (lf 1744981) (lf 1744981)) (lf 16846332147)) (node (node (lf 1237015) (lf 113261912113206) (lf 1237015) (lf 1237015)) (node (lf 1024065) (lf 720654014831771656) (lf 1024065) (lf 1024065)) (node (lf 761931) (lf 8560172052492199690288) (lf 761931) (lf 761931)) (lf 16846315707)) (node (node (lf 123708011454623) (lf 139648580960286) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 738678309214519308) (lf 13490512007) (lf 13490512007)) (lf 1925349) (lf 3506487)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 1324114369164148775) (lf 139649252048936) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 114912455614601) (lf 6494019602851450667020) (lf 114912455614601) (lf 114912455614601)) (lf 7449944167)) (node (node (lf 7379454313395251101828) (lf 1179664) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 9298113881832055013440) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434573) (lf 7674638249566820237332) (lf 62127843434573) (lf 62127843434573)) (lf 16980418765)) (node (node (lf 88520417992845) (lf 112160789856286) (lf 88520417992845) (lf 88520417992845)) (node (lf 16577388711) (lf 1071979317867429924) (lf 16577388711) (lf 16577388711)) (node (lf 680007) (lf 8560081973902582349860) (lf 680007) (lf 680007)) (lf 1135043461982863588)) (node (node (lf 1261056275853262856) (lf 123158187999296) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200686117023) (lf 6272631650169745866760) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 8781587035567761784900) (lf 1728667) (lf 1728667)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 102266795671606) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 104463000387596) (lf 5302231115) (lf 5302231115)) (lf 66528037642281)) (node (node (lf 13624500363) (lf 100065222246416) (lf 13624500363) (lf 13624500363)) (node (lf 106114751766697) (lf 1004399483054063624) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843385361) (lf 792723705108496420) (lf 62127843385361) (lf 62127843385361)) (lf 132507192058063)) (node (node (lf 114909770817673) (lf 131952670539816) (lf 114909770817673) (lf 114909770817673)) (node (lf 136352328237224) (lf 1071972721602969648) (lf 136352328237224) (lf 136352328237224)) (node (lf 2023623) (lf 7674638259462424887334) (lf 2023623) (lf 2023623)) (lf 17114783927)) (node (node (lf 10671579283) (lf 136353133035596) (lf 10671579283) (lf 10671579283)) (node (lf 106115691323553) (lf 7674638242969750470664) (lf 106115691323553) (lf 106115691323553)) (lf 16980353237) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 15637749925) (lf 138551351017536) (lf 15637749925) (lf 15637749925)) (node (lf 14027432133) (lf 7231862345302922264590) (lf 14027432133) (lf 14027432133)) (lf 136905372803273)) (node (node (lf 918828891648401546) (lf 86871619387416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 1071979316256817164) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 801737501433020464) (lf 132505178546321) (lf 132505178546321)) (lf 13577312605488242360368)) (node (node (lf 1220629) (lf 1638472) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 16376291444) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368585) (lf 7674728333653995716650) (lf 14564368585) (lf 14564368585)) (lf 1121531563521933528)) (node (node (lf 105014166282383) (lf 139653010145376) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377182341) (lf 720654015100207116) (lf 125908377182341) (lf 125908377182341)) (lf 1585320401457315920) (lf 3326245))) (node (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128655344099466) (lf 136355548954736) (lf 128655344099466) (lf 128655344099466)) (node (lf 131405666967755) (lf 130851414065166) (lf 131405666967755) (lf 131405666967755)) (lf 16040943819)) (node (node (lf 927828394321764490) (lf 92369177608216) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 303125) (lf 122607493185586) (lf 303125) (lf 303125)) (node (lf 102762974726248130400632852) (lf 1071984265401319528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9224480056519836713138)) (node (node (lf 10268893331) (lf 136351656640566) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 6567680476157833232392) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 114361021104176) (lf 1007699) (lf 1007699)) (lf 16980599029)) (node (node (lf 123708011454609) (lf 9150404802561591132190) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177416278150) (lf 936836692819181580) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1990891) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 7822338313941447966760) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 7674611223571009454092) (lf 128107668906181) (lf 128107668906181)) (lf 16577798375)) (node (node (lf 1138699) (lf 109960827043856) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 8855355999663247949896) (lf 11611185293) (lf 11611185293)) (node (lf 44535523123217) (lf 8560145015501272629268) (lf 44535523123217) (lf 44535523123217)) (lf 1135039063198040268)) (node (node (lf 97316511015049) (lf 131951999451166) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 1004399485067329574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 8560090981101837107236) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1135043461982748884)) (node (node (lf 10268893321) (lf 112163608428616) (lf 10268893321) (lf 10268893321)) (node (lf 140200551833759) (lf 8781388844198808289288) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 127557308317776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 136351656640566) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 8560226075896518934540) (lf 15772278987) (lf 15772278987)) (lf 108807456308923179341512744)) (node (node (lf 9887652990688889487364) (lf 123154966773776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132504104607917) (lf 14966390792) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573321) (lf 1044925284241702948) (lf 123709085573321) (lf 123709085573321)) (lf 1144046262788374758)) (node (node (lf 7674566190327676371080) (lf 1409068) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1531963) (lf 14966734898) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 104464745218086) (lf 1777753) (lf 1777753)) (lf 13872496543863466164312)) (node (node (lf 12550627467) (lf 123159127523406) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 96766150443016) (lf 46734412161093) (lf 46734412161093)) (lf 778319) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 136352864600136) (lf 128104984289417) (lf 128104984289417)) (node (lf 14832738501) (lf 7231916388498450808846) (lf 14832738501) (lf 14832738501)) (lf 9150666052579048063176)) (node (node (lf 43432789811215) (lf 102264782405656) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213631667) (lf 14966439950) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855378520966094717072) (lf 1044931881311469616) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16175194289)) (node (node (lf 10182981044251920580612) (lf 1835104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 6124949611188743929864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711950553) (lf 114360618450986) (lf 16711950553) (lf 16711950553)) (lf 8523833403)) (node (node (lf 8191210140627843104910) (lf 138555109113976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276696404100) (lf 7674485122781442850828) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1013431976714764496) (lf 3309863))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131661) (lf 7084387493895012302902) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 855771900063236116) (lf 131405666967695) (lf 131405666967695)) (lf 16980517099)) (node (node (lf 9346855575561) (lf 113259898847256) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 122609506451536) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 6272640672762163413028) (lf 134704738771093) (lf 134704738771093)) (lf 8389599349)) (node (node (lf 10671546515) (lf 109963645616186) (lf 10671546515) (lf 10671546515)) (node (lf 35738356211743) (lf 81372987424776) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 134152230699056) (lf 1007643) (lf 1007643)) (lf 14093884496544902529118)) (node (node (lf 1008911880453079184) (lf 9371783745845017919518) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 6125057699778824273932) (lf 57729259986953) (lf 57729259986953)) (lf 6778560549) (lf 3522881)))) (node (node (node (node (lf 1409359877) (lf 3490127) (lf 1409359877) (lf 1409359877)) (node (lf 126455112851590) (lf 7600959372857044434988) (lf 126455112851590) (lf 126455112851590)) (node (lf 128107132035209) (lf 7010555458514021908492) (lf 128107132035209) (lf 128107132035209)) (lf 16040911047)) (node (node (lf 9597722763) (lf 123154966773776) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672361) (lf 8265069198701746569292) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 8781587009179482718228) (lf 53331750395977) (lf 53331750395977)) (lf 1135035764260307116)) (node (node (lf 114910844559503) (lf 1376296) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282306713) (lf 14161362986) (lf 12282306713) (lf 12282306713)) (node (lf 2023641) (lf 8781532974780047196196) (lf 2023641) (lf 2023641)) (lf 8523800631)) (node (node (lf 14563877013) (lf 131954818023496) (lf 14563877013) (lf 14563877013)) (node (lf 1144019871287689374) (lf 91268592222216) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8389402717) (lf 134155988795496) (lf 8389402717) (lf 8389402717)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 11879653543) (lf 109963645616186) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 130851279847436) (lf 44535388872717) (lf 44535388872717)) (lf 136904835915977)) (node (node (lf 9887797121270329483268) (lf 7527172381168909221904) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 132503030800529) (lf 950349690724188172) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085573265) (lf 792724804620124198) (lf 123709085573265) (lf 123709085573265)) (lf 1144045712696983758)) (node (node (lf 7674638256168252833928) (lf 112161729380396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576115755) (lf 14161576004) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 6567833617236861780010) (lf 5973385241) (lf 5973385241)) (lf 1693419988264484952)) (node (node (lf 10551960982613777399830) (lf 123159530176596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 104462731952136) (lf 117111747322053) (lf 117111747322053)) (lf 1827023) (lf 3359007))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1342130966025822218) (lf 123159127523406) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 8117504253868195217548) (lf 8781505941087655018510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9150666052579047833768)) (node (node (lf 113809185431691) (lf 113259898847256) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053390700723) (lf 950357387842568212) (lf 133053390700723) (lf 133053390700723)) (node (lf 696403) (lf 1044932980823097394) (lf 696403) (lf 696403)) (lf 16175145137)) (node (node (lf 954846693886673028) (lf 2080894) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 483373) (lf 7674476113383164837896) (lf 483373) (lf 483373)) (node (lf 16711884953) (lf 9002812845468741419056) (lf 16711884953) (lf 16711884953)) (lf 16980598971)) (node (node (lf 106113677910169) (lf 100066161770526) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912811079) (lf 6051198665889813790732) (lf 6912811079) (lf 6912811079)) (lf 1013431976446263456) (lf 3309867))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288703013) (lf 9371810782835944980538) (lf 3288703013) (lf 3288703013)) (node (lf 8781650092566125297862) (lf 6493992585651732906004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980467885)) (node (node (lf 44531361898505) (lf 9297978751853001097240) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292339) (lf 950356289404665892) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406084) (lf 91270471270436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028083)) (node (node (lf 12282159239) (lf 131953878499386) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705591) (lf 801728703729385480) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 134152364916786) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 3020234789) (lf 100066832859176) (lf 3020234789) (lf 3020234789)) (node (lf 57729796874249) (lf 7674584201973245181964) (lf 57729796874249) (lf 57729796874249)) (lf 15638241445) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 90119) (lf 90119)) (node (lf 1026915284316102788) (lf 131952670539816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 6494001588452941152268) (lf 114912455614661) (lf 114912455614661)) (lf 16443547813)) (node (node (lf 110512261243017) (lf 83572547584016) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292621) (lf 8265042170506912530496) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 6494019607249497178132) (lf 1712209) (lf 1712209)) (lf 16980517069)) (node (node (lf 44533509398537) (lf 102265185058846) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292311) (lf 950373881590972452) (lf 12819292311) (lf 12819292311)) (node (lf 778329) (lf 6567833613938326896676) (lf 778329) (lf 778329)) (lf 136905641205973)) (node (node (lf 10330573011789929414664) (lf 112163071557696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117051) (lf 1071944681372106760) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826971) (lf 114361960628286) (lf 1826971) (lf 1826971)) (lf 1148555359906676926))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 8265060173910305767468) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 9002803818478277361676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1908841)) (node (node (lf 11476787339) (lf 9150341744470226436112) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 1004392885984198664) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 134150351650836) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735787)) (node (node (lf 114909770817677) (lf 113260972589096) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711688345) (lf 1004407182319927344) (lf 16711688345) (lf 16711688345)) (node (lf 1827015) (lf 130852890460196) (lf 1827015) (lf 1827015)) (lf 17114783987)) (node (node (lf 1269787) (lf 116561923440716) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 93467615510536) (lf 175926223028272) (lf 175926223028272)) (lf 15101305037) (lf 3293453))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 97318121808009) (lf 139650460008506) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 10738581518) (lf 13758980293) (lf 13758980293)) (lf 136904835899593)) (node (node (lf 112711552868493) (lf 8265069165716397735952) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080969475564863632) (lf 1004407179904008204) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556881) (lf 936842191719497770) (lf 123709085556881) (lf 123709085556881)) (lf 62129454063665)) (node (node (lf 12013723795) (lf 1490998) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 15571083368) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 96768432144426) (lf 5973286937) (lf 5973286937)) (lf 16712114409)) (node (node (lf 105014166282395) (lf 131956428636256) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377247941) (lf 127552476479496) (lf 125908377247941) (lf 125908377247941)) (lf 12986944728738600517712) (lf 3195173))) (node (node (node (lf 79790579942186610048679940) (lf 3506553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344107691) (lf 131956428636256) (lf 128655344107691) (lf 128655344107691)) (node (lf 100949364644900102929465358) (lf 114358739402766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1925323)) (node (node (lf 113810124955783) (lf 138548666662936) (lf 113810124955783) (lf 113810124955783)) (node (lf 417813) (lf 116010289201200) (lf 417813) (lf 417813)) (node (lf 64327135043605) (lf 12751994942) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515)) (node (node (lf 2080579607) (lf 116560447045686) (lf 2080579607) (lf 2080579607)) (node (lf 8389140525) (lf 6051171642093026263048) (lf 8389140525) (lf 8389140525)) (node (lf 1007709) (lf 107763951239216) (lf 1007709) (lf 1007709)) (lf 16846250171)) (node (node (lf 106113677861009) (lf 6863008537417445982238) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503843527) (lf 765699906978791436) (lf 15503843527) (lf 15503843527)) (lf 1990885) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 1324114368224616454) (lf 9371765736944066543656) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 119311039013061) (lf 6567806579146423091212) (lf 119311039013061) (lf 119311039013061)) (lf 7047274535)) (node (node (lf 7379454317793297612932) (lf 100065222246416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234445) (lf 9298276011418640646208) (lf 11611234445) (lf 11611234445)) (node (lf 44535523155985) (lf 96766955749396) (lf 44535523155985) (lf 44535523155985)) (lf 16980418733)) (node (node (lf 97316511015053) (lf 113260301500446) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015642841239) (lf 1099000915631702052) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 8781442902787499622436) (lf 974919) (lf 974919)) (lf 1135043461982863572)) (node (node (lf 1261056275853246472) (lf 136352327729216) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911309471) (lf 6493992579054663139336) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 114362363281476) (lf 2056395) (lf 2056395)) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 105565330604086) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 7674728317161321299980) (lf 7181279307) (lf 7181279307)) (lf 62129453998121)) (node (node (lf 7453250302387237781643) (lf 102264245534736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390276241) (lf 1004407179635572744) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192721) (lf 801730904363253796) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735759)) (node (node (lf 114910844559497) (lf 136350717116456) (lf 114910844559497) (lf 114910844559497)) (node (lf 136352328237208) (lf 14161412144) (lf 136352328237208) (lf 136352328237208)) (node (lf 1630359) (lf 8560081975002093977638) (lf 1630359) (lf 1630359)) (lf 16577781943)) (node (node (lf 10671579275) (lf 138552156323916) (lf 10671579275) (lf 10671579275)) (node (lf 12953460897) (lf 8560081958509419560968) (lf 12953460897) (lf 12953460897)) (lf 16980353229) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 139650862661696) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 8781388847497343172622) (lf 114912724033677) (lf 114912724033677)) (lf 136905372803241)) (node (node (lf 918828891447050372) (lf 92369177608216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 14161117196) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 855780696961564720) (lf 132506252353681) (lf 132506252353681)) (lf 1657386792259289136)) (node (node (lf 46730922074131) (lf 1671244) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078618) (lf 5239505895649074839560) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885013) (lf 8560172049193664806954) (lf 16711885013) (lf 16711885013)) (lf 8523849851)) (node (node (lf 105014031999119) (lf 136355548954736) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276964864197) (lf 6051171644292049518604) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 123709890961569) (lf 3162407))) (node (node (node (lf 79791760605869320014209028) (lf 3391869) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 738678309751390228) (lf 114912858300559) (lf 114912858300559)) (lf 16040943787)) (node (node (lf 927828394321764486) (lf 100065759117336) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 958501) (lf 116011228725310) (lf 958501) (lf 958501)) (node (lf 102762974708232082422267924) (lf 15570567272) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007157)) (node (node (lf 10671562903) (lf 138550679928886) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244535) (lf 8781289765007005958152) (lf 35738356244535) (lf 35738356244535)) (node (lf 679963) (lf 127555160834096) (lf 679963) (lf 679963)) (lf 16980549853)) (node (node (lf 864779649745617040) (lf 9371765731446508404766) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1646665) (lf 1044923083876270092) (lf 1646665) (lf 1646665)) (lf 133056612319460) (lf 3440961)))) (node (node (node (node (lf 80273610948740) (lf 3408207) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005875298439) (lf 102266124582956) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 8560054939110678544396) (lf 128106595131529) (lf 128106595131529)) (lf 15638257863)) (node (node (lf 1006739467) (lf 112159850332176) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 8265069196502723313736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 9002866873271107174420) (lf 62128917192783) (lf 62128917192783)) (lf 1135039063198040236)) (node (node (lf 114908697059465) (lf 136350046027806) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953510057) (lf 1004407181648838694) (lf 12953510057) (lf 12953510057)) (node (lf 1777875) (lf 9002812838871671652388) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 88520954912905) (lf 113263120072776) (lf 88520954912905) (lf 88520954912905)) (node (lf 864796144299327646) (lf 90169080578056) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810525) (lf 130855843250256) (lf 1810525) (lf 1810525)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 138550679928886) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 8781587004781436207116) (lf 13893197963) (lf 13893197963)) (lf 136905372803303)) (node (node (lf 9887797105876965343236) (lf 136349106503696) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030833297) (lf 950340894631034892) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 1071946882005975076) (lf 132505178595529) (lf 132505178595529)) (lf 1080995317913796814)) (node (node (lf 7674638247921714299016) (lf 100067101294636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228341811) (lf 1044951124778221630) (lf 4228341811) (lf 4228341811)) (node (lf 6510288981) (lf 8560226090190170095654) (lf 6510288981) (lf 6510288981)) (lf 1693419988264583272)) (node (node (lf 837756402512576650) (lf 131955220676686) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 7231979435594699227144) (lf 55530505183301) (lf 55530505183301)) (lf 1040479) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 15637749897) (lf 116561923440716) (lf 15637749897) (lf 15637749897)) (node (lf 121509793800333) (lf 7674638246268285353998) (lf 121509793800333) (lf 121509793800333)) (lf 9150666052579048063144)) (node (node (lf 81605370651179753903570950) (lf 105563317338136) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 133602945163411) (lf 122606285127700) (lf 133602945163411) (lf 133602945163411)) (node (lf 8855446076609906966672) (lf 1098975076840013872) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192074417)) (node (node (lf 117108257235091) (lf 1966192) (lf 117108257235091) (lf 117108257235091)) (node (lf 532539) (lf 6272523563778688778248) (lf 532539) (lf 532539)) (node (lf 15101272217) (lf 127554758180906) (lf 15101272217) (lf 15101272217)) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 139654620758136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276964839556) (lf 8781289767206029213708) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8302034753247350751392) (lf 3162411))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020251173) (lf 8264979114614571089974) (lf 3020251173) (lf 3020251173)) (node (lf 113813078204559) (lf 1098966279941685268) (lf 113813078204559) (lf 113813078204559)) (lf 16175161549)) (node (node (lf 26939175854093) (lf 123155503644696) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680295) (lf 1728672) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206597) (lf 6494001601647080685604) (lf 134705007206597) (lf 134705007206597)) (lf 8121131093)) (node (node (lf 12282159251) (lf 112162668904506) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 738678308946083848) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 8560145031993947045938) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902398014)) (node (node (lf 8265006124671624741008) (lf 9371810767442782191646) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729796874309) (lf 6272631652368769122316) (lf 57729796874309) (lf 57729796874309)) (lf 1908965) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999046) (lf 8265042159511796252716) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906121) (lf 7231916387398939181068) (lf 128107668906121) (lf 128107668906121)) (lf 16040911015)) (node (node (lf 10403029131) (lf 131951059927056) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 8855365009061525962828) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 9002947938064399990804) (lf 62127843418185) (lf 62127843418185)) (lf 1135039062795190444)) (node (node (lf 88520417976457) (lf 100066832859176) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711606441) (lf 14966669354) (lf 16711606441) (lf 16711606441)) (node (lf 1777815) (lf 8560226089090658467876) (lf 1777815) (lf 1777815)) (lf 16712130803)) (node (node (lf 10805780617) (lf 136352864600136) (lf 10805780617) (lf 10805780617)) (node (lf 1144019871287656606) (lf 6494019600652427411464) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 6241820749) (lf 3293449))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 116560715481146) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249052440094493458500) (lf 134149814779916) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 136904835915945)) (node (node (lf 95117487743115) (lf 8265042144118633463824) (lf 95117487743115) (lf 95117487743115)) (node (lf 132504104607889) (lf 1004392886252634124) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595473) (lf 855775199403425830) (lf 132505178595473) (lf 132505178595473)) (lf 1974385)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 14966882372) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 7010555475006696325162) (lf 6510288969) (lf 6510288969)) (lf 1693419988130267224)) (node (node (lf 10551960982613777399822) (lf 131955623329876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 107761266884616) (lf 125907840344261) (lf 125907840344261)) (lf 2089183) (lf 3440927))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (node (lf 1342130966965346314) (lf 136353267253326) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1695823) (lf 104463134605326) (lf 1695823) (lf 1695823)) (lf 9150666052578913616040)) (node (node (lf 87420906365063) (lf 116558433779736) (lf 87420906365063) (lf 87420906365063)) (node (lf 133053122240658) (lf 9932791828) (lf 133053122240658) (lf 133053122240658)) (node (lf 1745107) (lf 1071954578587369522) (lf 1745107) (lf 1745107)) (lf 16174948529)) (node (node (lf 116558434312338) (lf 102266795671606) (lf 116558434312338) (lf 116558434312338)) (node (lf 1024059) (lf 8559919828922833928200) (lf 1024059) (lf 1024059)) (node (lf 9150593986187708924056) (lf 97868346441776) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 17114816755)) (node (node (lf 123705863954585) (lf 102265185058846) (lf 123705863954585) (lf 123705863954585)) (node (lf 4899528711) (lf 6272559594774731063308) (lf 4899528711) (lf 4899528711)) (lf 843877) (lf 3211569))) (node (node (node (lf 110510650499205) (lf 3473791) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 8855337977568157040698) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 6567779561946705330196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15772262573)) (node (node (lf 44533509398543) (lf 8265096191712208519192) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388647) (lf 1004399484933111844) (lf 12282388647) (lf 12282388647)) (node (lf 8117540287063797563540) (lf 6494019616045590200356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641320661)) (node (node (lf 6715326495144419672198) (lf 136351925076026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705567) (lf 855771899257929736) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 7674728344649111994430) (lf 2056413) (lf 2056413)) (lf 140204578889919)) (node (node (lf 10773348923201055662084) (lf 102265856147496) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 99135754527527676485877828) (lf 8560027917512914272268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2007269) (lf 3342661))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3490121) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125355601207428) (lf 136350717116456) (lf 125355601207428) (lf 125355601207428)) (node (lf 128106595147973) (lf 8560036924712169029644) (lf 128106595147973) (lf 128106595147973)) (lf 15369543845)) (node (node (lf 6198790635083801870468) (lf 86871082516496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 8265060184905422045248) (lf 11879686315) (lf 11879686315)) (node (lf 44535523156041) (lf 93468420816916) (lf 44535523156041) (lf 44535523156041)) (lf 16980517037)) (node (node (lf 10035389090457605750792) (lf 105563719991326) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16577454263) (lf 1004417077119418404) (lf 16577454263) (lf 16577454263)) (node (lf 974937) (lf 7231916400593078714404) (lf 974937) (lf 974937)) (lf 139104664461525)) (node (node (lf 1261056275853262868) (lf 113262583201856) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691372703) (lf 10738532360) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 127556100358206) (lf 1728715) (lf 1728715)) (lf 1148553160883421374))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 8265069181109560524844) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 96766418878476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66528037642341)) (node (node (lf 13624270987) (lf 9297915697060171284496) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 1004393985495842824) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 747687708834709540) (lf 62128917192777) (lf 62128917192777)) (lf 132507192090831)) (node (node (lf 114910844559501) (lf 116559507521576) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711491737) (lf 1044951123838697520) (lf 16711491737) (lf 16711491737)) (node (lf 2023647) (lf 134151425392676) (lf 2023647) (lf 2023647)) (lf 16577880247)) (node (node (lf 2080595979) (lf 123158993305676) (lf 2080595979) (lf 2080595979)) (node (lf 12953575601) (lf 6567833598545164107784) (lf 12953575601) (lf 12953575601)) (lf 16980386013) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 109964048269376) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 6125057700878335901710) (lf 112713566560397) (lf 112713566560397)) (lf 136904835899561)) (node (node (lf 774698310208405636) (lf 8855364976076177129488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564830864) (lf 950373879980359692) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132506252353737) (lf 1071950180540858410) (lf 132506252353737) (lf 132506252353737)) (lf 1657386792662138960)) (node (node (lf 12013756563) (lf 1523770) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 15973638254) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 8560090984400371990570) (lf 8120901657) (lf 8120901657)) (lf 16712114393)) (node (node (lf 88521357582479) (lf 136354475212896) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747289221) (lf 130851011411976) (lf 117111747289221) (lf 117111747289221)) (lf 1585320401457348696) (lf 3227941))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128654404575370) (lf 138553498501216) (lf 128654404575370) (lf 128654404575370)) (node (lf 100949364644900102929432590) (lf 8781695092272004923406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1925291)) (node (node (lf 711647915559436422) (lf 139648178307096) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 958515) (lf 122607358967856) (lf 958515) (lf 958515)) (node (lf 102762974726248130400632900) (lf 13154648132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880243)) (node (node (lf 3691192343) (lf 123157516910646) (lf 3691192343) (lf 3691192343)) (node (lf 1024045) (lf 6124958618387998687240) (lf 1024045) (lf 1024045)) (node (lf 761883) (lf 8560226095687728234544) (lf 761883) (lf 761883)) (lf 2072701)) (node (node (lf 123705863905425) (lf 7084369466302363254814) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893165191) (lf 792721504743063564) (lf 13893165191) (lf 13893165191)) (lf 1925351) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764806) (lf 7379535391378320605224) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 128107132035269) (lf 7010528436916257636364) (lf 128107132035269) (lf 128107132035269)) (lf 7449927719)) (node (node (lf 7379454317793767399558) (lf 102264245534736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 7600977402648716738632) (lf 11879686309) (lf 11879686309)) (node (lf 53331750412361) (lf 9002812830075578630164) (lf 53331750412361) (lf 53331750412361)) (lf 15369609389)) (node (node (lf 114908697059469) (lf 116558836432926) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642742935) (lf 14161313828) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 9002803831672416895012) (lf 581655) (lf 581655)) (lf 1117027414004498644)) (node (node (lf 10268893333) (lf 138551351017536) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866551) (lf 7231862342004387381256) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 127556503011396) (lf 1663131) (lf 1663131)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 123157516910646) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996939) (lf 8560172032700990390284) (lf 5167996939) (lf 5167996939)) (lf 66527500509225)) (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1044957718224109576) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573325) (lf 855774099891798052) (lf 123709085573325) (lf 123709085573325)) (lf 140203773485263)) (node (node (lf 114910844690577) (lf 138549740404776) (lf 114910844690577) (lf 114910844690577)) (node (lf 136351657033880) (lf 14966718512) (lf 136351657033880) (lf 136351657033880)) (node (lf 2023575) (lf 9002803832771928522790) (lf 2023575) (lf 2023575)) (lf 9372063017957968363702)) (node (node (lf 12550660251) (lf 139651667968076) (lf 12550660251) (lf 12550660251)) (node (lf 106115624206496) (lf 8781442887394336833544) (lf 106115624206496) (lf 106115624206496)) (lf 1135030266232471756) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 11879653513) (lf 112163608428616) (lf 11879653513) (lf 11879653513)) (node (lf 14832771277) (lf 90169483231246) (lf 14832771277) (lf 14832771277)) (lf 132506789159081)) (node (node (lf 918828891648401540) (lf 1245208) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7717969971) (lf 14966423564) (lf 7717969971) (lf 7717969971)) (node (lf 8855446076609906966728) (lf 882802294725836848) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16175194345)) (node (node (lf 46730922074117) (lf 1687630) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004372998013082) (lf 720652915320127496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 107763548586026) (lf 14564368537) (lf 14564368537)) (lf 8389615675)) (node (node (lf 8191075032088930599054) (lf 138554572243056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 954875284611965060) (lf 6124958620587021942796) (lf 954875284611965060) (lf 954875284611965060)) (lf 123709890896033) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 138555109113976) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967751) (lf 792721505279934484) (lf 131405666967751) (lf 131405666967751)) (lf 16846250155)) (node (node (lf 927828394254614662) (lf 102264782405656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 958485) (lf 122608298491966) (lf 958485) (lf 958485)) (node (lf 121510599237829) (lf 15973220462) (lf 121510599237829) (lf 121510599237829)) (lf 68727329415253)) (node (node (lf 10268893319) (lf 139650191573046) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244511) (lf 78074452492296) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 9003083061446384140336) (lf 1007691) (lf 1007691)) (lf 139105000128732)) (node (node (lf 1008894837821472912) (lf 7084387480700872769566) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259987013) (lf 1071944681640542220) (lf 57729259987013) (lf 57729259987013)) (lf 7047258181) (lf 3473729)))) (node (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 100066833784966) (lf 105564659515436) (lf 100066833784966) (lf 100066833784966)) (node (lf 128107668971721) (lf 93467883945996) (lf 128107668971721) (lf 128107668971721)) (lf 15638257831)) (node (node (lf 2885787659) (lf 113259361976336) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 8855365006862502707272) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 8560172037099036901396) (lf 53331750412305) (lf 53331750412305)) (lf 1080992568731861164)) (node (node (lf 97317584773263) (lf 138549069316126) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953510041) (lf 1044957720237375526) (lf 12953510041) (lf 12953510041)) (node (lf 1827033) (lf 97867541135396) (lf 1827033) (lf 1827033)) (lf 8523817079)) (node (node (lf 10805780629) (lf 116561655005256) (lf 10805780629) (lf 10805780629)) (node (lf 1144019871287689398) (lf 6494001586253917896712) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510321749) (lf 134154378182736) (lf 6510321749) (lf 6510321749)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576194228362) (lf 114358605185036) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 132506789404873)) (node (node (lf 9887797121270329483274) (lf 138548129792016) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 106114751733905) (lf 116009215295500) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858284177) (lf 1098968479770247204) (lf 114912858284177) (lf 114912858284177)) (lf 1144046262788374734)) (node (node (lf 7674638256168252850316) (lf 102266124582956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341803) (lf 1044957721847988286) (lf 4228341803) (lf 4228341803)) (node (lf 5973385289) (lf 114360350015526) (lf 5973385289) (lf 5973385289)) (lf 1693419988264583256)) (node (node (lf 1302559) (lf 136353267253326) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 7674701293364533772296) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 778271) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 123158993305676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758931085) (lf 8560081961807954444302) (lf 13758931085) (lf 13758931085)) (lf 8855486620552901755048)) (node (node (lf 9961593089371192508422) (lf 109961363914776) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133603213598867) (lf 950349691261059092) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609906933904) (lf 11812470832) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507191877809)) (node (node (lf 117108257235077) (lf 2031736) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362559533) (lf 6493884492663606050824) (lf 4362559533) (lf 4362559533)) (node (lf 16711885001) (lf 134151828045866) (lf 16711885001) (lf 16711885001)) (lf 16980599027)) (node (node (lf 8191210140077751713934) (lf 139654889193596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 78074720927756) (lf 1630279) (lf 1630279)) (lf 1013431976714764448) (lf 3195179))) (node (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741897609229) (lf 9371783759039157452854) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 10738630676) (lf 131405532717199) (lf 131405532717199)) (lf 16175161517)) (node (node (lf 44531361898509) (lf 136349643374616) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503578646) (lf 1826976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 7674593222366639472676) (lf 121510330671253) (lf 121510330671253)) (lf 68727329300565)) (node (node (lf 10671546503) (lf 116560715481146) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 747685508200841224) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 9002866889763781591090) (lf 1827037) (lf 1827037)) (lf 14093884496544365527102)) (node (node (lf 1008911880453030032) (lf 94569274638376) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120437257) (lf 6493992581253686394892) (lf 44535120437257) (lf 44535120437257)) (lf 16443580645) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375686) (lf 8855337969871575646252) (lf 126456052375686) (lf 126456052375686)) (node (lf 8560262142083443769540) (lf 7674638245168773726220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781927)) (node (node (lf 11476770955) (lf 136349106503696) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 8855446073854818779212) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388905489) (lf 114359142055956) (lf 44535388905489) (lf 44535388905489)) (lf 1957999)) (node (node (lf 97316510998665) (lf 102265856147496) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711606425) (lf 950357389721616432) (lf 16711606425) (lf 16711606425)) (node (lf 1728711) (lf 8781587017975575740452) (lf 1728711) (lf 1728711)) (lf 17114800375)) (node (node (lf 14563942553) (lf 138551887888456) (lf 14563942553) (lf 14563942553)) (node (lf 1144019321196298398) (lf 7231889363602151653384) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 8389369941) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 123157785346106) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 6493920524759159963662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 128108608430249)) (node (node (lf 112709673787531) (lf 7600977371862391160848) (lf 112709673787531) (lf 112709673787531)) (node (lf 864788446778294416) (lf 950356287794053132) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085556937) (lf 936839992696242214) (lf 123709085556937) (lf 123709085556937)) (lf 62129856913489)) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 14161674320) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967257) (lf 7231916403891613597738) (lf 8120967257) (lf 8120967257)) (lf 136905775554793)) (node (node (lf 10551960982613777367054) (lf 136353669906516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 8560226073697495678984) (lf 112713432342661) (lf 112713432342661)) (lf 1826975) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 123159530176596) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806735) (lf 8781532962685419290638) (lf 61028331806735) (lf 61028331806735)) (lf 7449960491)) (node (node (lf 113809185431687) (lf 123155503644696) (lf 113809185431687) (lf 113809185431687)) (node (lf 133053390676114) (lf 14161182740) (lf 133053390676114) (lf 133053390676114)) (node (lf 1990867) (lf 1098976176351641650) (lf 1990867) (lf 1990867)) (lf 1085498367650955440)) (node (node (lf 116558232961156) (lf 109963377180726) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389091373) (lf 76974940848136) (lf 8389091373) (lf 8389091373)) (node (lf 778333) (lf 104465416306736) (lf 778333) (lf 778333)) (lf 17114816747)) (node (node (lf 106113677910161) (lf 105563719991326) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893181639) (lf 6493920523659648335884) (lf 13893181639) (lf 13893181639)) (lf 1594336947366314084) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3506559) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702989) (lf 8265096210403906191418) (lf 3288702989) (lf 3288702989)) (node (lf 8781650092566125297806) (lf 9002749779680795328532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980517093)) (node (node (lf 26939175837705) (lf 92369580261406) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388631) (lf 950357388916310052) (lf 12282388631) (lf 12282388631)) (node (lf 9003002018649834406036) (lf 7674611236765148987428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576213)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 882793497022201864) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810587) (lf 8560172060188781084734) (lf 1810587) (lf 1810587)) (lf 140204310388927)) (node (node (lf 95119098552453) (lf 109962437656616) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135164195684672269221896) (lf 8781388846397831544844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1876165) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p27488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5e42e87369be337c43ef4f159d4a216a789c3d9105321dc41485129e231c9439485ec9e1f3aa41d24f0d8ae63a8227fc54f09fd3c2e2dc84c70aa2174a3f9c7f50fe53c2643e881990aa2062783c7550f053c1602f818a9e071c646d84f01870a0eba77fc7751d4e171a77ec4cd0bb13bee2df83911b653be62a18ef78c521cea2e1c53d094e170a77ac4df0b253bce25e84809de3169426185d29ddf17ec1014eeb8b7e3baa776c5270a5e3bae1c18db29dd316ac27f4e4f89ba393a773ce9d02ca21040dd87c18fea1f02772c5a5098a1752771c5910edd3b861768d169dbf1ef417b87e190c21f8276ec8391db721843da4ed98df23a4a76bc7210e3a17b276ac5a71da71d6c3b74ed18fd61fc443b883f0f7620f40dd85670b8d3b3e17388770fbe0bda766c5bd071607442c887829d9715042d881a9012206ea764c4730d693b1e3af875d0bd93b16018815900260332761c4df0eba1baa760c5bd0ec20e443c44ebf89ba13fa75ec3bb09f53aee2fa86949d73137427d4eb7907e20f275ac6610d9e39826e0c14305b102466e08186811f023c00480909d67169c3b74e2d8c2217d47164eb18e3e16f437d87010eaa1e04757c6a50d5217b2747c5b51d1d3ab62df838702f20742747c5c7106a21dc3dd88751d1d3a6e2dc8e9a9d5706b406c81ce9d2714ec26d8e928fcb1fd43f24ea9907a20fc3f8481f89b614ec0b28151030e1ec43d9887710de1eec40f81bb0ace13aa753c8351d4b21dc43a4ea3835e16fc6d9834d02e605e416e4ea18b6a1c6c1bf87749d3f0e340bc8db29d3b15042e34e9b8a9a168c2eb4e8b8b723a2a74cc3df084d21b6437886c9d2f207c400c86f1001208643088209d2b136c29a84eb1b9e36a2749c4eb030e3a4640f886f0f653a3e0dd85110ee93a363b0871f0b7a0e143c14e8b8aa63a0a744c6110f013a1e06981069d0b1bec38085ec8f7f20fc3df4e838b4e175a740c7371cff20f441f88649cfb1eec43b87ea8d3b16e434e4e7b804e07f273cc5a9077613f273bc54703151f3603387cd10d21e6273ac6210c3e14c2739c66d0d6539c63b08e6f8e561e0a715c6211c5538a6714830b1c9b14c43108e4c9c53086419587211c5139b62f38e6b8096086a734c0310199399e43287b7907e1eda732c5f50ca9398e2fb86549cc317d434b4e5f8cce027c14682689cbb187435940cf8152164a065c0cb0016033a72dc66704c908f636d85f50c2e08f432a4e598c061c2a72bc0e7009e14c22e8c5190a36174272ac7550edd394e30886b29ca3026412d4e4f8b4613fa726c0570435392e05282669c9316ac3b744478b26368422380cc9c0338043e14e478dca0b723fdc8330ff5391670b87c29c87033422484590b2539061f084269c7f00c40ac4e3d850a38ee04f82629c730e9c1634e3787c6005205cc0970171096632f82589c6b025407a80b29c671af43494e318a9614c2717cdd90cad38b636786569c57015c10e4e298c4214c26e8c0391ba1389e33086949c4b06cc0d880148f4321ac3d04df190ee216a3ecc7d90f1e37c2711c5eb0d651e2e3c580069c4306c41a6478d8f1a001a70fc6010d29387622b83d4888b114c22285928f73062c3cbc7970f71386e30886568fef184432a47d58faa21a43fb4e1980a2086a421c5df0f9e21ac4214e1790d21f323e8c03b0c0e081a3c7c78f0fa1385602984791c27186c1f54e118d26383e33186650b25383630286e50412003416e4e0b8f9e1f5e43587d6846f08dc705820510b317842f188589c170024005821b1c13179c1334e078cce099a702c03b0c0e0f42701c03b0c0e0f4a700c8690fa937fe333869690b3086c00782668f4b20cc3d247f98f4621643fc4dfd8dca0b7a6fdc03b0c0e08123e3c8590f8d37e633880ab04d137de0528df58cda099a6f9c2d905b600342f282088d3b168c2a485d48d331a642f1869c9be3010c10647ab8f5603b643b87ba81d703ac00780ec9bdf1b943874ded85f60cb26f5c0411443183410649f993f218b45104de98bda1aac34b4de78cc211242f686b1086d37960528de38cce09aa6f0c61d0cc21aea50ac7170e7620161d2885f10c21fb22e8c5b90ba21e042c6847a8f2b09c419c8a148f27218c43287930f2a20143db84010a1e06226efc855100919762dc85510992175232dc65d0bc2196a5c8c22b04462e426eec5b90aa6175a6edc5b9095e10c423e4dc98b7637226ecc413080e14c2562c66d0d692b0e5618ac50a61375e33782669bab0d443b2c7650ec617b26e9cdbb03ae10a60d68014884710a428c84229ba313e430183d48cd319ac33485929b9f20dc6e6c86f103d02b60d680ac887f10ac21f4dcb886a120a3bec5bd0a621df42c9481b8f2a206a6e4c3df0901371e3b087849b8b16e425f85a50ba51ae6336826a8d6f1ae42f386b69b87062c6e0c7bb10ee1ec26dfc72b073536f63ba87bf107e21fa1a5c6710b250d261a58591069136ee0b981ab03ad36e633c8db78d1617b26dac67b0d1a17b26d9c1af03a136c616682f69b5f059c0a881889b5b151c39b4dab86e6369a2afc1a300fe0caa282c4db0a0a157c2754da98b6214d42cb85c69b4f05a40dd4da58b6212b42a085ca9b4715042e14da1813a02842c94259866e09626cfc14305b92d666cf8021003a2d626cfcbf900322e3a6cec0310191) (ReplayFast.packedGroup 6 0x17f434a4fdd8a5a11f27edc2bb0106193c09d8139084600d404d80cc9fb3154c2ed486f82f621ba7ebc5530ba5373e6e784e69fab020c2ab86511f49203e1d984e9087a203c4114fd389d2373441b85c490371184363881b10ad3f460b980149f9f1c5c3a687749f9b15042e54fcb8c060f4278fcf1f09cd1c4e218847a8e1b1c4c2f2870c9f9314ec378859f1e2f13ac7498dcd0a223c5a7e3c75306f236f27e2c5f103f93f0e0b981489f833a5c1ff45df8c3a087a003c0070bbd3efe39587829f7317e41e841859d2206127dacfb90e651ebe4178fb51f6e0ec437685028f171e2c3d74fbd8076181c1044fbb9cfe172a7dcc50d07f93ede314873c9f6b3df4417862907fa143439d4f978eaa1e027afcf970f013bce21584609da300e41e84e959d2213a273dc4430b2537ae35184609bd317e41e6478d80360534033878d0f35379e015802f09f9374e0bd8daf809a14c25c8c3c51d7121de2d185d290df05d400a486b891610f42308813101115c62d9857089f7137427d48698cc237a22d8c5b11da102860508de68f2715143c948618b7e374a42fc2a31ebd21562cb8e94903f16dc40f484d8a7636ba422c5bb1de520fe2f98e7a906708a45c84831845a37aa0dec5b70379172e2d885ca89db136c27644638b66118a275c4db09d5139e26d84e68b9316c42e447758b6a1dd20e0c5b7038106e62db81b8837f16dc0df47778b6a1dda3b9c5b50ee51dee2da877a88cf16cc23344618b661182232c5b308c920b641f882c900f20fc403478d90d61e323e2c86b0f89203e42a880e90572184415482f90c2217a405c86f101515d643b85748fd31fa442647fd8fd21ff23d4c8330f511e76419879c8f1721a43c547a790d21e9a2efc8450bbd15d641885748a2720bc289482b9056144a416c82d0a253cde3a981a91e6d170e2d885c29f6705a40ddc5b7037517162d885c49f631b940a282ff05b93af62a585a91d791de62da87789b5b1c646d64dab8b6e36aa7a0c5ab1e813a262de8e889dcb16e47724faf83d621ca741c5bd1d053eb630e8ac49b8f16f46e34dcb8b76372a375c4df0dd5052627081488bb316e42ec45d78b72175a2eac5b90ba9174e2dc85d28a07137428144fd89ba13f2280c4dd0a0111f62dd847c8bb716e42ed447f8b7611fa23dc5bb08f512062dd8480890716ec24147898b7a1e223c0c5bd0f011e162de878483ab16fc0ea41cf8b7e073a6d9c5bf1b6507462df81d083a716fc0e947838b7a1e0a3c3c5bd0f0d3bc62a88ef09e670e347994fab8eaa3cfa792c3891e493b0e3928ec2846f0a0c11b4dc58aa237126ddc5bf1b753ea60b581a283af16fc0eb4fa787c214c22b8c1b90ae2118a7d2c3df096e109a6d1c1670a8216c40c58edd1b453e8e2a08da90f731ee44204ecb82ca3b2a7d0c64b0e953e7e75580149f3b3c5439b4f9b8256023a7ccc5e90ca93d0626e87071e813a263948e889f2f1c1c37f8eae9f2b1d547374f6982a23da27c9c6731e213e4630986589ec716ec1ef85309d5716fc7554f5982ce3a4a778c5b90b4a12fc2ea4e9d8b72155c26385da90073d644014811907e204241ec5b91de120061ec843f07fe200440547b58b623a7441e8839107e218443287b51ec53e3e78f87389ec7151c031862f1ec53e3604084209f1705b477d45c78b62171a7c4c7190e6d3e1e0c58e670e753e162db816503753e0e205808e9f03052c75f4f7f8eb21d5c2f64f7d90c2200a7bdc5ed1d0a1c743a54f798cfe3de27b1cf6303153de633985ec9eef169c7854a25890e28927bac73b10b621d643b85b510ea1dd27b9c5b91d053dc673f873a9edf1d4c2da837b0e361dd2747ce8f0a12141c6de4f6d8e321cea737c5bf072639ba7b5c8130ffd030e061801489d3136c27444fb89f63af41e086969ed31bd47494f678b72175c2e98f65899a07b273ec5b71cf93d8e288873a9ec319847884f5f8c5635b250fc62b0c5e287a200c3d908013d763668f5b90be3d6643088509c931c0c7244ee98a9a3ba27abc2a307493ce62de871f0f021b3c3a547bb87660ff23c8c3770e2e16dc0b285471e721eea003c00710661e42773c5b71dcd3d561a481b31be93d4e2fa85ec9ea305940c344ff89ba16ac27f4f4f8102132c09c4f4d80ba062a6d3c5b706fe369a790c5bd1e413d2e1528cd69e931564040813b0272026c0668035006210847a3c52d03453d160cb8c8c8feb1cec3518f4510c51eb63fa87ac902721dc409418d8b4e16e40ee85550bad060e0c6850903053ba626e8ee89d7b137475e4e7989ba39e27a2c6cb10a721544294f438e4218d43a54f41878213ea79fc5bd0e3e1e0a774c7031dd13cf63ef88349e771fac1d24f3990ee1fac42d87b1074a1cec11a818a9e6f0df46dec5b51b793ca62a38f289e6b3c7c39b4f338b7e05e40d781d69e6310c42c94f2f82aa0052796c73705de061a795c53f1b521bd47404eff8b62166c3a68efe8f771eec43a81bb0ae61dd2412c59f10493ca60c38e670e6d39c61c085b91ce120963a684db0a721bc44124f2782ca3a4a6decdbd03753c963958f078b7a3c1a791c57d0afe0d3274fc5bf1d3d3c861c78e709cfb06ec73e83a49dfb11cc07548738b723bf2412c4eb104a20fc43987689e3f373442e4f1d80f201bc00a4f1b89b60ecc2734f199be20bda3efc8770fbd)) (q (ReplayFast.packedGroup 6 0x37ae4df815120b932764ea8f59122916ce1d983fb0b652b7624e842b07b237aa407c49d0856203a287c50f0bb122662d290e88f270ecc64c473989761762287c5a70e1a32721f7c321119e0c542a383ef21e225944de81670a1e1bb437989c10b4e3b4c8508977132e18a439c8e5513851ce638c90a51be21cea287c31521e225940b3871907de26f419185470f2622642eb90a10a3614744cb86290e72216c3ef90d90a1e243c80d8add1385406e783907706d63c0c4bb4add8e320dfc17282f68a1f3d64775850e9133169c86c4793862a0c8c86f83ef21e222644b281670e3226f480d85a70f2522662da85b713863d6448747938a8e17648508485132e18a439c885b0f26017c44c84bb13620f6456e8828a1e3437c0a88c76a1df059c0b28902a0bb42842ca8e92a0371c346524fc18e321c5c4b74f599326175c766c51b0a3a3b32650d05d0e7531d62a884c9084d264e2bf857d0716406c44bc38b0f0516ce64c8de919410fbe1f789508a1f25dc85289c287df429c87383150dea05441f7895f1eb2264a1f7c1510dea429c2a390df06460c5463a85a70bb23ebc59884850a1e16cc02f81890f66373486583ef0e3225822d9c547111a225c38c85b3219d143e287816712c222341d990cb00be3f0263ac70d18e93c4e2d98f12a14f169485350ed8992020c2a88426a1d7154426485da9f1f14e47c784eaa1d313142ec50e78aa2131c2ed4f359e6a139a86ec16921b942c60a890b0a1cb17ac34b50e3886e164a870c7bf0fc531b61718c6ca1bf0c840ae50dd86f23c0a86dc59f1d2543663868cf0812305a40488fb28f8f1f1c3d14c0b9bca0a525fbc64f0996108a5facbf504f609d41408c0a97eb2fd45fb827919f92fd6138827f17e9435e09f817ca1ab00dc869c6050411434686889db06fa28aa868c37b06fe2772793c5971e4d23f629f88fca19f136c1f7881d104e3734414879710ba06241f98738a0bf05940488f8489db00e41ea43f19e2a1cea1f7c4db0a0a13b41f881890f621e5c414886707dd0fc61f883f920bd43362b285c691fb14e42a388fca197167427550c98c2a184c29850c78b2e14d486250af8e6e36b429c88fc9dc309d413d8d449af735ec1738ee09af735ec6934cb7a15e32da862c71b213342642e250af85ce42ba861c601052608227acc59d1eb143062df85bd073d42fe0b38f0299bf059c0c34cb7996e337a85ec1871dba171a85dc6f50b3a4092274c3b309d13a863a686f31d4142e63798f9d8e9a3e743ba50b78e6e42d673f85c4a167151c4178edb0e7614440c34ed98016099a4f5c59f0df23b64749816513d542c62cf8ed8996f0b8c65b50af85da32b2598c4b90bb12c068578b3105da2c02857c2e705c62c32856c28d1c0d2cce58882e3166542ae2b385651b7935ee1718d7aa15309842f647e58fca2202853c4c30bb142961bd8f02a1471f8c3db8186a14315442eb509f87f2339a84ec7191f3a3dba84dcbcb16c603fc6205089a112107a84cc8751069058602e818282bb0584006815ca12f1bc439b4ed982ce3b6283bc755070a41dc76950958a6e203a849c033018d424605280149c3f199c70f508f8af6174a6f7c5fd1bdd423604f8266a007400c41a508b85ee1f7c3d85089805e0f523d6c6f30e6d041e42087ad020d421e2cb85c4a10b0ea47d550838a5e075a7fcc05f0c523fe2840c379035220d40768fb2a0ff19c40558266a0fb05940a881871d261ec42b380ed1b4d3c3643d8f0c9d1f06a41be87531d1d41ee0198208a0f31c5c39b46498c7e19242f650778bfa3c1c83acf610f0941ce2fe870ea0e317f4837c6610bd941b6315873c8373034c0dc50238352408a6d1c05d1b451ff63fe87caa0d735942728c8ca0d31ac435785eca0cf17fc1e850658e321ce2830c6290a861c5c21583d90d461184830881687d70fac2984fc782d23f1a408c81110fd418e7c784e6a0c320bc39d505f8e6641764168864a0b720ac43d50598bd21c2a82bc603079941564328eb70b8d414e342867f07a1414604d80c6a09f20bc39b504d8ec21e22825c3df08f53ed64178f7d1f69412675b85c89f2719fc7c950478a3614bc0d1504587b23bca821c5970a6a126c1d98fd2a083037c00a442f8bfe0f4a216c051043d001e217842d000d40fe3aa903d8e3e1e0281cc5bf0a56147c81c503b85a61baa81cc789038a164a81bc6470bd940d630383d4a0671c647954819903220ea818c4891de540be1bc81a91f6540b634f8788a057198434b502987621bb475c50278726074243ec81910fa1de2812cf3509d5408e1be8f84a04300d41e8501f8dd2367a2b8cedb0ae140766e684eaa03714bc0e850198b3e054437c84ea8427084c3968622a02f1cac1c987889f8f06a47e3501587224042809c01102b140463b08782a01f0544749500d830e144439b500b8062031a804ce910305401e2b78772a00b15cc3ba500381da3a94786cf0d1b4d400637a81511e5121de2a488769fff17b4353c4330d4e11ea7fec7170ee50fbe1f787329ff70d1c2c94ea19d423c546d64ff99fc6399c7b64ff7835e075a7fac01302b13fce2f487089d2f3a5c27345718f7a205c2b84ff18a1e0ffa7f7c7531fdb1c5c3ba4f818dda3e027f5c66908ee10da7f4c3df08f93f9e7a18fe59efe1dba7f1c16703153f8638b8efe9fbf) (ReplayFast.packedGroup 6 0x2842636c2cb0ac63c8c2d58f070e521d543c28fab1e4a31b41d783ef065e065c89f8e652286450489d821905ca324c17a8c82a2770b2c791895d05ca44ea8a1c97b059a25a28a0d1271eaa18ac166891ca27f1a1c8974c6d8596158c79185ab0eaa1e1489782830d72002c009815f075a31b289dc335192528ce5198562a25312bc2e9512383d23dca88fc60504053d56315891e94670d6c2d5859514660b2c1368f551e0e1c547d58f25224644dc15b82bd05ce0b944bb891f223e25ea891cf251f561d543c282cb04da3d542d5835b224216b489d91291e0e0fbc136912f04da0cbc1d69123227b2f9413a8be2a2530ebc1f7832f032e44a289dc88f016225d2894c2e517c128ce7d58f2514660b2c1368f55225144e60198200a26f0ebc0f28f6187de0cba2b1cf070a361d543c28fab0ac644cc7b04f558eaa1e147aa834ca2433c1c290851b0eaa3eac2de80cb0b5a44842b151358cc2180478851338b561c1c2ff8eb8a2630cec66450b5a16a1cea897c66d04c944b61168cf4a25714fc3158f710b8d44a67d582cd1481449e4be82cd12d54496009815ea24714bc28d8201005a00dc0d151219b4200c4063511f8c563e3a88ec0e10d69446e3008202885b187421651198c261cba88bc41f04aa108288ac53f0b8d3d7e3aa85ab1ebd444e0a58e78a2231e143c387291d8d443e2cc85c4a21b166425085c481cb03940718014a217391c1a65109806a4412883c0f91889441604d80c89fc71504254805f0b963b747f15103806e00ec27e51018bc61ad287fc21f0e5218743c450ab82d21c6429f837f2156400e80185c69ebf3d7c3b74fbb9ad604946134811905e3b6c4084ef78a7e129c7dd8ef6a1fb0d241a681b304cd43ee2a38186a1f30fbc7fcc5490b46175a7c0c5471ff120462a388111b5911862b7846090233e040c3444188561a8c22088110ee543c62a485a321d21b946cf90f0a1ef1b9487ac5fd0e15438675c90e11d7d43ce0d781eea1e31c2c30184fca1d33afc75c814321c300e40ac50df8afa15fc1a750db8e9a436639b8f150ee5433e73a821ea18736ec85e81d710c2163c1f3847ca17b14b40bb847d215f10d400a50a58b1e075a73cc54b1cf1428e3328436a0fb152c2134031806200d427e507789d6073a7afc7551f263d7a80fc34f203e0d22214cfc303aa074c0bb8428a0e73c443c3407180f601c400a505d8066430a827c5410b8d40ce3f487caa037077c800c383075d3f6e3438fda9e2f1d4c84c4e45835e074a47ec51d0a5a1092433c3e701be11f2287c5f103fa391410643ef8a1e219c19083ef11fa254480086f50b2e054478b500190ce25442878321062a40cc4684bf781062fda638cc7118db0b946364c7198e20bac6564fd18b8e20e44178edb1e59143e191850f137d3b3e38d8efe8a1f219c19183210a1e3b3a7e1c1ab02e60742767c3230642238c18a896b0b2e14d40b390bc90cf0fbc1918867138d3a4e3fe83b69bdf132c09d4deb83563f0a4f8c38303a527a60b98eea90cf0fbc19088df07de0c8c190831510ce27a44dd86f502a227c43ad89671222059c1c181af1d260d342ca8def1da527c64e489f113d527a64dd815111fa27a44f881870f621f7c4b389cb214a25e24f8c16712cd27a637a8ecf02a237ac1b5838b13d227c40b390a31e053b3e4e489eb06ba059c53a4deb82a2259c0b38e930b2a158a433c3ef06420c544dd896702a2059437a88fd030e1e5c4338719215d36de3308db690971e744254da788e613526c4c02901913256244884d885611923d9c2dd0699144e3768f2887df0c54190832321be0fbc1d4851303c61ecc64a884d0ece1bcc3868deb02d2362447389eb138536261bf8d88992b232c48789031232151c87786f502a21c642da8e93219e16744848dc5121521362db884d12ca23444b785390dea054487787171d26433c2ce895f1b8a2582426c7191caa325442688e511ba239c46985a70a72369c7694c958dda1bd44e08ed512ed21362a381690e3216dc42685a7192a3b3c0a8907d1d26433c2ce89a11b8a26ba767c5471caa1c644e189771b4f1d6c2fe870f0dca0d340d28da7209e1ef272ad0dd1aef43848174c959da61dbc3ab82db192a270c4bb837f059a35da64ac15120fa325464ec379130121364eb907d13811ece18a832106460fbc1d4851303c61ecc426891711ca27044b685b70a8e43bc37a81510e323a4c867859d133e37144d6484d8de637ac42688cb193a243a6f5c96511a2327687789ea909b213446749eb82a2436a426c1690e3240044a8480f8eb60d323d9c5a70ac516ce0d882dc8a27078c28785130b4e158c4df896b11c6275448a90ef0a761c6c1bf818720fa3b3c3d845639e0e1d5439290730edd144e28789bf11c627ac4e9450f937e054447145058dd20b72275c1771fa10fbe18a83210646437c1f788e3137e25ac26d853b02ce13ac37686f913a6169c76985d9214225f44ce8e55059a27542da871b06f60bdc3f187b7105a21341ec805f136e12ec44f44eb937e054429d84eb113e226487589ab133a167486588270f2e213428284cd0976273440789b68a0b176428785a70e1a16ca275c167137e054429d84db1bd6267402f81890f621ecc3cb88131b9a141427590cb0b2a158c4d585d9090a12bc4db83d90a26118c38d80d31939))) (q (q (ReplayFast.packedGroup 6 0x15ec4354fb78a7a3eda502c667236927be1ba89ee940328045024a97951e2a5a89dc495227528ce0158a329503184454051298b4a44a253fc16d14fd0c3e02a830ea24f10d489351cb814a098a813c179204d406629d9018a3930a1c72d51c182da47028d4c5492351448e2aa91229eb3078c7ac51c78b4e3f5a7a0c54b1e8147163a983711fd942168428e8aa3871a8c2308776a15f120423f83e7215d47060ed8eeaa37f1ca43928ec71d5e1e12718c4dd1c613fae2c9886b814e3faa2d0c42b0b4221aa8dec1af039d110624584409a1715242d18eb899f3154c2d285d6840b09141024c838b32320a5ccc20710670cdc685883319f208bc5cc4c138ab210925fdcbfb18251dd61be8775037714440dd51bb8682164a8dbc72b236d34b604085590841342e19b8bad1a16089469651b98a9a13f28dbc1710a6146d614386969007200c36651b38e2e3caa8d8c0db086a11f28d7d1370d2646b63318780a357129436451a98b4613f281bc63d206d469e2aa8e82a34b3a9c7b74ee78b7216fc0f74e1d8aca15cc7734a8795fa29ea542c0350bfe387245cc8b9150e127c54251a3960609ec5924ab995ce09fc55c4b0b84ea2c72565cacb05022c2a856c09f21592a9658c8b11044a2aca53dcaa514f546862c285830b7a16fc8b1834ca33f27dc8cecb2f04f62c428cdc9f716322cbc111822904562c44559918b168946662cc8e8ea32f178c10251958bf6464e0198204a3232c4458e826f165d463e08b80ea95fb185c10c4ac1873a0d3255ecafd158209ec55e4afd850209fc57e518d8c2e0c0c10c518b8bf609348c4c02d0409461e0338b098f3a1f22557c5e70d2d2a965528aaf045e2c22552c231154929ee57e8aab04662ca24faca7b13e929ce1be8a72a2e7012c10e50d1a1a245ca8c2c0f511153e1e0b28f86954b08d455251838c3a0862589c6a3129d2be60288216954f2a9c5898aab044a2bf2553caa7044608a45524aa7954e08bc57c518186ee0dfc51650d18b7a16fc8688a4506ee2772868c5bd0b7e0dbc1b889e2993b16f42df90d113c6327451b517f8096085a8bec04b162f185c10d4a0b941645f457c8231162d45f611582231611282e57e8b29044e2c4a500c5bb0b7a282c3518a009f8f1c6c7e3517b87da133a4f2c37706ea0dc44f2517993c60dcc51b51778f8e02ca8bac5bd0b7e0e724f7c37f06f627ba8b9c5bd0b7e45c651c916f93be0df4526516d8082456253dc37914f545ae30e821a841f0104107515b8b7616fc8ad516981e203aa8b3c04701dd45962dd85bd0d6d458e181839ca2c31b043058632a2bf03c4064515d808645628adc10901d54566307820ca1a316fc86851578cfa17b2510c0431441455605286b8a10f14d484351538d7a1ada8a8c61d1c31453e2dd85bf229b029402880eea29715542eb5149803a07f202bc05700a211f28a3c667050e392a764c6610c3a1b447645145804207f2772c55503ce3b92187c52f0f021e0c30e830f043d4416014810922092a5e54b8a93091e2a72186c145061a0b72547c4a1151d44ee245849115212a3e24a84a7151d2a5e244849b152d44de3308692a26b15342d587031d7144b635583e508f5449e07180aca24317d42fe874aa1ff14f42e550fd80a243fa86cc179070e077c0ea4fb58a8618a47da487d8d462b7438d887c9f27153c03c815703453d5601785f9082a0f426dbc6670c020a2c34b4d758516446a6a3c71721b13406429883a972f16ac2d683d493f30fb4329499b933618ac4904937925618a44904337866e08c4115823517110cde6ba8233044e2e5a165c7551aaa178c7d587851e0e1c943948937066e0fbc6809135059617f43b78db51f2617fc4fc4a299452351a6bad12d1719351e6888281184d344e6878281184928a613d827f180527e61f783af1e0e14ac28d8fab1e4a44dc19789f9033a10924fccf070e4a1d543c28fab1e4a448451489f921fa44bc5fa4d018bea3abc73242cb866e24dc78387290e4a0b2c6da8fab1e4a44dc8904c29985209c413d8d009853342c13a8d428ac7158c610827b17f9158e140827f1a150cde2d5856285970b2c78387290e4a1d543c28f250ac619846da8a291e46344c614912f05020cda49bcf070e521c946da8f551b6e24da19bcd47066e35d2514c2dd05b6004c13390de943f2e0c6608225196527e64fb8a1f13f228a27aacd551eaa3c1c28d9133224d3d563aa86d30f0936de6aa85e31e0e1ca4392852b0eaa1e141368db71f2617f43b7857b22763d54065513b8bfa178c783851b2266180489d9143a282340c1408c16a28309e413a8c0297f709e413a8bfa9827304c1408cfea27f050c170513b8eaa1dbc2bd826d1e0e1ca429587851c96099c35a809f08fa41d4893c3ef058541d60978f8f97e20a0465c4f559a921ad26aacf070eaa41d249bc2b112650cde19b89369a930434093847c9927002c009815a990714fc25090b698db355413a8d2295031b3c7324a33832a021a165c2cb1466284634389328597158c2d583ef18da0b2c2b18f231e0e1ca47d58f251cca284454082cd224e25a4315891c95030cd419c8d4894230b2c2b18f23150228447aa897a95030b2c2b18f231f563c948934a119e0e0b2c2b18f230b4e16ac2ca8715142129fe0ed81d09423284437a82e51f1d284653f8a812256) (ReplayFast.packedGroup 6 0x25544a68dad092a3af44a2894f0dfe1cac1c790690f1140b629f88391db63d44816815112a140b629f816510723b6c0c5805b1ea2052c417875b0b56152c4088e791d7e1bb439b87350e2a14343128fa5106a204c4a2894d129e0e3c8169030a59736a44e14fdb89960cc43428fda818b130406252c986aa25ca963c57d0f050ffe1ec848707fd4b167d48014a58718ac38c8f70a58317fc2fe8eb8a57f17fc34a52bd8996109a95dd29112914ae62f38694a56f219475b92a6a3e7166c8f951599086456247dc16502d223ea95ac9c1133e0ecc4d650cda19a3fb2217c42f08b5465e019809f0512465c13352b380de478c09b52b18f6239da53aca75072a3392859c14b21654a1e2aa9286a12f14e484b52af9b4210da956c37312894aae02880e6a55300c406446ad8786379c0189103007917462e886ad097215ec2be847b0a561e02822c48720894a7e29f83770e2e05948f48e1d106a4a7c6de52a78a7e4a72062c0c502754a96264869ca54715542ea43c5878a342a944c363251136ae38c816905ee1f8c75b87bf1b554a867c4885b10ca03b475b8dab9b564a7e2b385c6a53b166c2e3529b8b3642de29f90b694fb1c640b48a7ca53316948a54fc982a23f2294bc16513d511be2378530a52b0d544a34e5989fa396475f529399ae2e1c1178cb8a5230d8c4ac528f92360a84445528d8c52150c417873d2517143477c528986aa25fa943c4cd0bb54a1615083a494e70dfc5394ca187664a1253ec3d91941283e507862b14f94a1629c859d09cd4a0e0b79236a503309c5d980f318b149fe3178a14a4fb1cb47d3527b8e560e3c82652798eaa49de1ca8782a4eb0ad46f751d587be12dc8ea48f381a623ca3d1c4b910ed1e3e3c787a2a4e720cc4fb52718aa212cc2e9526f8c561cd2402c8050e6d49b61a7926b8ce210da934c2ff0a61499e2f086b49c9f1524727522b87e620aa7adcf7f1eb5422625983df0aa2422474c50298f421e6a39ec82f1efa1cf481483fca3cf1fb41d250058a8e1c5c1bb90048ba31ab425c8b310ba2174a845ceaf0f013ece41880410f9929d61b78a749b5b0dcc6d64f198e0e3afa6d6c71902ca36b417782e7211643ea6d6c71902ca36b478c922a9dbf03b475291e6812305940488fb305ca3b7a7adc76f0dfe36d22bac7351eb61b1a285c42b102615d42858ef294eb0dcc53a526580c6062a931c21f07ca187424152619cea0872916c5e12459497e38c90258a72409292ec2870d313c661728f18a4b7011c0734def810237ba81ac03b2069496631780611789495e3688780a4ab023c5c352538bfe0f32928c7170ea60df47ba524f8bc6179c32a524d806e081a925c5fd1409401639b885b01da3a948028f849f0f01747c352498836196a923c0372439491604d80e6a487050c16f52418e5a1c9c6da43f18e2e0fc47f6523fa19239921f8c62b07e148f6373872ea477085c10c80551ce948e6055826aa46f0f8c71850e58bca439291ac66704d148061c292010bad3ee62078fb8a4670a1c86f52318c02081a917c6670d2541662fb90590ca948b62f38692a20f2e1c8838cd6a457059479452298bc617ac3854fbf808e021a1c4c3891f7d283638c871714191c262f185eb0e11489e1478698a44b180c01a83d4837305940dc522399de335c3608ceca443145c2c9521f8bca17ac349521d8c020822820c0df0271036e06d9040a437097c1a752198c0a081a90bca6906fa28fa85cc717217148562fe87089e1b1ef478652139a8a09ec68152118f7a3b6c8da520f87ce120a906c71713e5482e2dd83df1c6148261c28dc6a40f0dac1d7520585d63482740c6f31d01373e29f85990dea373a901c2eb19713a0638b8e808cef19dc2f6500d8a7e171c41c882f1db64032900c51b202147fe2ff84ec9b9f126c1d98dcf0b8947f6302870aa3f711fc24183df09b147e6025821ea3ef07ec65c4f038946443a6f8cdf11e0513ee2a584faa3eb166482751f39ea247c676e904ea3df379c0d151ed90a61fba53bc6f11e3d27ce0b28f3693db0dcc1b78a7693cb27944f689f2a17742ec2888f2ca3d7002400580e69d3315442598e98942b0ddc43a850914293d767ae873a9cfb059438b8e7d23d303b475291e89ed30b7c1894f2d8b3a3da273ec54710b61ec479648758e2e0ddc1d28e7d0fd615cc43a51e986ee479e7f685731f0906f60768ea5037a15cc7f650638a8e1cea7c3c5471f0d2a2e2a1859d07661bd4831499b8de61bd45454937933618bc49b51e58b7a13742d587551b41478e05e80c100293ea62a781551f51478673285f5155d477e1f384ce8abf146c297872b0abd477628a85230345309661284e517bd476e0b5814880b305bc02c51d99776361c1198d189e8f14647a351d787c601624f6c36f13d9475621384211d2f17e41ea4d79808e00a404543399aa60ce46bc48c5894a128424588c48feb1c5c3fa406d9d2e0ff2035c06b000201b21dac49d076a10f239ac7350a0e1cf2784c6a30ef23c244264f1f8b3a14e431483b31e3e1cf203ac16f00ea068a79ac5430b3a0ecc37a8f34a3a712dc7f450bb8a8e054485d48298b6a3a9441491d18ad63fb28e7c4bb0baa146428e847d0b1e073a274c59d09d127b61b6837113d9473638c912aa1b71c5c86d49eb8df227aa8dac5471e9941b62a3906c90d7)) (q (ReplayFast.packedGroup 6 0x420e00580e895e73fac84146ad8a961ab2578caf115e6164a94ac53f0b9511964098ea508c949e63789004a473199c331834ea45711ec23f83e701cd483e38891b90e1547ce1189144a3e31d54759478b8cde09920a9c78b02a547a60a08158a00f137426f871088cf021474c446588ce11942869006a34f03848d381e10af615fc23e852d039d47463b08780a38b0c0c8e251cf851648728e2c239042d470e2d587031da546fe2668fd89ec3199c7254b918e0a15345c849ed9ec20cb24f2c9ed13c9469e0f091ce90d7163c435503b8e4e40ea274c53709d135e60848d7880eb156403a46718ce248e27e8c5411fa142f60b990bc9003121c4005159a57e116a859c63b0e95418637287108eeb06a475280ed0ea61dd282dc3770d4606ea82ac61d1ce5412605292aaa01b18ec1f0841ea00720d40ddc0ed1d4a1ddc3bc857303753ede30287109e6348c414a4f2d80c218b45e24f278bfa1c425e9cbd301fe3152786c4e109be0b7277bc7790a1a470a52eca6b0d46297277ac71f0e96193419445678f623b6c07688390acd39de1f2847c9c3b10c49074dbd895a368a2b3d04f0ace3e1265ec54102ca0dfc38d90031c3a159c6de4a7d8a8247ca53ad04910fd2856073847c936b05940df49358c321cba321c643126925a629f8f5092c7059441449358c6e17b2431c4ad0b95211630d86b48d8f18a4363484389be1c3a416c6f51f110dbe1b792d090531c5c29f859b1fa11fc62dd8f308f5f0f1c27e45139cf23af40a58512861f14fc314830f094e20e485987ae8fd716ec89685ed0eca3bd23f1c76f0cfe1c3a3cac3e510891d460a88f268e7b059479646a185a20522307cbbf1a3a089469a45dd8dea3c7a2dbc3e50a6115be3158f6c8ad71a8c4c3456990223c322b2cda10199158604182ad0189142e75f85030a9638121dad1bf0f050be62cb81510dea4032167c5ff07a901960328948841f32e41118cc2837b00dc0af4065942a08840de8543257601942ee873d0f2a083c4a985a71dca155418d85d50fd6121425d87e302d21c6477c885b0fbe0bdc16782f9135e268c1ec882885f305a438c8ef910b61f7c17c88631bbe21744058ea50c52150c2858f7510521de42b2856f0ea20f741ed83b522b1142e31485430b6e29f44dc856d0ad615842b4850b08020ed4350860f108645b23f1c96f12c241844b1420f8f2a150c2db89c513a2169c2aa871706ee0c6c2ea8969097605a44da83d91052083c42d82f705ce3e223cad1a712a51cf62ee8065142a06f42a192bb1b561e543148ef7094e0c3c2868839105e1cf47db86f512a11e5618d89688e7b150c2d5854f0e79177646781bd0bba256c0b285430b6e1c5c1bb91e91bde216c3d8856d0ae639dc39d45dd8e624b3494a455f8fe23adc87f430f894e172a15dc51908f9083e38b87e30fc220b443d91d080cb4aec8f892bb0abe1e5450a81bd00ca0c6c65e90ab06c21a1c49a40658eb601fc0bf82bb0a860fb40788cd7170e019431283f90d0a339c7028257061e494c2ff8f9307a101961108ced0496090465c8cc3003a09ec02080650f321e6c70b87c505da07f495085dd041d157e2af92bb142a1e5443981b7063629d22afca150f2a01fc0de8543036e157c82a89ed07322df465e90ab203a0fec87f88351d4a47144ae50558f2a0c6c50a455f942a01fc0de83ed25761cc40db8b87063649e438a855f20aa339c01c9052a0ab150c1fb83f91ee243fa73bce771fda0fcc82d47958f2a4aec82a91f190e6254a866d05f1ea2159c8f8505592b64a7c46747958e620cb450a82bb2576335c3aa8f210e561e043c182fb19c21a1c8978795199138a627e8fcb1d7d285648d81bd20aa38a450a4a7d8a8616dc4b78a7d13712856317895b25aa285282ad2bb1c5206f4439895325ae18bc2a1895b203b1c5c7ba873b0aca41527bac7171ee93d3e01b82009c534aec0de862f07da1cc43aa8ced1d1217d432c4def82ca150c2db871723d20ddc6de885b0f623e142b5873b1cee48ac3de41bd837a4aec2d3865d129536b65c38cb9044a330a288c131027612dc07741bd92a6252c6d68e290a7e020428887eb197a1c5c8558aa5074a0a5c1b08935018a25842cc85c7106a20e475281bd105e1de4068873b1e9e1b044b44cbd9b5625ba3f5c37306ee25ba288c559010205c40d1814b0a221fac38b8836954b14fc86648379e5625423f5c53f2596270c41b85970dea4072288c31b25ae14441d292d525ae0c6c95d8f4102e23e4c103891b01023ea426e81710636156465e8def06060c1c55292368a2314fc3f587ed0fe216c4752882f1d6e144439b85c70dda15942cc8ebd1fda26ba6f7c297053237bc8f18932997b2bbc65e8b7ca5af0ddc4ad52d592360a8c4aa4e29a52a3c8471452d38ab2055c3564e299b56251265eccaf1c52089465e50cd8fd61fc47528eb721994b461b98a2a93db0ddc4f652cf854618ac50a52c99a021b2a6d6d2bb1b5a169c32e92c911e121ce2d38872a59336b495d85a70cba1cc496492cd1cfa2682966cf2106594b266d692bb0b4e19749644dad9b5a254a8fac6ff2075475e1b0893c9b5b36b44674dab8a7e0dcc95082e71b5540c610891d6a05b18ac15186ca9b5b252c94f92951b5a256a7edc151138536b695d853f0e623f6c81691f51b52172c4a88f410eb6) (ReplayFast.packedGroup 6 0x78c74f4a25898621da048c1a9012128767fc8f6510ed28662638876891f28642478a24943328742448a18a66f0fbc1d48ff8a45717d436786948d2f198436986968f5348ac075445f88fa1aea223c035088d097604c845f0f52097299ac54f1d7101260248193010d4cce00780c6a66313946734e618db63982102c02d04094cbe0179066a65b14ac3a5532b8e3a0b72993c279050232a24d2d32713494ca6121911aa64f02c4458532584f23322991c89f016226aa990cbf119ae09cc664531f8bd61a6a98ec26d0195409e0b388109b172f041fc8d8a8ffb1544259908f20950ee62f983b90ffa20fa40ec81d09d1405e8138591202d43162758530a08b165c862455f8abe0e927cec5390de21c5c7ce481d903a204c822531b8e3e404298cc1af0b253fee1a28ffaa62f00a40449315801e0322989c55303c6176a988c1e31ee54c3e38f9014a61b16ac2c9530b83ce3a2a984c349069e06c4723530782a2417a43ac16510e94c164179096a3cf3b6c8f353038bf21d2a980c5e10c221c443a552ff8aae109a884c44d22114bf623986b6a5f718149264d4b84a2195a307cd4b19ee08b43074d4b83f208cc3074c6798ce317c1fc8b6c8ef31c5c3bc4ba19a960fe45d04b598c5e1c5c85a401f803e2d6297cc5f50d254bde7fc81971c9d4bd67868d9f0dd2164a95ccf0d0b25285e5fa8295142d409637a90249bf337e433380cf04d11fd624c87f4a55f05b40e751b7814e03a27efcbe701e62de21b7c36f13b60db44ee4a8d8b7a46da544c16f1b5d28b695785929337178495c47098e123f7a422c99b151a1be4544433b9472277c1bc8a2c85eb0cec17a8a2a8cd314c433488448817102c045446b8cd211ac21b4f878c563e1a6eccf330659184e30990c91bb20f4c2a6865aa5e7038486c52f1835a073a977c2471ddd4bb61c282caa43700548d5ce252435463e0ee92de9de7072c8c749f1833e0644298477383c627c2286c6a309321d348d5884f10263a94779850d0ee53bfe2a08efea5d7097c00a52e989421722973c02b02bd3f8629f8fe0a4af471c3aa871f24ad4b9634085ec9ca3379c71447d98fb23942971c71f0f0d4b8630b8e18a5bf15542ed4d158cb617dc7d886e50caa43242a5870e95df09b434b4aed95de2bb42984c8f801e002c0454c7f8516462a63ecc7d05d60bb41718c8e98fb31f417282ef1a2931f663e82e718fd4b7607b8be6a5b7003c0058086950f068420e808e882f1d2420b865a8fb7007c54380668f53035c3d487daa5ab078487540c5857a07940628f48a5a31324961c5510ba54a960f3914a9e0b1514782525581e2017c92a527586fe21f292fc38b059548fe0d581cea3ab07a48a55009a01213a28d3c15120124062898c4bb234d03760b781d901ba073a784c48b1e114106672913119c1345e112822f1a6132466488c8105ca345a648c2eb05c632427a0c3e108491cfe2fb873f0e15120e21984829613004400980e891fb002c820456f83ca43ac06289528a230024008815f00e9051616c8dc1028a068a0a0c141036907069168e64818b23f41f780c481db1a8c23240c592ae14fc0f280810562031447e851102de05ac8f18a13027612dc242813124ea05c40b685c5106a20e4076882f0a7e070448988ff0ade240a0e0c0d103ca25544a2853f0e3207042b792d51e02247a509c5970b322692288c0810ab207940d18a13001200dc15880c100160a5433381e5010214448e0826a9427079418b88fd01020ac4062855914263d0434682cf24621a0c2118425090a147c715923f161141060528f30960312845804f418bea284a580c4951345284e0f28317010215640d188fd05620314276820716020f8421284210c4a185c2429041219216f4553892d1e82165c2cc8a12a08313840af4f41941a42d2580c1e5062e02042ac81a311fa057c008821d028605042708013040e0ac406284ed23aa052c7a08f7f1b6a1a1c32a923f084a14ac2928b009e83079410380810ab2068c47e815f02861c346bd4b09923a4b0c4964b01862e17ac37584370dda164c2ca891d125a497c4934a87961220fa47ec1e501023ea426e82b1018a156447e80c1017a478c71b807502de0c8418b92d9150e3d049688dd10d0e2c0491f891a960348ec10c85e905ba2c02543c08103ca0ac47d488fd062e0c8406080bd1c6e4a940628957150e254c82089450b3202042ac87192586132c2138625216b14fc85a5041935a41644b04a87810207941588fa911fa478c54392a5018a254c4a7848912992a1e25b904093b32a1c91d48fd83ca02047d482b1018a156493a813113b20c8447e8f31014a38dc3338693078248b47328424a5b31f4410385fb08494b0e29f9059135a273c49792c3221d416638c929a91fb02042ac83c31f26055c280905911f94a6e379929aa5af28fc503c35d14cd276604081e5056204ec25b8485026249d406285591e8216ac96980d11f5213741908317040e0a546f280a523823c0400a816f00a248fc4fd8a07141a276496ac93106fe24944958f09124548fe553923f10654b46040855908421094265810f0caa185c02c4e7f83c21972399c53f0c52170c73f8732a59b00b4965c5fb040d4afe27084dd02bd47be2a7815723dd4aee37282da838306a40b4837903814aae01f801901e6019a950c0a504d5)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc7604a3d83ce4a1a51dcbdf04f62f6a51bc5a70bb20f7451ac55503d928be28d8f9694571bc486d49fd8dba176a40bc81710f6118247cc4e517c123de0f591be91eb07ac87548ef8da230dc07a8d6a916f155c21244018c5a100245ac5a923711dce0d78772915b07ac7fc487197ea49ca436cd4104f633fa416c2a7074920ae8d490d51a1517062e081f090231c6c1bd8cde837306a40dc480b94ea3dba3f2c1dd25310536351814c8ed3154c41e474fa13e33b237bc3931f551bbe12692cc8cef077c80d45a18b12160c298450d8aee15e486444638b563ae2220c5a50ba510f609280ca87e31a0c33b43dd8b4e174a1e7c5530e9505361ec83b30b4103161249218800f0ea400389530716256c062836b070e05344a289570e363bfc0a7c325119d0536062800707060e1c1c5836b12a614fc0a68a2b1d9e29120a6c76726b903161e78955029a001c0a789590b560f3c0628383070e0e2c1b583dd12a6251c29f832107e10f761b58441119e0dac1ee843d12b50f764568da5107228ac0b38f8107ba28ea21ecfef087a222a220ca2f147e29a445988f50ea6059c7c08fed14a221ec1eec54b1021053e0a68007018a0e0c1c3838b029e0f745218a6714de29c445b8a351ede21fc75b8da5064a23e21eec9570b5613741e785bf0a9a1c0c774913500721dbc2ff8f7f0e420c8c192874b0c2605cc0ac414f829a0f3c1c1838714da29ac38191351dd216ac3b785ff0eae44fc191924d196d05361e78955029a0e2c4ad414d829a053c0628387074e0fbc1ee88ab1e9627ea1eec3ef018a0e0c1b58441095a0f7451e8a4113fa165c1928da311dd110645688b50fca0c9444243dd8ea60e1c1b584ad12a2431c4a2414f800e254a0a6c00707060e1c1b5814f029a0f7451787e5147d0f76062838306d60f7451e88b11fde10f67538da487bb1c5c062836b0b2e4d6c3a99099095a222a0a6c007029e0e0c1c3814d145628fc51e88ef0b2e473419089fc829f14fc29c8a5e829b0dac7f7887f1d6e001c062814d14be218c458414d86d63fbc43d882f018a0e1c0a6882d115505361b58fef10fe3adc43d882f000e0e1c0a6908712a50536256882d145d001e1c3838b06d64d6c0a680070aa23dcc0a78a71146a3fbc43d882f1ff2298429c882c829f3fe49ad874f029a0e1c1c5814f146e298c38c859f07b71bc43b4930510e1053e0a6836b1f3a2542003c007129505360a689571d3625420a6c007029a3c545298a6f0aa24c420a6c3cf0b3e25541c5895b08c64d6c3a98007018a0e1c1b589451116252c4ab871b1fb212cc4a7850d1e121102003c38b12b60e1c4a283cf12aa4d6c7b7887b105e21e44368dcd10161c6c3a985b526b214dc26d88f702ce3be441583dd07b62dfc2cf89571fb2121423183b309d21da421e814f029a1bbc37b800696ff2564745895691ef4d6c7b7887b105e1c6c5bf8ef91e0623dc74588f89e07448c1928a6e96ff0d749ad446392ae33e44a641858a6e061427443cf9e0603141c3933708c60f3c25c9313065d0f3e781933703c603142318387079e15fc6ee832e93ff03d45a743cf9e064cdc0f190e7018a118c1d38ff9214e0e0c1c383cf039e1474297817302ba27fc005832f16fe4b2c90c874a93ff27fc0478fe7169e2de48c28b629fcf03240198b7f85b231c21e7cf03266e078c87380c508c6023c7fc90a713fe3f9c00583cf16fd3f9e0748ff900120f3c04789ff16ff2dfc7b5c94b129a0ecc4a849ff91d6222a231c1e31ff2439c0b6918f23aa155425c857f039e2c2423181a302be23c6004908288c7011c64780e887ff0f641d9842b07fe3dac23148eb91e223ac02f89fe91e3017403088f09e074d6c7f38953018a0e2c1b5895b0ea64d744ab888b0a7e3fb443f8eb70d0a3c0c4a6535d86ba25627f3c38b12a64d6c7f3895aa6b70e0c4a34fe7864a233c062888b070e0c8c4a2871b1fce3d3448d4fe786d61ec43ef8cde9e2b3a2c4ac40c5818a233c1c5895b07063c541b587e5128d3dd62a68fe687e3256c4aa891b0ea60fc278ac387128903161928383128e0e1c4a289570716256c06285391ede3c5441640c58706251c1c5832506d64d6c190895b12ae246c3a9853f21723dd44ac862b0c5e25544a5868501894d6e4a981df26b33fe44a8501b835e1d6c1c181d3069e451c80d535786f61f9638d87e51edd479e988851d1dd53ff63148f749e77059c02f854523ce062a77bc2a706ea3bdc79d4dd39ba6379c043446187b2124435184611ff94d5676f885b20c5402602f9008a6a70ecc6b247e58fca337a6d8c4cd0d39337e0b38db08ad305942b442f782ce15042e5883510721f7c76d82f705ca337a77bcea510261a8c24c8ef69e1303d478453518972176a2b6c56d10553d460a88f508ae3034c24983d902ca15c478252678b4a4752869c66124ce40aa7ffd10321a50d4e295871d1ffd01b629b83b3090e0f64036434b86960d4a9a7c6e51b3d20061d98800a69b329c1188cc0a69708bc6535349857a0eba9a3c74910654d167b18656a6870c0c8c1500982a24022048c37f0e3602427a6c54102ce3d327f3d1350e0616ac2ff8fe6818b132c062419b8336063c2984d7782d235dc17b534183aa074c2978591112d4cfe25a904aa67b1bb48f8533b87520b2a99cc4a31b451ce60f587389ecb) (ReplayFast.packedGroup 6 0x419a3a8c6730cfe1a143438e3b0e7a16ac26e8ec503be0af43b586ff1266472c5fa91911b42164c4f084368e7b0c6471d89bb03be1a1439e89510dea255a39ecf250e7a485c4a887512366238a39ec91913aa26bc473873d1385485e48a89192366243a8e5c26d0afe162c2c285911bf22fd404e91cb0369278634286731cb62fd408588690f2a17b24ddc3190d0a38ec0f589bb1c76077c0f589e09377271c46f89a70e7a26ea603d21713c12d4e5a9822b04522d725a9cb53046a301a602cb57180a08b4610529984f2309a60bc27104fe305a945c013239700340664e3b9c763b16343928a9c77472c18a934905f60e04136928b057a09b471d8bf50d0a3b14638528b862a446a8e5d349057a1a1c18a91caa4e7137498651cb93ee0c0c10742d58e4e005416a86ea9ed317a43968f689ddf27dc66b8cc3041e08ac7778cec841f083c66b4e3b9c76098c8e581370262003c00584cb01193d262658f4882bf0044004815ea4d7153c729522b8152073a2e2c53f0b89394e2d58fbd1ffe118a281c5ab0a05390e33086cf1ca5051e00681471c8547a68648658818f004c00680c6a24b002c8924195832a05660158158a1c700b41004a69885629a27f9c297020a03e45e94de78bc23fca044c8770b46152426e85b91bce022425f9271082246a47cf91e921c5413674683850caa1fdc394904ca4430bf41a44a7f96ea089c5bb4a2f945e3dca083c4ad020e36920d6c04701d603a40d68a7f25b5483e0d7834ea3eb1adc2389088915322c441288a8a3e7038c6e54e238bd2388a282c3490a0a0d3a8f3c5e5040d46fe83e8388a3770aac48d4cdf8e3e41f43c147e18e361ef43f08cde87fb4a2c1fe51b983c23a2a8c6c717102e20bc77c426584ce41fc13281b30b254616976826495e71484579516d9fd6075a78cc5ab1e313e862ab871f1f4145666858ed11c9d452625c8fd8a27f02940744b6396c62f0c62180f919a12d8e89f80fd020a2d8a89fcb7901f63102884ccd1170203fc5f550eb8c020a3c102844b051e380c6fd8247084d436e2f8823303f9435646f84a111c141ce00483d4955f17845574eaf845a3aba818c097044a09dc7004fb38df61baa779c6911e293abe00c8fb294b3401c3a54a4f8a9a14c2457c5fb048e19523e6c7cd14b220c62538a4e8f9b126c25188ae8037010441883fb00361f323afcef30cb51d763ae875f1d5e41ca809c00920253fd697d90309f3f002c7fa40dd81ba3e7a866c54d20e21c143a542f585ea330a7c4c53f0de64adc7c450c7862a233284fc19718f942561ae8970a0fb1d844a3835d20f926260a889889e53052c7945087a04e20e2841ce55122d41f63aa8958a0e317e42fb8eb89fbb3f740eb506b83920e5282bc051219d40ee96881eca0631f44302920ea03b00dc965501ba2b21a627f7c7d109f90a8615088a09fdb137c270833d05f60b827f3c5e71c313d4e26f86671ea528861158a209f7f08ac3c78a209f33137428f8515059e494c01784269f031b4489b4f6f89be41c27a5c1111f7d3c6e12592ca837b137427081bc9e2b00bc1674f098be2089c30686329e0717d436c8656952718445494ef38bf21082725c30322fd36fe26f84dd0bee1d143874a9389be17d48374a918da628de33086b48eff00fc07c806682b71374270802b032a056a3bec515244114be70292fb1d7111c62f085e30d650eae25484ad15250cfe779877f0396045c1d581ed03e612e41638327146e0cfc18d839c867f072c1d58ef308e2045c0f985cf0a4207b42aa852f1b7e12e416284b3095e47ac3be87290e4a0cfc14781971b6a38a43868c7c946f072c08b877f1dfa0eac51b839d23a20e5251bc1cb0756045c0f68ef30efe07cc25c831b058d22f629b8f1a917722ec25284a1117922ee45d84ad15211dfe51b81cb022e3bcc2dd83ab03da07cc72585550ba615ec2be877f0f0211e44f8477f8a561dfc23d4eff8af611ea77dc5bb0a3e11d42c94ecf8b0e11ea51bc1cb0756045c51b81f29d4f02940734a3783960eac08b81ed10ee072c1d5839d0736045c779831f033e0c6c51b85d3057e38e4386857b14c244b41f84e938cc21aca3bec77d08da174a725c5890a4215e41d58117039607b40f985550f023bf42e94e1f87da419a6dfcdbf0729382e2d285a7226d380632f916d1c16096a6d3c343237530966128c1c9b470c7416d4ca1879a415c98148fda0d240fa36bc6f119410dbe36b8da686770dbc19d409b813623f2529c53f2039009e0138a528b8306dc2e0406d8b3a01b26a0c599267134d61c593408773009c1dc427d84fa47ca67bc28b1c3d2f860f191e6879f1c7c1e74bdb8cc248aa00fc05b003d043e0879108950f095454342418482463239fc6e10e7d299e2d38b3082f71d8c533407782f601da5c8c767252121ae2c3886a818b00b40624a75852644e2539c0ab24d529c62d48b9094df38642f38e4a8f5b151c3d64a6b8a824332534c59d2129299e39391f480ef01dc8184a6386ee29ca530c7632075297e125921894a717cc749883e800f0e5c003839e94a300d4542845720fa419a3d7c5a90f5d290e8358d72918f231c5218d0904563472521c2270446359a463cd351a5608c467b47a78912231a214c00b014a10a23cfc7a70f3d29062f28f9884b317c413a823304b238048a44a3f9df6)) (q (ReplayFast.packedGroup 6 0x3529b9c06511c54dc64968f9d125d4dbe47188e71f3a2392069c88b01a6253a2b9c5731bdd432e0a8853b21954db64d783b313414dae333867126d3033c13553678bca17ac34a42c584da0b129b2c22919f537fe1368dfea6c7077c74f531f8bca4c7a6ffcbf5258237fa9b0c7d11af501b631686f900d94bde391870325ed11ae3b2846aa653078c7fc5307827e4382962c1e3075d45b62df916ca57b020495e52b38a9e48ea7c9cf932589477e26e923723be14c292ad0710ca9030e35180c288c312443148460a153290488c4ea5a56604e2230c6a30d96213c4098ea508c111ae854834e86df161c235411b82360dba86dc01d21b53ece38e8fb2a38b0a3c994511780a2471213ec5f104f91ebe2a787ae90d7160443546138bc2184a84dc3ed24a923be36988ee86a71c841a950258a764c1a68ac7451a2911ae2bd846a8c1f016c3074fdf82a240924ffd09b1fbe03e44ff4e379c6e109a845c0f516dd3ef61dd911690573ef44154db183ce36c22dbc5bb0e5a16da320c71f0c821bf438f907d21154bde7278d0b0072154c7fc88770e9607b42628fb886971d941a585ec9c171c0c97b4dd38e3e154c8908e0a8c83153438286410e95325688182068f5f055c3d745b3869216cc1a74b0989ba374a2e4cb091b75122624485c919294d7e1ba887ca6b713749608e10903316ac76945c9903217229acc7551c910f061e08500a01b13048064e0f9c1e1a5298cc51d039d469698c85d487ff14dc24383fe9dc715fc77147bb89361eea4edc7210e3a0fc2389c3a106ea46044ed44af895e1c4a8abd1a51b511a3e3479156a69320cc71d53419b760b7299ccf970cf63c42996ccbb19a608b45bc4c8f8052323c064522b8d72455491553138bd24c4a763cec720794c662bf81cea62b3a242c490c8a62717ac35a440189221002986c4c508813cee1ba8f3aa60b169c2ea503ba0764282943c1e5250d4c0e1488bf0a5cb309c5eb80fd186d4b360049314a59712cc2ed51af8e3e44848d751fba3f6135294cc12f024630da90bc58d0b1e0d323aec57b0b1a1dba1dac75d0769484e0f588989d5314fc7544775a102218a284c775106a218c28485071e6d202e256880aa417077c1d751cba0fa40f233ac67525c940565148465a15a289a061c49508c902fe05f80c28a47148c7fb4ea990c63aa44164af38ec206bc2df8391202a2bcc6e351b78b4e17628c8c295258248ba7ffca731b4d10062a2806308013e4653985928a5f440c29792190a153d262aa81dd02da068a77dc0530a3e164c77d91b6889b46a4226887685b316fc16e82d91e1a1ba498c4eef8dca324271dcbf5052a27da3cac6ab0f29344e01992ca9313262446a4867893643fa32cc8670862288a302c75b1da615fc1a8401b8036079415e86050db2196409d90ad06421a1c88d8c788cb3181400d8325064238ec33f86590c2a17a47c8868500f206640c981a10a1a168471487e29a1f1c6485a460580360c843438d0f0c0a0af40f2831719ea3bba687c6050d0e006c19082bd223628a2600cc0104f6344a600cd0f04fe3002302c68700360c8415e911b062e42b43024ec598f60bbc6874e518a9e06647284cff8a9e1374018856490db21b413a8cfe8c0b289c3024e538dc21cba71dc68500360c9400d81e5057a15bc7a4401b8d0e006a706ccf105e231da67acaf922fe04c200dc01b19ea00cc90e421d843a288e004800f019919ce13a8b9c8c0b0af44fb8673144635b411382331a6218145d94a23857a08c41178223178a181469c4673857a348c688823504562e5467d86058242012c2ef86de80e301c412b401b94460af471d91910c0a0824016911b1d8a0af4339801b02760fbc11c86d104ba394c2f681b58a32146c311401b857a3b1434291910c0a0824005802d0ce6472c3b6876b2236003400d8e0d1446077c7ff81b507520d228e5c581086e12f436f886b02693ffe3be8fff07dd46467de92472321466e3ad8350a323446c28183ee9a87350c13c8c209a7f307413c8d3e982f305c94c8d449dc30fe47574ec599ea092c88d4e3b97ea24ca67fc86d04e2342267ac2bd144631e64998a27a4263b841388d1094471a1c499867f057a42b451182091451288e33986871db1286e3ad878a84d3027c13449e3917a11ea4f0c519265922f66fb907f08f921c62ce88bc90d3077c003c007075d1d4672a89e28e7b3954488425d8b561d5c37f876e80371cf418c85ab1d8a38ec0f582bd07520c5434386850cfe19cc3a883330eb63b4c0bd89e1069e0d242c2858f06020bfc17e8871003604440858bf513ee20cc12e920b225a196212ec643091e354c8c88d20803721c426e85ed10d20974367861b1c6214c4279801b1066231c08e8bf5091f123c5138a230936286a00dc0f113ee2fd4614811d1dc233cc63c8d09171a006c63d4c7984e231e467f801b171533ce679827119e934a613d82751a5121c6092812b0db221c212ec4dd01e21b7c86484f304ba46441758c86a32309d4499425d9a4a340c6278d2119f6010c32f825c90d312f4434847e93c31cf42d587511c760ea43ad86730d0e0c5426e8ec5057a099c0d9809f069a099417e8abd23351d463438e5b0ea126ee7cf8013001616ac87085030a96419a3a8c6850e7a16ac76287510ede1d5c6bd924321d20b7c281854b001a) (ReplayFast.packedGroup 6 0xaae79082aa9033166c1e0c05d0f710aae1c291fd011220642a783c1115628c450189fb0c560aac504cced075a35b21e0ce8d070a29041e0904d1b3e3c8c8384a03915628c404488191d1a15bc32d891d0c56280a455c089115628245368f8914c928264a991cd0b362562501c1e519d922ae5018f8914112066746873781120cba155c2a51155065615883ae81130fbc18a83210556137439b85b90a92168c4569337032a1d6c5f08088832b1cdc99b83ef06420c5419190f1069209840ca932912ae168c2a4895b128a233c2b489008e6f0c541918e2125da206434886ed12a6255c7e085c78a7e1cdc4328eb70b8e3ef62cc894c9d434adc3d648299052275448a88e312d632f44e3482990521ccc48848299d4214fc7de816521ae25b4414896ea1af32f47c489d69d43272c4b388df1d4227227dec8e711a24e5c47247339206244c48b87190de6166c94d87331906121424a8909121624342a583df1f793886710832312ad388618a8953128a3e244ac41958a9240449018f1081133dcc710825d1b6a16cc33d828b01120d3464881b12026065486b90cf2192095a044c5490b7213747238fb1002239d4864808904ad480e2d192c0a3fb1a0c1da481990320fba710d0e91c4243828c8d20318ed455e95491909cc71f4497d921909fa00347238f228a03153c3e893350a023c8c0ab91e71b3d0f0632d904d0bc20f02507c4811176364c11a8d6a8783413473183c08f7315040b287b9209d1e7e856845a8c5f18bc50740d78f3e035a06ec16d03b2037287ed0c9106543ae2c7847e8b87170c253862d2591416625690589f4f1c847d35033970e335c07f8bf09cb3146c3928e588e7f0bb464042df9b760b7a282ca271cbe28a2083c05d054a041a1c4c25f0a0901c61c58cdf03be3f0c92f907d057a264c1c488971a6a3b3419789ed0e4a036487e90e123fa1cfc0384c25894e18a485a4a3b875a309451d90331801426e1d68a28a06709ec2728bf8952f089c8194a8f86424e0a000c26f000122ee5478a96816703c445d4019803202ca810c559257940362ab900c8cb31964999436f8b020dba1e5c70707953ece22b90209df71d5c7d941478026051a694c17f213512262cc8488980b149477d4b5396a63012679cd2919e5409e8759034937f152c813450393aa26fc8ab896a87970f2c281445588aa111a476c37b11d94bce979894ea1ab07c46724b6ba1aa2362430d09110c12d862a6874a950712a42518a828783152c1e042e996ca2d841748b6aa7470c8444153a19ad6359421d8c26a73f236489189aca68321dc4a848019e664d0229bc53710014cc60a58ee91fb5422e0a58ee913113a562a28e949fe3422c5af4f51844e2e6a74ac59d02a20ecc74a8f5089cf3dac2734e8798ee4cc46784ddfa20a2fc24f3cddf1fe127964f289e68f5718ac92841b983721eac24c8e8697d348344704b7d86ba223a53cc9d512fa0df448a418580c60612531cb7919a608cc65549f5999a2fa407f8b7c93cf279c4fa8a7893cf298c4f349b7936e27524e7c5dd139d26de4d5899d136e297440e437f86fa0dfc4ae49ef8a863ff24f3c9ef13cd26f64e689a911c242ec4de539d8d46236a9cdc2a3054e22229ccc8510d994e5e1bf90b890031674400539581fa040c5a6539382022f429c8c37712014e3e4ce806311c5461e00e823307f6461c86d48598cce0a1c42c8a050d2a16b49c340cb88a2032a72ec6611cb9212e184884aa71b1804149869a91931e9c4644a97952e2a6454f848715452a560a888ce8dd73dfc3758db4951f2a3c54a538b805a081a026c04d083d48fe0b9923ea70f199c9c38e5aa71311b453953878eb609929c2c6231d094ce634693389f37106c7cd5245821649129c1c04b03260c5c0d09260a6d3185c732524580a2072c9225155a2aa10b2999c0092665099e1368266a41304746c446b98b26369c05486b89fd30fb426c4ed9805a486271ed1db1e39387610182010bc63b6270dc16d03ad074e0fb81d28f670e9c18c87b289af135c70e84d88d671f1c9048e3c8cd7184435b86b308e219ac7f48e1a9caf431472b48bb895622ea8a2c5e10e1d40ce30685f10c6240cc8a24e09842e08640078e08949f1374527530191ce017c4d04fff94e63ffc9b442a18542263a947d28f12914aae2f49300a2ab3c848aa45fb8bf61fda862c5bf218919c627581d688bf4554336867108bd12be1a386e905c1034e0698900816b025405a40bb895e146489440b7816e000c05d515d8e961c8c194508d8a4216243c04f0989462992461c3ed07a1212607880e6908f198436982871cb609943ad876108e21a523e3c66d0f1d02d600c80f3016902e605c87c7228902e601080b88f1f0a1484640b5a2ba1e3c05a420d803a45dc86d40cb824e0a440654001846217c43068f09108e212470b87c5041a00040fe484b861614c21d5c4a307551e9e3d388c28c674aac4258632a703001403342058c020a3c10250218bfe40829bfc22125c14df644983b3116145e60ae8c908167025407980b288d311a429847138e2645e2268c3ed09a14dee29d8f50a6f337344385377929a253c243894aa6df4dbc46e456b8ad626421b6c949128e0db44a2537592924b2e4a3837112b544ee2a892ca96272c4c4ad466f8cde4a8254ad13b152a127454d40d58f3e))) (q (q (ReplayFast.packedGroup 6 0xa344198e2f0079026e044815f009e47041c1832f029e1d6c0d7834d075e071c0648f0d069e026c57c81630d1a0a2c41987450e921d0c769850d2689058e78685bf15f2172489f82dd00a617943738207268e395a064cf0d011e3d2c0d685571ec60034995404f8112057c04d8af9029e47ac6de80530d2203247988261009e470c192815d02c607bc0b583ae82c7169c8e38ed31dfa1d143a09384809f47ac57c925b00a6013c07585bb25da0cbc89181630752070432d8193031107062ac851125064b6412e91191065062692d91eb0cb6136441987a924321d720b1c32f22464bb40b18188832711c45cc416389ba153c2808531215220ca0afc14f0eb602240af85bf238206bc1c187731fee0cbc1a7851d02c6470c4a8828b051a222c0c988cf16e601747f8419380b6254c7d188ce82bf057c192814f03820ea48e186ba82d70cf41458c7082bf053c0e083a925da0224197815f22ca460c7118471126a1fdc0b5870f09ba153c2d58db50c3614c40c9818f1fde20ca0b5c089029e4bb423887f71c4624d48c19165065e36d430d816b081618120afc14f01120cbc0e086910752057c155820f20ba3cc40168cbc82bf448c9b4821922fe085c71585e10bd200241038a7b02be1374959415f80122544288815f0e1e0f5426b8a0f1151102e145820e85570a2c0e083a9041d07060a792ed0eb602240e091c30d220c941d781ef0b72169c8e385531da61c043a286fb0e8219ec7bd85b30516102c41982ab23ea023a205c7b51b5e48ea155c8331f06188a0b5cf0d05ba00340b582070a62068441941c181120cbc0a7875b05560d342c585850382153c280923b075e09740c8819d21fa36d2155c14f01120cbc89192ed1e1a1ed41d7819d032e062428084ff154e345441941c18112053c197912325da06264a889571f823cac4a941778a7228aa0a7c14f0556078c77581770a3a1dcc4f48eed070602247b281af2382062415982b10bae176c2be8f2321be3ec489f84b3065e1d2c3d985e50bd2352a0c4c14f0556078c800414f8112246c15581c103d622b44a8814f08163f6418c84c912b243bc29d81512032209c3cb818909cf018c4a5440b829e0aac0e082b103d63c041c4c8ad12a225644ad89570b3e1c5c7ef414f8556070415881eb1e02053c1c488ad12a2233c2b792871dca102c4e9939f139e267a205c6f912ae167c29c840b10ba373427341c18112246c29781c106320aac738888b120225640b2895b0f5a255a35dc95102ba2a5463b452f83820e2618b88ce8383022448d8089055616e40e08a890aa629640f483ad07522bf41c487690d76023c297895121de1cba297c0890a5d1cbe4f5895887132bf404482ab03822a242a983a9075a276439783890b46455c3e88e631d71276657e8089055616e40e08a890aa629640f483ad1b8a1694220808f13b21cbe4a8872f111527665388c951066112c3a28eb88a5f168c43b852f13b12bf615581c103d2233a35dc7690aa63a3478584c70c96168c86f86830dbe09844ed908925561aea52cc21915fa48ec2f0872114b12dce4528b2d24752a2615581c103d21cda4ffcd5f177603fc61549d98db220ca454cbc9177a13945b948a7914a2e541118b9a914b2ecc68b8d1088173f0484b41c1855602240e0832508163a6c4a888cf0e5e24bc858891c8e5f256402e91a688173a6c4a8888711424a5c44141c18112070420586012499102e04482ab0b7237841c2832f0aaa4b7c8ea85790382102c2bf857d074e068c0b7816b1b7a32f4144803313b20d42205c32f032600b410385e10bca1cbc544840b0a61070604482ab065e15542dc8de123aa15e491d92671ff21c344a883a7070a070487388a506d636b471048a58332323c14a833d18f9070619785550b7248ec7fc919102960664892815f1b3a07046de89ff1066229c45488a49c434dc449841c18cb63bc40e04de18556022419783af05664754933925d21bd0e260d983889b7b026c0734daf8b160d321c4c013071132f64ff888a94fb179416e49d9a3ce0b724b1c6e71b3d1eb68da8e670f591ed610c82170bd2004416e404993b220cc50580491b5e021a155c95305561ed44ac8319070647044b182b3075a0ac48dd8e4501a2233c53e8a31020e223253ec59b111636f44aa49638112246c8e083830632233c4a28541253a20e476d8f4d2416222a155c2ab0f6a47044ac89630a824a7441c882f12ae1eb638b87ac92c7166c471853f1d024452155c2ab12b50f6e38b874d07b520664eb891711ca32f44b647b592a6388415587b5063224044ad8945197a233a3dac08912360aac710895910320ac43da891512323a8446547b592c6166c47389d514fa1ee482786f30f6a3f6c02d8839134220bc2a5906d0e6a27443128235045a132c36f8fa51bc234c2710c95305560c9418b890112b625644ab89450a7e4e5a4b1c95712c6233a40cce21138e274c44f89151032238a710c9531c42246446589171d431c5c7504e2192b214fc2cd92a7107220bc1e086f320f10f0647383c1114527668bf89d880e701f4039886f002a0b441894be1939a12844d54a6d9176231a155c2ab1d1a255a280c54f0a0129061158b768a03398c2804a03801e002c8d549fb926e42d241bca63046208bc5c142ab870a404438a82ab106e254a455c5972255) (ReplayFast.packedGroup 6 0x53c110804f000e0cbc08385a7078203244ea8a7912fa227c48a88e30ea60594811805d0f7a1f0476d888103163c14283899d0ef63c2c9388a5c8193001c0a7810700e6013c3438221065e0f042d384d7032a03241d481b903ae01742a3920d09b2244c5d9862b011e1fd4938890c83af232c278837d1abd06e611088e713a2102c48c805d03722ecc4dc9271011d03262d382211ee646dc8508417126e03246b641959106227445188870a8e1eaa083c221000e0cbc0a7804f05b606541c3841d113e238c4e38179020e1a1c4e64107820e0a940688d5f1b76075c19a8ee31bfa357220ec14f0d0e01cc003819504420cbc0bc85091136237c4e289cb00ba151c31582a51ada2cb45d987f51cca196c20e85b7136514261c383af00e6222c28887170a11144611088e713a2102c02e862b095a2ecc6b68f9b1ad514264aa82ff8a7e18ac7b88862832b255c0398007029e0b6c34381ef032a244444d88df0a22272a0cac221032a1c5c17f850911961364489805d16f212b4315808f19a2106c504450993e6142447042ff9106483444341958442228c47389d10816065216dc007029e013c4698979111e0174343897d04420bfc4bd400780e6053c02783172246001c0cf819703b60b6a281c91112ce39544e342db8442140c2d5825d09fa0b6c3e88c908a0716cc4a885031222259c7e389ca8a0716cc2818fc11e5516ce4c0897d12f225748558904800f0c5c039804f000d15760648a9518dd01ce0a7933b05960e9c34380728a5f0a1c8204511a0460594908450da37e0cba280cf9d12b113ce44682a5146113c644182a511c1139e1be837b1205136644382a51225135e4be88d3111e26044bd89050e2e3e1a205c8a3054a27421e0c38725890da6044894485ff0a94256862b1ad62ecc9248a08835b06b444742ab93ae25b49ab88e4842b4d5c44141ad92fa25fc4ae905912f5065631584ad00ba2824668924916f1061e4b6835d12b9053e0278121a6ba251a044c94706f6256a039c0c919ad013e04481870632013c0a782b1070206b403992ed125a04843768195125224c438b85c6835b07ac1d7416b9a6e08b46c940738112053c02782b1003604840b5818726c60e0418c81950dda06b41d789530b56233c039921925f61ab448084e705fd01ce92086ff1b6a13743ad8a0300e60aac48082ff00b629ec41982fd0c420854425834d09e613c401e8e2485ff3ef43dc42ab823a0a34910883280e74da4039865a835b25444a98a9510a90656348814e830f05ac027814f032a061c0f58e8a830f470c4a88677119e254c87781871b5106560b58736831318ac7b58d8e82df298c41b8b75046a32ca0b5c1210dda053c027801b25da02241928317224605ac3488929125a248c4958a0d190505ae192814f009e006c044856f0cb60794891831702420ac407892ed0ece0ccc13683a102d6417490c802d19ea04ec5a9848512a60da43f387a5016e16640c4895682d71a4432d816b043245fc10b8af90c3e17842f48a7b002205bc752870f0a9e477a0b5c6910cb620cc0cc807900de05ac346870f0b5639420b5c6e51c4a476c975919a8243053c02782b1011205ac1c083a91da616ac4a88121032a246c10787d102bf05747434121829e05ac76985ab12a2169c1d483810d22013c04483250ade494c0ca815f024248c401b8e8682bf057c4a84195856233d43da828d0c090486027814f064a006c044856f0cb63b8c76985a70eba1a441588833033201bc090860523b6097c78e412190660cf414a810923c6048416b88c7032a36d20c4cfc113f505ae0a7875b14061a44027801b05624bb4044816b03d63b4c2bc85ab1e46437c14581ad0632298492082ff05fa36d4155818912590aae18c81eb03ca01cc32d855d106616dc0958a6c80e701cc0e0420788fa11fc1f28e72830f14ec41c8edb152a061a0d6c14f02d63b4c02781e50b56057486f828b12a216540ef88cf21de054439f900e832b39dc45d416b832a013a0b1c03920cd057e494892d1246373c49040c982c62552027c14f009e0e0418c816b075a03240af8ff90359057e0b582b3029e013c1d6838101921a448dd82970eb60c6418b808902be13743838a05051e0d241a782fd0b0a34546618a09044e32e20afce9f0d2246ec15992ed02bd06b634682870e1e0b4c1a4416b811205ac48d4189831225420b5c04f0702053c348875b14060c5c04481ad0b72169c343924102d613742a4887704ba2c246da809b0a62212c43791030383229c4528d1726c905ae0a7804f07021a340b58319062e057438782d306920a2c64841ad809e0e041d7814f0d2205ac18c83170eb602240f790f30b7e3ccc0bc834d0dca0c0417e81ad09ba16ac6da868722da301468a8622835b1b94346870e83271f34459416b809e0c6418b8381029e1d6c97680890d221a1c7718ed3069e0d342d385ab05160bf44a8816b125a062649891b3125105ae0ae816b02c626f20b5c8a51de6290a0b1c2a51115057e4a889bd02be237c4e390bb134d057e4a88957142622ac38b83c11231013e0a7804f074e03243ad8287261103269198ed2809f053c343804f0112246a04dc3e107ca134a027c14f0eb602240af8af9009e16fc8e081af07060cbc1a7834d23863c341d7815d038e032404d800d05ba17942f486e70516)) (q (ReplayFast.packedGroup 6 0x12ec8d7813f1fb212141928cf91d160c644a8810700da050429d814f00c60ecc0a884e9030a279c411414f93424d5c4af414186ba26b2036c8e111b2239446b806d11b5041e192831912a2234c4ae897312ea054408340c38186246a083c1670309030e06180070112041c19791bf115a05744a881eb0282238c0a8814f0036484c873870d13a626ac929899d0df21e4a0a7c8ad12a205440f582db0b4e484c32e8739136d050619791bf115a05744a881eb0282053c00d921321ce1c3492986f502a232641ae92b4829f22b44a881eb029e169c9098f73236e19749298417126e05447b58c96829f46fc1c441418a721bd40a0801b03590506473875311c218ac9288d4711961a8c97941078186001c04488ad12a2013c0bf83170ade4a1c8918ee505b614e449b86f5030e0d74832899f273e4de442e40c3800e0224456895103d6013c4be80c3065e234c8df8151130220944bf85a70036484c7b991b70cba494c4bd84170311030e027897d000e22b44a883170ade4a1c772895d032a25cc4ba87191515022648d8953000e053c00d810701120c640a0895b12aa255c86c80d10a7e1c5c315873b10b6030c9794141809e001c0a7801b020e022418b8319028205840c5891317d227320c5c04f000e006c0a081b90092075c48a8a7903523a3c0b2856714d640942cc818b029625444d58e79271d075e38b862b0e7649444328eb7221a1a4448541b99196238c29f87aa82c3274448c89d511ce0be44a885ab061e26842a5816110ca49bc37690e926c2118a0b0c53f1d6e1edc8868969222626ba0a0c98112f6234c4be80490e2e18ac39d88651d6e443434889748113251408380070562013c4348089128e256c0eb8900820f254c0a782cb06d63c9492f804f128e041c1978161119e240454a8eca820f013c003814f0036497c792894705960dac192856f128a255c29f893712023db40b48df081230d741554073820e259a003c073009e001c19183ef062a0c8499b8549012225ac4ae88d102820b2c988896f1f82240c8778f3682830c8418a88d1064625ac2a3804f07de21dc99b896d028225bc1b490b8812301cc00383ef0a924cdc19083150646013c04882cb262206e410a836f122a29e44ea87e1205d0dbe9ab8750842b085447341b98b4615244be88d3130215a4482409180e6001c1f78877266e0c84191804f012206b40a0935706ba275a0a0c5a309ba16e47ac907d0f061e1472c8f9f0282164c221836e835b0d74472409192fe25f446986f30a8e1c640b380910193260404490b88123234c4be85a320fa1e0c7948e5880e703240038315128a001c1918073035a013c0488979138e1cf492f8107a6ae272a048c073000e0c8c02481ad07de16ac18a804f0122041c0dc89cd26ae1dd44ea925f122906e672a85ab26ae3f8c1bc925f13a206e44d043799fc6244c48481b99b4a152c843410782fe227c0838e551146497c443409192fa223c4bd8863061e20e44df8972800f001c48d4073809e001c0d68073012206e419183ef0642238c46f88d311c2234429f8719095a1dd4465925f11ce0dec84e875321323ff4376859911ae3af446c41b98122233448f89291256247419284ad125a14fc38c877511fe497c498837b213a1d4c84c8ffd0dda1bd42cc892112a23af449141ad809e001c09f8323062a06b40dc82ff86ba25b20dcc04f000e04fc1918315035a06e416dc35d13a506e6027800702e604fc1918315035a0fbc0dc8a0702ce1c647f1835d133e144c4d682cd8b323f42159d2d71caa1cca0d6c1ad12f106e65be88a082e705cc472835d11a505ce190813f923e0d744974091862e431a039d3a3111101262a08547138d001e0a7804f00e6001c18c8325019204fc4a8815d00923a2c1d483ad03c605cc0dc82150a76139c0a880911911085627388d11196075e38d82cd1aed06e64b788e7081624649988379191105ce4c0888f12f6234c48282a502a20dfc644404980920326343814e8093053c003832502c20c64039804f03ae01241d383ad019105864a8813f89ba15342d58703226a3ba412e876f21c200e46da85830d22419c09f8fa6819303241b4875302c2138c0ae815118e5058646f8535037101260a78073000e0c6419281d7009e0324110804903de16fc0b0895109ba15342d58703226a3ba412e90e10fa2404c51980391b6a05cc930861310650586271815d042a054408381610f621f7c159881114610ace1528c8c842b237c44188d111c2165c40541d79396228c4b788e71a821a444d7409189e6024426c41b9910606e44704049800e0ebc027807306320c941cf90c103ae001c1928319029e08844a884dd0a9a16ac38191351dd209743b790e10bfe1f4401c8db50eb205cc76b86130091075e271815d0ab906e646f88d1095a4112083c215111903264bc888f12f6234c4ae85411e9a3b744314007829e088400382b3075a032489185a71ee646dc7fc90a1082e25440ae810712ad0656110862e820f088449b8a95194503264ab8007075a0acc1d38073029e088402780c9020e0cbc0ca8ead1f863b8c6fe852e832b0654445871712aa339417f8c06832b08844e588a311ce274402e8d290c5612b45c389a119da106c674410780e6001c1d683a7009e0c5c1b48ce4819326044bc888f12f61c5c17f400780e6) (ReplayFast.packedGroup 6 0x414c14d40698a9e1374034872d151a186c7cb406980da000c034829b8d220b02105c35b06c225c2034c06d0b564a940aa80030a9e13740b885b70e5a178401883d1155e281426788bb266a2d043b5853100d20fa490d8e2502c70bec8cd406d8b564a9418f80c900063d7c15a8685053601b4588828104ea2b3c8568b1c80db16ac0189053266a1dac7af831f02e2000c15a92a50d0a0a6c36e80c90a9e13742db938719fe4ddc5fd406982e213742a7872d0a620fa473a81551ed20e6c728806880d72c445a28233156501a60ec8eab1f25000e001926b0e5a05c42a784dd062e0c6c0348e750c2e0c0c17e85830b0a0d348688b0300da468c59b823113ed01a618d831f000649ac2a785ab00d201ac0b18aa71416066420a84fc82c7000c935831b233e01a2035d26b233e16ac5538a0b1ca21a1432d40698062000c18d84dd0a9e05c493e90c90e5a14c41f480690b561dac0358fb31b423cbc27e406b8062000c18b831f063613742a7817124fa4324396853107d201a43b5926b0b5601ac1598e51269101ae935854f0b561374342806b09fa11147128df917ea285c71d894110be24fa035c199106628a44fb4069a4d617842d584dd09fe4cd40cc8ed11066115c9c38e3a800716ac001831b0191000e348803102e2153c2d584dd00064cd41659066800701ac34886870e5a00c40b8854f02fe16ac26e876b0006368493e85311c520fa40aa91e31b39000e146826d0c120bcc5888b2f163a45945a4865f02c6185c58c822304161f643e787d315a61f143eb879d22b620fc12d8ab3167a000c002906707da01a20b1cb490a4a084c5a28231140101ae3488687006216ac14a81630ed60acc8b285ab00621a4414a81630ed60acc2dc868704da153c26e81710b6e05fc27182c909aa133c078808107da2c445678b2f156608bc03583b90f362cf43e28fb904fa2d120b1c69102e2153c2d584dd09fe4cd40b182cba4fa160c3b742c98a9e13740b885b7006216ac3b583dd056614945978b4916822c4456786c31176040c16482eb15c10b262a784f91f1a2272159c54f09ba05c42db8a730e5a49f429885931c520fa40548f2e806305c42a785ab09ba055c3d792d3220600c415982c90b6e1a1c1ee88bb05950b3634382c6859734841758c9e8593055c27f86ff1b6a00c2159c03102ae13fc37f8db509ba153c0b885ab006247bc96987af0b6e1a1c26781e709a5097e3078bc2806316ac0b8831b062e153c881803123de1ebc12f893303ce21dc15982c91bfd0ace36e8a2884bf055c27f85ab0a9e440c006825f056337f4648425f8b560c6c0ab8ee925a61ebc790825f053727dc49e893b1282250c158893884bf055c2d58171062e0f2c969854f0536440c01891ef0f5e28a434b8c9105f6097c2c781af068a07cc08b812f17f611fc9bb42b18b32126c5ac42ab96be300c1198c388537055c27f86ed1dd216ac2a7910300624b4c3d7829b16222b3c14082aa853716ec2dc868705350aae2dd85bd0b72123c49d8941128624f42cc8717216d0a6e26788bb1681097e2d592d30f5e002c004854f1e3205ec3ad817109ba49cc10a85ed069610cc18083ea842b179c2db843683af0a6c4aa41b986b6251a0d4c315035206b6003911a8353001c49981a9075a40520d4ccb903f6246a0caca291265064e13c8d3c83172f9c13d8be28313029483f8dd70b25061e1a2907f0ef906161af894682e7001c1614161a64e44f20a7cd23050230e20a0c007126504fe0d9825f233502ce0598192820f169c8db90a109a503e62d58f5a8193153c3e8910324324cd2059c3ab01662a6424f8a9e81874a047f880f901fe2f5a048cb4b1676139456f40898eca389400a834d05ae11aa039c887111a228c855889e80e3155c7d3406d964a2c8c726404f8b3242da024c67b1b6a3b5c8594007809e001c036822106460fbc18a832100e6006c456817300920224038809112fa2574064897e81134b5c06182db05fe0d748414073800e01b41f788ad009e02240ef8073062a0fbc1918106811304fc039c089000e01b41f788ad06420c54191804f0282497c0a788df00e625e20a7c947029e25ac471935713a9053e29f8fc1029e0584518896112de166425083691e2d058629f935713a226bc8868369106a1f7c85f414f9f8214fc4568b6b11b2239c2cc88ed1e2d050603683ef000e22b418a8323009e05042818978828301b41f785ab0112001c4568321062a0c8c0a0814f009205845f0896b122a26ac840910e82c305841b7896112de466448141618eaa1dbc37689451caa1c644858c831225053e47188e111b22344465853f221a3cf486e4141811201b419083150646013c4be88d312ba25d438c90ef059904fe027806d06420c5409f8091128d04fe027806d06460c5400383ef115a0c84083907d07163f0c3c28ecd112e264c69a872921c248a488e4107a5ae030c16d82b305fd030e4be895d1f1225fa044c6890d22001c03683ef115a0c8418a832301120ea40ef882920fa1e0c39487250d1d0226003806d0ac2013c110817305620fbc4568323062a0224024832101860aac1b489572172256a061c3ef115a0c8c18a8089075e0e2c1ae81872106274a044c97912fa25744b9897b12fe1c642cd8c2480db001c0278089115a07ac06188f71d16154c67c8fd911ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c499454184da383a29cd303126514be99c89328a2709b42b2451184da438a284c26d2515141e13686588a0709b4511450184da22f227dc26d13c513e61368aae89e709b48c244f184da424a132c26d04c9031e13680c689cf09b475d44e384da406a26dc26d14dd13661368f4e87e30fc4499443d84da10f226bc26d1ec1133e13690d2893709b4730449784da40aa247c26d17b511ae1368696888f09b4223446384da4bba230c26d223d11561368708888b09b483d443f84da1e2a21bc26d20fd10ce13691d6883b09b490e441b84da396a20bc26d21c9102e9208932880709b48f043eb84da462a1edc26d23290f46136912e879709b46fb43c184da37d21dcc26d20a10eae136911a873f09b4703438b8cfa24ca17cc67b12650a4e1498932851f0a3c49941ff83fe24ca104c26d04110a26144893285230a44499428d851a24ca145c28b12650a0e1418932850f0a1c4994285850a24ca130c2611265080e1368202840309b410042bf84da0afa160c26d05810b0e13682c284c709b413142b5856a24ca157c2af12650b6e3448932856709b434c42ad84da1a6a066c26d01990aae3468932852b1a0c499421d852a24ca0fdc26d0d2907e61568932817b02f449940c1818224ca0c0c6911265012643b85a30a923ba4381913504ba060475980390eb2112c833804909f507960bc927c83af36d449941818bfe1c1c6854153890e0ecc2ce84db0a6e10fc404880d1e2620840c084e8829f4bc400a414d963609c413a8afa828b090c18a826d1be609b40a6814f243a002c91a8033028a0b94642827917bd053e1369246829b09c413f826d243a002c0198037246a05141728bdc800f001c49980af028f06b45144145828a30641388c0c828b09fc13c8d3a817f02fc13f827116a902fe5ab82791739027e3ad82da80f306a440c406f80de0af40f58007242601e425d91b70d3101e647a807900de0af414b81eb017e3a2c04f40bf80de0af490988f500f222b44a8894b12b2253c4a6814d12a9027e4a58957129e11844aa407991ea22b44a8802511ce14ec03782bd13a20adc49882971342018c3169213135e4db424e8803080501be4ad81eb000e01bc47b8e8b19f21a62037c8ad07de25440f5806f00f2006c9038e2080f322b41f7806f125a23d4490871712a207ac4958ef9105e205c49284bb236e01e4497406f91ea22b44a881eb00de006c1d7836b0a02255a03cc59f07b501be03c81eb115a0fbc32d8cd3000e075c49940258642009448d4043800e40544994025864a08840038147227200940a38127008601bc0f28007017e156418b8423084e0e9c28f85251e8e0f8c04f8145150a13e46bd409f806a389480f809f1bae115473440bf808602fc17c8078828f010c05f806f004a0be40f280071266051c11080071bf63d3c7a38c1300f1051e110806b055645041408b95161e340c116885919f5010e037802505f208840f2800712664bbc32d804322824784260813303f6451c681404385f208840038042817f00941108007126602fc0a391391a45051e0fc8c6d0cce1e3a09ed0ad174502fe1108007126630e4140911b1a4501be01282f90442001c499811f01020c9487180bf0cb6053a012c32505f208840f28007004a196c040804323c2130409d4025804a08840038e1d00de009419282f90442079400389330ac602fc4198a6f026102fe0408079844224dc4e6862d133901be012831705f207940038e5f013e04f403780791e3a3894270838b068e0b5c05f8a0b028d02fe0408fb30342066419283170442001c49980bf22e615dc2f084fd0e1e07ec58682ef15b104f61108007106629bc09c8451155e0872012c221000e009418b81e5056502fe18b82f90442001c0378a8f22e6138405f8aae813309c45c54025800e24cc110911b05f20c945fa8043185233cc1158024808739948f0865b07c2115c2288d2c804b0884003911b126633cc5fa8325062e05fc6148833044e02040cc8d7919fa3ecc63d8ec51892341c17280250bfa010c04c8d051c8e1b9409e870f09c6054a159d17f05650be61d5839f057a0be21d5c22103590e7e1108007223642b415e8195800e06521c5c1991c790e261b38361131d0e1e2f585e5000e097434d437f87da195a1becdbb1e66391a056c531218a071c05643798bfa4182139ca4306f209cc1bdcc3d11f230c21bccd57190e13946a7437396362cb41398acc85eb339417a8ce086df266c34a86611d8d0d7665c827519910d2e5828b070b250c3e1a5830f06ba123424b8a9e86bb23241a5c8c50696125424c88c08697231445f84ad15350c3e55187a709462a72183c0711d090bfe2f0910085f3001c63c42b3842e33d40288a2308a204e20b4c16906e614d415942f386d61e0c395833a85b70e0c90742cd87ea2ee20c1c15103050b2e228844085932774522837714710ace2d88f5685371cac7cb854f000644cc12e906e80d30c1c1808348800705c42a784dd000601a493e85830b0a0a6c18b831b05660a1c0b1c163069d0ace1f085e90bce0b0432182bf20420b0214dc4dd0a9e05c4034927d0bd216ac14d924306360324599429b89ba153c0b8927d06362b8406482eb162101b65e282251a7101a618b831b00d2000c15f8003062e0c6c166806986360c5c2a7800300d200c42d58e2909fa) (ReplayFast.packedGroup 6 0x429c16d876906a60d9434287e5017637641ab42d18ce62e3205dc0bb05b5061e168832c817703c41a980bb0772070c0e58a250b4a130c1df85d31b8a10bc2c69217030e0d3a1dfc3530d0a0d941ab40bb86a6070c05d80f111e1038e4c38493130502ee261887706a6038c2618431225a03c42d28475017613c42b1867509be1fc437486e318f902ee21885a50986116c1cf83bf1c062fd436980ba88eb10c42d284c307723714217436583c6429a1a9c0f10b4a130c1b284311b8a0d4c0a0883d10ee14646ed91eb08e90d4e078835288eb0ee4217436581e2169426185d30aaa3714075847506ca319446d849311ad11d66e28901129615c44a74379907a1554467436591e623a21a9c83d0aaa07b485342d78b4a3ebc4a482db06ca0626342895881f705240c482d70f46014c25c837922921da40ee815d06a626241ef8c9f112203ec4c24353829206241bc914909723f5c2bd85790aa616e427d847d038e14c414a8352831312e40c4437982920b5c3d180530972463c1bc42d7897205040f1843705ae4d421bcc15d0e1a21144c48ca4829312e40a485a506c610c425c8141107a0b5e28c84fa829305dc0a44047808e4242142c57b057506fe33d81bf1796040c62041bf81fa4b720bbc4b9028210dc27d851907ce4d441ee8ea708fe19b41d6931d055a1804514414980a6252207dc49f148d039e07d8bc30de60a12029c177014a12e439981bf0292039c02986a704ce41241d0925b050e0a2c16b87a90af60d8e2e98a350bb10b5e1d084b90ba2390c74c8257106621dc929928f124624849a98926837f05dc052839f05b505261bc82b506c615b43d18de9215a1744399828302ee034425c8a3d037e044450884751fae18d42bd857f0516379472183f108f614b40ae803d01b60b5c0a444758ba21ccc39d41bf897245240df437989ae05da1b1c7a302ee02941cf828b06c642b43998177014a12e423a83790bb506fe1d081bf0e7a151c2a2899c86f30ad42db8a11074212e42e885b90222079c23b8fd70aba1b7c2bc857d0afe1d2c23c85310e560de401e886f158111de508873a88eb42b415a81770b6e0d8c2e887330506034425c85b90a2a14cc2a98555037e04442e686df08ee369c6af8d191b0a30ac8ec86951b0106fe1d0813b0e7a016c48081651b8606fa1b1c56d215a05dc70284d7056a16dc1b1854924a50d8e2b681770ba21ccc25c8a1104c20a549298f990b4636c48ac8fd706c611d42c7858d074216e434390f70a62485c1828ac086c70a543f581a50c9a0d8c4e9464d92020d8c4eb899f1bde23922b6c1770ada044489d456d8ba23a6472187fc82ef1cdc4ac83650ba205dc4ad42a182ca151c2b68f84850b19dc5b441778e6e1744399828302ee1cfc1ef84b91296255c4ac8fcf10f2373443b82db12a21b5c4a64283a722256a0bbc4b90e5a1a7c7eb857b0e7e0f7c0bb91490e620f9c29585190e6e1ccc1d085d10d7a0a0c142831d0c9a0e74931828b215a1a5a142c95b12b21d343bb887b1db6246c4a588cf120215140b29264850721dc3b492530742079c193928f0d1e22544589353112505de39f852d0a3214ac2dc851f055e39341428283056a0f7c39b8733074212e42e886bd0e821b5443b85db03da05dc398831f073a1c4c34b41778d3e0e84150895112ae05dc4ad474189721cb239fc4b908fa15ec2e984b908fa15ec7eb87370e6617442a485550e771cec467473da6e6232a39dc95712b2256c4a8927912011cde25c83dd0e5a14642808a108e6712e4948818987ba299c28a8519031211f421b8a108313169c2dc81c303122842347cca1129a252c7b5849f1b190a8648b89d313ae24bc150927f133d03ee07d868e83171ccc13f818a8e67062c1408caa8e5f2ddc5bc822316e9181630289508e5b120423f8519211d1cae25c872590ee057238cc25302260b1a379c6f31fe62f0a384caab1552164a37ccb271652164a379cff32729144612485108dd7135c09a46bb97d60a0465846ad966a2cdc29846979a321a5c6c3408d87da023234dcd1b07f22e4a34ccf1123a10c4e0bc838d062507962df81e48d2f34cc54b8c2a8d0f28442ae86868d2b040c21d883f0f921e9405b469194aa22c4251848d15410ba617480fb178619de07e80f716ad03ee07d867685d30ba4347cbd3020a4e4a346c83312350bc66918ca305e2366a0fed17703f91a2617e87b485eb0bd466446878dc243d22a6c5bd05f60c1476193150a9911be2dd846e889f113c73d45178a2e14a40d14683832e07c233ece0d197119ee6688beb01ea310a329cfd92276194a33bcff317a603cc60f465da512196684a898e8caf06bc8cd834f071a391a321cacd04fe2cb20a2c145028118be31789b309222662317c4a7092a26522e5c6cd1a02172a1afced7149d0d5e1ab897106be263a309d05d182d18164c6898f1f3a26421abc36506ae25fa2f5d2c1055909b638e872103ad09a613682688bcf09b450d45c984da389a2e3c26d263d0dbe136836e827f04fc499418984da06220c3c26d030d03e607c89328113022449945b7981624ca2d9ca03126516c6136899a8b3f09b470e459d8dd624ca2cdc26d270d165e13691888aef09b48c9456f84da38222b4c26d1d69159e13693668acb09b4935456384da402a2b0c26d105515764ed89328a9b)) (q (ReplayFast.packedGroup 6 0x7b2048c5150a3e10940de8090832725541518948812336fc26e809112a105de25084ad112901e603c89c882e702c49be415f84fe34fa0a3c50d0325051669f8271182102ae21f8c14800f02ac1d6814105a2001c60b401b8a1a306a003c0ab05a20504333800702be0ab2003c17305a2050400383ef028d001e0b98007028216ac76984f90a09001e00382730b7e199c0a085fd055a1db400d91470836148c2cd401b8cce05042fe82ad0ed6001c13980ab03b6077c0f18195035a08240a28315001a43cc88540078156050400d81eb02ee07bc9918323075a001a0f7c01b03de169c0a085b905a20c86566859a82ef041c0bb8db683df006c33380ab05a2050415686010bfa17fc68589511476006c3338141055a17f42ff8d0b015607a4649839e80370c8433381410c020ab40d680ab003607bc2b283ee864302ac1d68194856f2c3c5888592832b0b440ca427b957e09ec55d4173875a02aa00dc667003602ac168815f8c02426c0a0401b82822bbc00d82ac8157140c0a080ab0cce0ab430082d11f1d02ce1c184288157057c87c8503028202ac6db82d11452057c055814108c2140c33383b91b6e0b448a382b708e202ca0afc1410a06199c0558aef0bfa17fc6db82d106420ebc1c385ab12a205cc012815e870f140c05581410cce2bbc2fe8ed308350c861d38194816702cc8fd86ba8157140c33383b3015602a4190800b0cfe082400985270a7a26ec1c38317095e32da29ec5270a06199c1d9800b12a20b3c8928e868a4f140c33383b3015602a4190800b0cfe082400982d102821dac1c38a290eda1dac0a083a70836203c37287b30fc50e1e1688141070e49cc7bc85270a4a2af436986db074e106c311880f05fa15ba190c00b0cfe0824168814105720c841f78abd137614ee3b59272841308240a04509834e0ebc99b81ac8a070504168846489f305140d64465a64a2fc220bd39d11cd0b46856814105a24c7415e905d144d0b46168814105c3417423242d1828213e420b82b3263a140c1d383ad056e42b410d81a902821424168834921be391c76942d18282142417082f481330b4413d80991719143613f8271181d11c6238849689d70fec1fb8c2e861f36cc21484ea816712141878dc90165133e66282751961130e659828117d9098e1878af0820f0504083826303d64c72131cff9020e130c0bb8141074e0fbc13182c3024e176c2ec851b258d098e7fc83ef098605dc29d8140820f05048a1814102ee0acc2d384c3228e199c92583b91da601bc1e88263075a3dcc08385191b95130e0a08a2902ee050498e814103d601bc15985a7145e1ce42674461856619943ae85fd15dd033e21b8da7019d05de2b68ff90e620fbc0bb806f147a14320bbc88b0ada05dc07880bb02824c7423084c30a3a27f2261c56d02ee03c405d8141263a11841d381d10afe1b742ec4461875e14f4139c383098505de05d814101e24c742b68ff912a211841f781770aaa1bd44fe83ab180105de05d814101e24c74230856d1ff215c40bb84b916624d44139857b0a321b4c23d45718ada439c0788ff907de023c47580d301e203ac5b744618ada3fe405d84610e6205042b885c7242915c605d814110e646dc98e85710b3b1b740d345719ee6299c2d380bb14e614dc3b580a90ef915b60f580bb02824c741d68a290a8b15141f781ac8abb199c30082ac8a8b15840a0453d8176069c300846104e6168c785915884e7069c0a08951206a0fbc26c827288c30504230856107dd10fe1388c20819f10dc21f80cf04c514ee03782c28a6f199c1d944fb84fe09ec1388ca920ba2f92100c2010406003453e44f38c26289a278c39f0016473a261c41b0281121e1d581a688f31d6c95c880e888b289c2228c1688ef08cc587447581764c7222dc3911c8910c62cc92e884ef14f43dd40b984ee02e210ac5870429058e3ad816281a703c4069442f850625220b2ce0b02c90ffe91881a687e7121c53443bf828245d21dcc4f302810ece133814086cb0c044b143198dca17b2150c7551d623ce20c4c2ab0b39059618c92f681eb2c4c4aa4045919e054c2a98165008a02ec07a894b01e2017c79d8f6b128a1c8c18e8ca1011e2ef207ac18905420594022894f1296254402f80f4854302ec4a68165129602ec02281650972014c15083b282a7059402280bb02a612e41b283b391ba236446b83b3093e494c6c6436582a602ec4a6804500a612e40b280bb12960a86078805f093e2f0c0479317049e09240d3cc170439054e0d38951119e255c0b280bb24a625340228717129614ec07883b300be054c5de80f50162023c1578d64834f059402280bb132a26c44d1900911b505965c88f7712b101164458045099a471c94840458176011444584cd10ee240496a92531ed60784673404582ca255c022871706ee1dc405d84cd147a21dc46c88dd1e6a4dbc7bb88d682cb2e44450836114210116802920d0dda01145c8888f1daa2282022c71706ee3b7c42d90630c4a05943d890fb06ca016c43a8297074206dc0bf8a1d0f2216d426686df0d3e1de443d887f0f7e0a844da8f8507ae01141f981a718ea1e344cb43798aa63acc7a187571ef103d61ff80f50a6d0d960b283771dbe4ac21a9d0c91c810b5e1ce901e8313253405dc0bb0ed20b5c44f8379098606247e493408177) (ReplayFast.packedGroup 6 0x33c0a083c507de080a0b3c16703f50f161d68042876b199c0fd40cf8c020ed400385ff0b4a05041d680cf144e10dc3cf43b587a2001c2fe85e10bca0ed41e29267013601bc0a08cf907de27b417d82c3075d0f462fe8007078a499c0ae8c7c879f09fc61c43b99aca09fc61843b58cea001a1d9c68107690b361668bb71afa0fe46c142cd859a2ed41fd8d7e859b0fdc16643a98492165a1d0c6ff0e0e17b21cac5e30aed06160c28140815702ac13f8d42828f2adc13f8ae48037051c00d438ba26a0c743e84387952a25421b9c24f057d0dbe342800686cb1374421415782ae3cba191c365208d0c662cc8d0e861b2444250890a860f00940ae42df9e660b7a174c0251c7d0b6672986e12289000e38386ff000617b2168ce3f08990b2e37e870506be0fa42f6421da6d60872150c0050fb5057e9368592828b057c0a24209988a03dc5f840b1912202c44c241e39a420a0461b404d805a023c04384c70aa201320becf110f01059e333914282b708b465340eb950622e2050cd2319f608b45ca409b8122001c93380bb01d6026c05091bf078a27b2067c141000e1144514409b800e02ec0a080eb23e216942eb92010bb2145428d845101361804067878707a20582067c1410b7a0e9c06781a681d7001c2d280bb028202442fe80a11ff2176422884550b4a175c28d8ff907de480444c80bb02823c1c20d8e390a1102860a0933b07521724888409b83f617248d6409181d6078c048809b02820c8c161409b813641f481e80a102ce1c7c2d190cd0dfa41a2050c1e3012203ac163831d0136154c83e903d02ce3cfc38f815b01423c34372830d08dd02860ad81e3012203ac16383270136154c83e903d02ba1c7c12180ad08de0284638415b8122078c07582c702ce0c9c18e82431fb207b498792bb22f1026e04881e302ce03ac2a985bd058a0b1c127907d207a4c4c04d8e8b0092471c0c082f903ae0a8426990370c363d0419381db23fe028498783071b4602b60568adb05d62bfa056c2e505c62b5a04dc0eb03c6024483e903d26260bfc79f816702b6026c0be80ad0b461c420bec2c7063a0e5204dc0eb02ce078c04882c720fa40f417f931302b64c3c04d415b9ff21c42056c55302ce03ac38f85bd1e7e40f40e481c505fe401c33440a199be07240f6409b864e07b2048c0ad0122154c07582d10ba6078c16584d3235e1d540be81670df61c7c89081d71d12026c0249225084a37742de903f01420ba40ad84e1033a0a4c10481ed1f2a0b6464842e99b423622056c5530e3e44840b380eb225246bc37d88fc812302442a982d10ba605f407585bd015a087418c844320fa0ba466f43198cce16f48d787551ffe3eaa174c6b9207902b605682d181d615f46e9903c815b059c0be828b0122154c10481e301d637742e982d126b21bf488191af1fea37142258443064e22d40f68ddd0e3e154c2de80ad20fa404c709903885a3154c2e9816702fa1c7c89081e301d60a848d78f27071617a435a8ec6854303143a28181207e1bec0eb903509a6186c212409182fa154c38f912103c6059c075857909ba137c84685d320d20a847db80910302134a150d08d0aa6059c7b785891e7e1c7c890861d15261374270817d01d608747f682a1235e0b4412b92e719210b460f185791bba0824168819d0d190b4619486f703d90a860c0900682fb154c38f912102ce03ac2de836f0eaa169c7458fab207e471c37d84971b720b2c30d817d04f7166c278827384f609fc1408afa82fb121c0d3831d064e1074004800d06e6113c29881c502f90826075871f0aa60504842912106dd078e2a980eb261a46bc2a9930d02ce1bb407585a7210a01247d5903f238e46e4985903b06d61a7c25d81e3119e254440f8151121a207448541e39212265c40f88d682cf0f3c0b3863d0c8e3b1c33083cf02ce18f43238ec723e203ac2a986b5225246ba0b3c167079e08240b383cf03c6154c2be85d31bba1d842c8858902ce0f3c8f880eb075216f48d785f50a823c0c2a6906b21910826716903c83c738b4971416781d6154c8f88dc5235d03ae075855302ce0a8445088f7131e078c150928883c70e840758553261e3c8415088a1122e28f447d8f6711ca287477a859513821bb4807416782ce3a345c8894882cf1d9c0758b7d11ee4a2484a40eb84122e4438f81670aa602ec0f18ca101e21744168930f01a603ac1398c6085a3082492b928884e7495c95a4209841209cc7ac930f212909ce104876702ce03c405d85d10e3e154c2de907d239603ac35486a504e61b3c36986d122420f3c7eb8fd9200e0c642bf81ed064e0c7c0cb819d13e249dc7098351259a35d417442738176001a104c0bb0aa60a840038a4a82cf03c47bb8fa11e163a742be8f3f207a0ea435486a5041207b498786591e1615f40788e9d1e7e0ea47d08a19207a1aa4352820903da39bc98785951eee059c1ac88d312ba42c44bb41678dda23944b689c102ce403a104ce9d0c96131c1938197033a108c3e88603063232420f1c0bb0e3e168c866864122b10246048803b09ba40d428f8515018a297c0f141eb812200ec78d809103d607be12487d083d7024426e90350a3e14540f1c44b084d076e0f690ed03e106f636c8db6812302440168249246106b62c5858909be13841a78351071a0b720cac1f10992))) (q (q (ReplayFast.packedGroup 6 0x9ce00384df0bca19841428109860e00f2066cfeb069e42b409a40bf800e0d441a782d30739014e419804d84ae246a022c0bf07f20512014c045021200a425c80bb052a11d408e85db019a14648d84045897202ec0228053052a21dc844804d04e6023c15783e581f6069a139c4b907d1013605d84b910ee3c5402283e904920132029c4b901760fbc0298205005a1b7c33083e50559014e1f780bb08361b4c33081a704e6014a20dc4b908350fbe25c860107de106e39686df228e450a1f7c60102e5099e333826709ae002c00990ae808b12e40228601052a05cc39681130dbd05ce3699014808b05cc02243e5883a2842142c0bb0516014e1f282ac808b001c25c88770176422451e8f1500b61744142811102521d043ca81a70cc217b402984df07ca011416291a712a10f962dc8a110b4e166a142c4b90706252a084c4b907ca042408e85db050a17621f2c4b907ca0fa60ce92de87cb12e443b80bb21124c5a0adca1f0466056a1edccb9170e36b41198b1719d906d60da8e4087831a1410043b3800e29221d6c4dd03d6380a1d3cfb118e107de003908b03ee05745ec43958b3a2fea040c081129508b629a8fd282b3001c48d8329045a32e417182eb19c231dc0a182fd02b236b2116c00706520cc448d839518ee0bbc1728cf119c21d1476c82fd19da2e1c1168cc2872b001c19483310e46057497d901d16c1026604c83858846252a1c1cced19d20fd46734381810a252a1b3c4e905de21c2192c6b71b290c5e18b92991f750c5e66b8ce9024e2fc218ad04b12950196003806483a7001c70d81d285d30b0c4ac42c5800e2352161cb910085064e003819285833c3c7e642bd894a009a15cc2ed1a1109be00382c483bf001c0fb41a9800e0cc204cc86d18520fec04c416195aa0bac571414182c205020c5c00701e207dc8194185800e45720b0c2ed05d632920a0cd2705de3202086c007058103660038984819f04bc0b040b3894220c204dc95b01360a7c05989548137254c039c95b013601ca059c36101370ddc4a98fe114222562039c007036e256c03981f30b8202cc0fc809a816725544ad92cf1235026e1bb8955036e0c6c04d8a530d8a1b0480192948137001c1ce8d5e80e7001c4ad8377154a4a7c4aa81b700ca026c66b882d273601cc18d888481370ddc5528297074901e60128a288087001c4a4402589e213ca003c1a9030a026c02182bd004a0e143b092ed2022371c2958729000e1acc1a7858f1a9228da003c09b057a06140a08079069e437c00386611522163c25884e280f3026c15e814107822b148d884b1000d00960a08025000e027c856832080df2ad41408ad6804b026c0218185028200941c181df1c8a043406c839f02c1009604d806f004a01e204dc09b075a06a4021409b81660d9c17480cf035205040c582c3073e159c04d831500260b7465b40b386ce06a40a080b30572062a059c0cf02820e7c26b83670352062c36e86d30db61aec26180b325b62fc465c8c4519de0e045c340b383520d9c0a0818b0dba1aec0678007074e0ecc0378185073e02cc26b82e9064a0c5c137820900e50d9e85680ce85d3050406790ad03520c8400340cf835205040678a2684030d9c4ac41a985d205040d48395048608021cac2e9028206141d382430b3e0d2203cc14106ce01e2174c141083a002c29b84f284d30e5413442b79aa609e461b4185856e06144ac42b789f20504003841b013d033e1d6835c813f033c04f81812286289c3428127021a048c224827512aa22641b0898b094e12544c191d3130d033e1ed809f03021a14162409f813e06e40c0409f8b5a06043ad8685013e450c22482b708a209d47698a2712aa1a2c03783e506ca164c6d081b1019e0fa4174856287d3115c22484511cf213f431785190a0e352450a40cf8e1e033c77743e58d0a06048a1845104ea115c22485ad1da6289c4aa867900de470c74283e9201a18bc1f28d4887d30fbc16142b78b0a2c2c15b43db944e06021e8d2cb22e1000e001832a80ab0fa429880550c450c868a1839f0152106c21b85ad0eb60adc1408acf06410f1661882791a9d0ed61da83c507ee2e941388bb2878b35941388d4e876b35ac1388d52875f09ac7888ec087574b342ef438980423f121c0c5f10c161afc11983fb0c650de61ed828886df296c2458a5686b7157405d8cf6865f166c60b4307943a0572168cd0905c635620a6c4df029a199c2f642759a4209d46a9427b85a627b2137c3671391082e0cb81f68407129478441fd833e1d1c19841938326246a0fdc619247907a66648cb904de335a0b9c249271503fe52188a901fe0dea0b3c02103f9033e1838562806f00dc78d40b582e602d2063c0c7238e033c0b3859d0aa60de42d383ab064e1074006806f1ece1dac32b820a82cf033c06385a7238e16e436e827a820f09cc2cd40cf818e471c05d8553087a3dca063c06f071101164eb80451495026e2fe83b480df031c0378cf9000d01be0a083670a8a01bc9339123020e274a037c54502820d6c1b380c7019e251c197806f1daa47dc497406f818e0e041d78ff9013601bc0a0870d06de0b0a067d0f9018f07a40fd85a30a9215b406783dd000e112c27e8f9f018e05042b0839f2285033e0a081fb0ac2033c0b380c783f607a404d806f0282031c168931c83f7) (ReplayFast.packedGroup 6 0x16b4514903506f5079e259894a836b079c44540eb911601de153804280b30f8c03b80590131038e5fe8bcd14422fca058c38718ed001e508800700f2001c071868514221c0c0b980fb064e0d8405881f6800f038c38086fb1ef21a14508905d215a405423586dd04ea05cc07d888b0476001c0da836101d5038e508868507e24c741f8888b0d0a19fc508841b01f611ac12186dd0db6093c8a189e125fe099c0f1836101c5106e03c8a1087e328440b9802520290fbe2ac894a87d308fc72543e58cce09ac1cf82950d310f463a78b868757335c67486c519d90e9630a8611090101964aa806506190ad65638281069505ce0218361056900a60b98028873b22dc4a5439b96de31841fc8c68873335841fc8d66872f04d426b8c16836b18ec0da43738dba09ba067c0cf17f50dbe28f84df0c92109a1b6c42512950d8e580836e86b742b404f43578afa198c7bf85ea868704d41e586de868349c44a54183a1963a440c1433f98e20bec65782eb18e50cee65582ed05d60b8c66a8c6f269e332a198c5fd05e506fe09b81bf111504c60988cbc865b1834113850e865729d40f443298996252a0a7d23f029d0c1e1fc894a820f069c55e810685e748bc0d342d787be252a169c6250c52119c4a542cd8aa2252a164d1f10dda20141d287150fda1fbc7cb882f10a61a7c39a86c90c521214961894a858f002400780510ce10afe8f885fd1aa90ab644e849f135103de97282ad01ee040c62c42ad91de3192003c00706e5000e003800281d7001c0754285800e0f42105c0070415076e00381da832b001c0ca40b1800e02c213dc0070e31038e00380e284e7001c16b41ff800e1a0a0fec00722dd07ee00382f283eb001c16441f3800e10ba0f8c00721a907b600389e483a3001c2b541cb800e458a0e3c00706d9070e0039374834b001c4c44187800e0cea0b9c007230105c600391a082a7001c6f64149800e0caa084c00703e503ee00382be81cf001c16340db800e07c2066c0070651031e00381ec817f001c0fa4099800e0cb2047c0071315022e003839a8113001c4ef4057800e0e7201ec007073100a60038a4c8037001c25c80290d9e0264396801b039621dc2e8839b007a015c508875b0b4e0f7426b851908f6163c05f87e280af001c01e801b097200a436780990e5a072c2e8839d0ffa17d42dc8057147a15540b883630af20c6c8f44057800e12e401486cf0132006c2e8872d03960e6c01e88770e1a0e7453080570bea1b6c0448639088a0fc2044c007007a0cc202bc0070d9e17d43338267067a0a2c2f6909f0c720cc201ec007003612e401486cf01321cb40e585d1073a0e6c31a80c70e8a29841f8401b800e006c2d3865d0116006c02b80290d9e12e42bd847b07ce44b42d3857f0af202ec3fe887724a61cb42fa923921be0ab48568285014a00f4044408b800e022c8988a3d060d022e00384b90036169c2bf857d0e56463c0a4834f0cb9015e0148255097200a4367872d0176441404c81110af611ec1f387fd0db6022c047802d231e05240d3401b897200a436780990e5a174c00d8111150d006e00380290d9e12e42e9851908f6163c2c686a70aaa14547eb80bb0ffa21dc929872d0bea006c1a7834d215a0a140c38057226203ea02bc3630212036a00dc00700521b3c25c85d30a3211ec2c6851501321cb436d85d10b724dac02b913102160f4400d8a110cb9015e2dc84b90052174c28a86cf0a3211ec2c6936b0aaa3f5c3fe88770db61744003888b0176015c9ba860502a64c045dd405794224c7460b4029800e174425c80bb00523a644a5887724a6015c369872d228e026408b833f059a03342e983630a32070c23d858d069e4dd2066c00721be4dd204cc5db0bb2146477f4057805212e436f80cd013215ec073805300ae0c0c2ef40e7800e02642d3857f0afa15e401480cd09721b7c355866101761804142938d0bda197425c88770ba202fc6ea918f2262222c07381cb229209ea04cc007005203341b584b90dbe198474c80bb10ee494c2e885d90ba6145428c85330aaa02642f28173050a071c1b1839b073a1d8c53080bf034a163c0d881fd08fa036c0ff83611312235482f8906838f05cc25c85d9019a00a405d91310396222c073931d052505ce25c802901763a6443b92530dbe174c28c80990a2a176406686ab0ba216e40298173215a117c1a083431fd604d41f24173800e174425c80bb034e491423e858d0b1e05cc181839682e702fc79991310755026635586610131033625c86df0d56198405d80291d3221dc92980cd02e6174c28c809987e217b42808601013105ce00380cd09721b7c35585a702e60d5c1f841738b4e033425c86df0d56437c1f8835b02e5033600380bb00523a6425c887724a6252c16686df0cc217442f284df019a071c1e890df1e4642b40a4828505a604d42168052838f001c2bf857d09be12e42e885b904e638540e381d10b9a14c438e872703f60d349ba41c78a3a071c2ed42738afe15ec7ee40cd817600a474c84b910ee494c4a582cd0dbe19842ec85d30a3214740668273214a11f2139c0070bca174425c80bb10d6070c3f59374819b001c25c85d30aaa14647eb85d909be179405d80291d3221dc929894b059a1b7c35585d10b720d8c1e88765019a163c0d8847d01b6042c139827b0691)) (q (ReplayFast.packedGroup 6 0x160c3aa875b1efe0d4c97a8ff906d2011444584d513ea449c04540458636037401e82f4800701140178025016637443018fcb07aa021477482f9000502ce0228f15033213fa057cd1d05da364203cc30124d101169978409082200bc01282ab172e3c540f78f5500f2374443b802505f20e84381854b09ba28440d480990106102c0f28045017e0e9c71840798a9601e40418185035101e601280790a963afc0128a1105560be404c80cd01060114983835e80f3102c50880451c6226ec43740458b7216042c185850b763b9c1314033a60e142a012c045004a00cc1ad931c80df2de4884810117cd01160378078804b01bc0124033808a00cc12580ae806701bc019816b202900ce0198fb3129602d408e812500de42b41da40af80de4052019c045006618ec31f863714ea0d6c2014033a0ba0d6c03780450bea02bc059803320ba4672057c1eb029900ce0378033015d02ce02285f51efd02be0578512808b02d40228125023a02cc7d98457150a00d42ff8a511f3214941f0854b015e0d5c28940b3816a011408e806f024a02ac1388423129602cc05d80cb07ee42b46a840cba15a353205dc11d04e204f2059c11d04e20494211894b01660fd41fd90ad173d02ce08e8125215a2e82055c423129602ac0598399175502ce1fa83fb175102ae211810d129501160378045015e041a022c601008a033c022806f182e02ac26084cb1b6d02ae0378396808b01bc4a580bb0196011426686850686381405980aa808b032c05d806f12aa03ec2628db7008a02aa07dc94b00de471c43b89571c0618a409340cb817616e403780b5015e04ac2e98515065d02ee05d80b501b616fc06540bb9296180403785650176380c07f83b907f203ea022c94b1c0a36dc02240b381660fd40a24127824e09fc086cd67021a2eb2093c1f709d62d72086c3f71ac503fe1e78d6c81f72ecc13f8b5e806700cc80a40b5816a01bc856905d03d102d603780af016a4c840a3859a819f020c2cb40cb80de02bc321832e817701fc2cb40b580de2ae2054c44b059d027e6c983f91b1901be037817301f6090c0378173013e02a485686dd01fd02a6342931d072901be8e2806f013e450c065827480df42b427880af0bce033c21b839f0152002c333826f12aa02ec05a809f01fe04bc086826524e64afc1b091dd034a01ba086c5bd15960d840e840ff873e02a42f38437015e0d2c15a82811592166a067c24f021902ee8e280b505fe1f1c1908a04816b02bc13780b50bce02ec258924b0edd02ee05a85e7015e451c21b85bb040e11f423f86af0a3e099205ad1c5016a09bc0938123013e133a05ac26f021a027c05a8247019d02d68a1826f016a04b425b894b025e12c470283d0816b027c15b40b3816607dc13c8ba0816730cc13c8d50813f02cc05a809f017609ba04fc0b5013e252c059888b095612a43428a64816b027c4a580b31116052c04f894b0166222c249849f09560ab400d89a2816702cc04f81731296255424e894c816702d424284411132146408b8ddb016502d60b9809f1296255425389528167027c4a5817312aa12444a7409f816602d40b9810d01fe090c04f40ff816a05cc0868083090a03fc28a866706dd03fe05780b502e625542cd85b90b760d841d98495011d02d6059868504dd02ce05a80b3111603fc06c84a3011d03fe05980b511162534251843281ef222c10189a702ee26a205ac0b31eee09ba059c0af25a205cc4aa80af06c602cc08b846123a502ce0b980b3021a25541b191d30b1e16342c383df0b7612140418fd50266255c223806526321082059c17312aa0d8c070810d00ca3f544ab40af8b5616b405a9035015e12142d3857b0eda02cc445931d0296252c07b80fb040a091c21140f7911640d42428c171b6e03dc36f933f07d6193c26c80ff0d2103de60b83cb01ed052e254849f134d02ce05a85ad015e169c2bd814b037a092430080b3182e121437541bd8b4e16b405a814b0af602bc30080b302d735d460b40b3890a05cc235895506c6412c059414ba0ba02d605785a70b5a15fc2bd80b50eda052c0b58123202905ae8a18a29228e05cc4aa836323a602ca0a5d31d0212450c514914703a6472419e820b18f902d680a80af090a169c2d6857b016a05cc4aa83630166412c8e9846b0ad2044c2ff8422816b222c98e9143228e0822059c94b016612744d340af816a052c05781bd02d6144451486dd025a09ba0dec0b5029602bc2d585ad206a17fc51491430dba28120b5c14b050202d4057816b1452450c5ca9147189e03cc83a888a82d7052c13f80b5015e16b40f1816b037a118c60b41e3878a359436e8db682d7052c13f876d016a02bc2d385ab0b5a05ac60b8d73176635b46db83f91296132c44589a5031613947a28cd682d718040a580b5015e16b436e8a05048603ec0978464816b052c05785ab0b5a09fc0f182b71ad640d410286010cce08dc6db91471b1a2f0c235849b1a6e05cc632816b1b2a108c05a414b808616b40a5888b263a0a7461385ad02964c741b98c3683ef30b45ad8c3308460c1a0a5c14b053e05cc170414b8b2a0a7c18b85ad03ee099c0a5822d07620a644a5904312990c5e2d38952853305cc5fb84cb12360a6460f41f78b5607dc4a8429f92aa0a7c18b42678b5625420fbc76d03ee0a5c18b41f78b56) (ReplayFast.packedGroup 6 0x88401686171cd64a4a025cb63027100b6045802d00be4d34025802d02de022c02f934d07d200b4045805f269a03e4043405f8456088c659402980520222025c02d02de088402580f907d20924046805f22a2029457c8e19242e3a7c31091671092045423d408d844203e4016816f0096092402f8e4522fe45ac93d81f280bf251c19a805e805b0884016818714ea180404681f509b60ea4098408d84420a2c04391170119061e0458187034100b604582210d12068401692308343068411a8a40834333041148b828117334c045932d1976089c6558187805a0884918408b844203e4665808b0606021c6ba82e31955022e07c8ccb044245fc10b816f0012486404540f984420bf40f7917f02dd02361498131005a0ffa043d0410692251a02fc05f1fce4a8202fc947010e023466d805f07d23362046d17d010f246c6658b7b026208bc0f68cac80bf0dac820833303720a1c1b590410666061c19a8ccb15d62ba41b5904106660c2c184805f1236393411a823116f632b40258e6d034200b48cb92a1011a021c07c813680bf0c24185833519960e8c1b59041066606e41108211047e08e418d8b7b0242017c78381fc80bf32b486d87cb0fd217c4665836b1f860754430922b0b6e030466e82c500be45820c3c36b030e10a46f1424999c632bc1188ccc82e30c2c17e83030612168457681711096162c574834d049105c60b88aeb04930cd44a3424785ae052c0bb42438312000c0c7423782f20e4c80b847303a9084e1668212845b0b5c0a584808293180c0cc4059834601640a4421380ea1752105c07f01960b5c0c74209831e3a5c0bb42078dce0b72102c2d708f903c607884d0840703c47f4408781e2021a100c0f109a903a607880e8821303c408440e781e2039a0efc0f103bd031e07880c6827704ec44541338266222a09bc137111504e609c888a829b0534445414b8296222a03ec07d111507ee194888a8107020c44540818102222a0fcc4bd111507de25d888a823304644454125824a222a097c12f1115048e091888a8217042c4454117822e222a094c1291115045608a888a825704ac445411f823e222a03dc07b111507860f0888a83b307e444540df81be222a070c0e1111502f605e888a81830304445411d823a222a0b9c1d911150446088888a8227044c44540f782e6222a032c06501ed026e04d895682b7016c0ad41f586564c820f8c1fb050907be11c868883db09a414441eb804a17220f4c02509cd0796012840a83c7009410041db804a0aca09fc025027d075e01285b083a7009424741d1804a0be20c0c025030106f60128a108367009415541a587da0f320ccc3ed07a506561f6865a831f109c4a54189883e252a0bbc421129505d61e1894a82d712d44a54163881e252a0abc411129505561dd894a829b13044a5414b896e252a0a3c413129501f603e894a828b101c4a5413d880a252a09ac64f1295020e041894a825b18fc4a54127877a252a086c63b1295041e322894a81ff10544a540fb881a252a07cc419129503ae2a5894a81bb0f8c4a540cf87c2252a065c5571295032600d865281430094297409f813e2f0a036c0a100da08cc7a840bf8942253205dc1750d4101263158048816b252c73f888a80ff19444a5407592961324445407187b218a440d4069898e252a02cc07f11150126169891a807b29dc78f933d12b100ee25f894a8067000c012803b0c0e0eb481a8e05172e00f43e880691dd209b41c580591b823bec05382391e361c0c1c58f750092152c03a803300e1029e01281d680eb0fb401285290a4a16ec64e83bf25fe135458a8aad0d5a0a4c0788eaf1585016681a806907163ba49ac8025051601642df858504e50166012803b0c0e2e5c81a80690e063c6c136803d1c0a152c0018059080a00cc7184069807640d401e8e05013201d4053806902c616140d98e2510de48da053c025051501d603a803d014e16fc06d8af6814f01d4012803d013240d430380f9206a00ec3038b97014e142c3e882431e3600f4702854b075a000c1f0821303ca49f403c81db10de0c1405a813110d6028c29d40b5804a0a248f2904103ea07c2059c02501f1029e81a803b0c0e2e5c01e8e050a960eb40128dd11f3e404c019927d1efe0b540eb4075804a00f404c90351c0a152c01d8607172e0eb407c88770bae07940ca4059804a152c72090e90311011609a888a807b000c01d83ad206a38143038b97008a142c37f80c9004a0be414782930ed6075c32483e1007a145c03a8fa9208e04c400a823901463fac311403d8a161bfc01281d707c203241458293051e00f40128d45184e025c11c8b2f1766088469889f11c0218646b8403d8a161bfc01281d70a9603241f0828b0526284414782390322021401e805912a902162de87290a6101660ec80ea807b1bfc012876b05f2192418d83ed007a015c984403d807a07b44ff8bbb1b0e30ac7578d32808b065c81a81551ba200ec3038b97019238142a58003010a003c19380370472090c02c8e37021e01143b7408b85ce3352022c1550a96003c71b832700b20c6c01285830b1a16443aa875b25ea19bc5088ff906d2011444584d513ea03940454085a06a00ec3038b97019238146e883ad000600940ab823904860a4c0c7831b02aa152c0128131014a028c0538a110ede)))) (q (q (q (ReplayFast.packedGroup 6 0x3c609f80bb004e00d409086d9005e0024014895703aa06fc0af80f10b7605540b081310316014c2ff8de323ba05b40d28e9f0a9e415a0b0c2af24b2246a0aac84902620abc1ed891a824300a44ab81bf027e255431481210896230c7dc860305e104862258120829343fc4a9412182be45ec2dd802f006a02ec0df813f0bfe0a1c0d281db02aa04c426e85ab27123fec64840bb8052255c2a18485027e0ec401380350b3a069c4aa82970c521b3442b8851100e20bc1fe4029827e00a401380350b3a25540df802902be04fc0048035005e069c2ff844b040606940ec8ee9123648b4316821b06fe287a014c1bf027e0484014844b0176180c46181a5001a1bf43208c91068e391c07e81f3067d02ee09f81bf028100a60df813f005202ec1e483c7028206048308c90817704fc0df82870bfe055477481a48053075409f81bf024200a400a82611922058433e8fb105960522014c19918e20cf40d880bb263600a46724199861e0cf46f5412183aa06fc0eb800d04d6178c0cc8ee90241074e0e9891a83b707546f141d7837e04fc158814083ab002c01341d3843601b20dfc039004f17fc01341b99a3230ac62e8d871776068604a820c82df2b3455880f315a1057e174813f0372112c0d089550b4e16e424283b10bfe230c0d2800b001a00d401c84dd1dd2069c72789570dda1dac648816f1bfa0d1419e815f00ee07da0dcc1a112aa0ba424283b1052e17fc0c088c3034a00e47748e4f12ae1bb40b741a1837a0ba20c3c0e9018505be3148fb527310556461803505e5051e092812f0bfe0bca0a2c12d00dd04fe1748033830200ca09cc391128d04d606d802c8003036c000412787de0b3406d4105871e251a07cc755012203e2081c18105d104060ef800081ff033c096836c81fb0cf475140f99d1227e2009c0131c8e04fa075d1c7024a3a2a064c1b5229502fe7908946812f0b3416b8208811f1a8c038408d83c217542bd80e108fa14b48d2408b8d7a039a044c32712ad021e2f0907280f7065c0ef4029850600a2037c0cf031d017e4aa836d0956080c04f404b928e00de1aa8042804f112c461401b8c220dfa003c0830275000602180011fb233a45c88959000e25540c080bf12a50006000802712aa33a400d8037005a335c48d8295026a0b6c037804b1186030402f404b99ce0fdc12a8b86806f009c4aa86db0001006e36d803719ad0006013895500020f0416d4001804e2554674801b005a335c48d8037052a01bc000813b00be0e0c041400199d2335c0378955037a00dc14a802d12361b7c676828d0526030405e8cc9197201ec00080831986012c1c28a5100a210b416b80ef1d3e048203dc8c3070501be08280fd02062e1c6ef8c448037009c4aa801b037a256200dc02712aa03dc674894d0946123401389551722023c00d83b2804f255c6748027004a46dc03783ab19da18ac48d818103b212b425289a680df009c8db80250d7a33a42fa818106c601bc67786c319ae08f4075828f00f60b5c48d848104f636b2037c027030233a48db83630d7a255c03285f5004a18443fb89f900f601bc04180e1027101ee29c81d904a604045c3406f895a126425289a30192269a013c957011201bc2fa86bd004e44dc97c86650115009e4ab808900de17d46748439011a00b466b891b006e1b0c677861100f6025c65c802719ce115c07f8086812f335c01b824d0526021a046c4390d7a08f4075808d19ce094492787f703d233bc14782870a7232e466480230be6197c04b83b70faa096a075c6bd095606544fc81d703b1023622b8bf101fe05140a38155170e409c0808f8f1b5a076448d406f92b201bc57b8af50d7a33a41d58ced0c561afc314891b19de211c046843901d6049c0f581d9095a254a075cce7070a091465c835d004d023635e913703b6489c2ff81d919720af4673408992ae256403786bd19d202241d58ced0c561afc3148627123633bc04683630b5e44dc16b80eb0bfe0622046cced087211642298bf119ce0e1401183b7048a1fec7c78cb90f920e22044c57b0d7a33a40448cef0d86335c04584390b5211642298ce7011a075c6f3828f19e20bb465c408d8bea1af403d8655115e08847c780271971022e4ab895900de1af46748363245a11ec03d82d6811317d435e91370c221af42fa8655044201ec21c81d308b2114c6738027197222bc1268087a06604ea03dc6bd0bea27e2037cce90d3a17642ed857b0b4a146416686290922127467689a314aa11ec378861119e217dc064405f8276020c03d88c2806f13ec85684d7037d00b6110802d00be021c02d808b006e01bc1148cbf020a344c09d406f806e00b4043808b00b60884689806e806f0224043802d011600dc63786d9011a0b94665408d805a021c045803718de2b9457382211a2a0bbc66a4089805a088436c8192810f08840438a750111021e016808d010e1bbc0d3408d811a25545bc82a300850236110805f005a03e40c3808d1a2605ba0c3c05f041e1bbc01640f98db200b2043c08701f22e1a0b7cb4f16f204ec0818b8081f3017c661822919ad01be037813a811b1cbc045c08b044a08a4655408b80be4d2c65d4087810e022602f820e810f31fc016405f805a022c02f8221005a022409883790d12021a045c617044239aa043c241010d02269bf802c80bf) (ReplayFast.packedGroup 6 0x1af43af40b98d7a4bf2054c17b128d02968de894681471af46db409d9f16251a043cf33128d021635e8fac80f71d6c4a34077835e251a035c33304d501a61a7894680b30d344a3405586a2251a028cdb3128d013e1c68946809743241bf403b96d2314c1fc8c56806b0fe45af4031833a036a003c13501b6001c48d402f92a612544a7402987de02040bb4017859a05da007c3e701be11f2006c08300890026004800d002e003c03a81e700d200ec09e80fb005228dc02c86b7010a18647418f070392031a014c029052217fc0048017001e01a403a800d03ce00ec2dc8157090a00bc2e780c712aa01dc4a7803101ea256c3648bc71876213c07980ec8063028488881c51c2100be0218029050e0a4400b800f00d201d4073822112aa01dc0f3816302ae121409f802f145e03d43648cc719d632d45c28bef109e17c40798813017221344a7402f8052005c007806900ea079c0ab895919de015407a916906b2002e51f8946801300a400b800f00ea079c0ab84dd052202a4004800b01d205ba014c017001e01a44aa807500ee079c01d816302ae03ec09f8053006200bc29084dd00d63eb47cb8028806317fc2dc82f3006a2a148af809d0b464d6a017c00f027e005c034895500ea01dc0f3802f23e203d435b8d0d05da35ba017c017001e01d40e885a7001a079c01d85b901f604fc3b58f730062031c10e81a7035e3e42006c017001e01a44aa80750b72058c09e815701f604fc006891b054a039c0178832806300d48af809d145900360078017007616e409e8157027e0c9c18d800d0072065c6e892bf03360c8c65b400d80ea079c03485b9027a055c07d8f4922d2034c02581a3001a180c1b289f10dc21c3c38580b3010a1864018400d8b72393c63e8f0d13e21b9c16e800d0151012e0c880fb1ff23dcc3868140806303d46354027a55a2402008ce9f128d003e00b802702ae003c54280a90012002c008884900f6030a008c44b001e47fc0548a85002e01440b581570b7617fc018802702c604f407d813f123600440b681df031633b45c38cb900aa0a1c23981cd199233bc12c8ce48023012c29880110cc218647888e9280972b7c1758b0e8023003400480110636081c64840118a42077c0c5853919da2e1c65c8cef050e332481882591986339418890ce801f005c028816b089604f400880a3010e05d426e85bb004e03ec242800f03be05b4298804b0e2a3fdc1b5804e81471984241404f92aa17fc349835f172e1d6c4ab876f0dda254c754804f01b1003e0088017004e003c0ab8054810f00440078027002e055c03dc10900ab14e45c380f31889004600b815700a205ac013800f027e03ec225817508da021c08d828709ba16ec2ff813d00aa00448f990c500f613d427b814080f71374708859304ba07943b58ebf00f6367c65b40118022039202ac109197214e46648cef198640c45c340118146004402a40878476039a02ac1ab1091003e00b817509ba0144225802702c604f40ab80fb027e01542dd8053021e457c425800f086a498a02ac01702ea1374028816b0b76112c2ff802702c6055c07d813f034e030c2db82f3271211cc3ad92730166014c712861f00a901462258027002e055c10086dd010e02a426e801702ae009c22582010dba021c018816301f604fc05d80ef0b3a0294074805100a503be013813f002e03ec0ab81630062112c10086dd010e043c05dc0c30176003c8af40bba20e246c029810903be16fc18d816d219d021e004800b006a061a035ca85034d01662ff8f808063005c0b18157027e01b409f801701f6055c09e8163006100be0178b2715f608cc5544031844201ac0178b4308ee2ac2013c059002e055c0b18027027e00c448d8a1f02b629fa02cc01700b200c40138017029a04f407d8171042e021c10c40598062058c09e815701f604fc26e891b00d600ba018c0310c06005c0a6813f02ae07ec0a5802703b2058c12b805907aa02ec89b86610c3a0e8205dc1d9002e009c0b181fb2446255202cc603001600d485181a702620cc47d6914d1bc6199c8a7876b0eda0ebc0d780f5168e164a018c01702ae04fc0b181d904ae009c0fd814b029a00c433e8cb7150a0bf46cf825d243d00c60d3813114e617fc6f2914f229a01441798e9f0eb606bc10f92730bd213b407e8c7c805f212c91d402981ea2caa013c13f024a04bc00b81fb029a051c08c814b02c6055c0d380531f5a028407a8d99178e349463581a11875005e09f8029005e049409780270072002c22585ff034a069c08c815f1bc6005c0a3875b0b56003412e876f19220b7419e837d0062036a00bc13f005200bc092812f004e002c0d38de3089617fc0d284dd002e002408c812b02be1af436c81f90da2014c85183e500b2036c2df8f33042e087c02182210c1202ec0dc81c91b4e13bc86740bb817603bc1d18d6c81df17c47e287cb0fd218c4398809881770e8c6884059825604bc36c805309ba05cc2a78191039607cc59c8058805f112c017815f04060a540d2402f805e057c01481df021205b42df813f09ba153c0138009078e080c02cc6d900b2014c73a90cf0636074a02cc2af1236074c73a806c805f057c014819d03bd00a62258121017600a40ea81bf004e002401a802f01e203dc0fc81310bfe378c07781a51d3e02640b6854f00b1)) (q (ReplayFast.packedGroup 6 0x58c0c981ab057e02841b5869f031247b40f440579a220bac6464049864e0c6c4ab80d300ae0124073405b83ce025a013d291004e246c044817112ae06b40d592850fde214c0bb402780a2246c0098361238e002474585a70aaa16e4013805b00c2088c55885f50322012a02dc05b00bb05d4083810d1fc9016e02c836c804f06747454013919e4a4402880270aa60244009862506c206ac8e38163001244d402e89c300d201641b6805b02ba4cc40c18c8d0dda093c0c24069a012058a02ec02706c201448e38009226a058c00981ab00ba061c79d891b063a40244b2405d80a2009c2a980130c4a0174759874b0eb206cc76b405d804e0d8402891c7001244d40ae80130c4a154c02c836d00b6013c74580c702c6024437686fb0306029c4d8872103ca03144b28c9105f60bf416f80b90c4501664f080cf0df6029a027c2cd03ce0402013c16312ae42ec4a8805112ae4a442d3801303020b342dc84dd004e43a437f809900f2033c0534027835601444ab8547252203741aa801312ae06b448d805103020b343128171035602640548027009e33a410e82d1018e14ac11c80fc809f079c10f81b11ae1009e0288013035a246c0c082cd0c4a0d841278027001203fc053402780de029a009d291119e0d5402885b906c206ac2d3807b004e154c8e38e8b018e3acc72480770bfa074437d815d1dae013c009805900d2072402e859280d33c3408d80a3015901762c38469041d016603b807b00d2016407d81fd021d013e2d3807b1d661bec0538e8b018e01dc8e38553063a013c0bc891b011603cc02e82030e123e6c37c4027835601440b88355119e009c4ab80df0e2e256a06fc9570a8e06ac0e140278b4e024405f895701be151c013821a81cf361c1288d5e81bb169c10d836b057d02260d4929106d6014415f815f03ba07ca028c1ab12a6062c044891b00a2255c02fc1ad00bd014602881df033a039c0448051021216fc0ef8953031606ac06e815502ae08a416b87450e86065c4f88adf05de2d2a06ec5bf02da03d448d806101ba065c3a28d9705de327a06ec91b070a063c09f851f01ba183c18f926081eb022c5d540898112039e02881df0ab6255c1f7818112a6062c0d5805e811301440ef808912a6062c94a883b10a6039c02881df035607c41b5805f0c4a06041c0818f0a560b5c07a869f031103d63c3821f0261039e0ab815505ae01441b0800903be0fbc1c0836d0c4a06ac4a9818b064e255c02fc53f040d01464a9818b06c206ac674815502ae002416b805107de057c1c0831b06da0944125833a80a301440af8953031633a40ab815505ae0d8400481ab19ae017c4ab80e7050607c2073c95301ea039c05f40f5804e07c2073c95326ba1d5407b81f080a3057c4a9818b19d2055c0aa82d706c20024115805f12ae014407a8237025e07c2028c95303160d8467481570012055416b815f0456017c4ab929510821fcc0f4836b01ce094412780510a3a0db202fc0cb00fe093c02f422b8356335a114c15706c2055400482d70739057e48d808b0059040616b821c81eb04040ef815502be11cc00540d381a603d2025c04b01e9088e79680f48037006c07a40f981f203d2038c07101e9056e0ad80f48207040c46141578206055c07a403d807a03d2024c04901e9055607a810302a9023e04780f4843f2c4c07a421d8206090a0a6c14d01e9051e0a380f48413040c104408b811603d2001c1030005017e081805f01e9025e081809684370b2407a413d81ea040c09e40658206019407a402f805e03d2098c13101e9086607a81030619049609280f4842f105c07a4215886203d2108c1032411083e08190a2840f172c07a416982d203d2101c103042908062e180f481e303c407a40ef81de03d20fec103271103b607680f481d303a407a41fb93de03d20fcd18d01e9039607280f483eb4d7c07a41f19d5203d20f7c40101e9037e08180de83db49d407a40d981b203d2061c0c301e902ee05d80f483d7205c07a41e9905a03d20f2cef701e9076e08191fe817302e407a41d79eae03d20ead05b01e9074e36380f4839f177407a41cda05a03d20e5d28d01e9071e78f80f4838b15d407a41c39eba03d20dfc87d01e9028e07a8103014506f656e80f48373040c2764085810a03d20d8d15301e906be36080f4835b18ac07a41ab854e03d20d2c2a301e9068e0818e3301e9068624e80f483371b1407a41998d7e03d20cac4a101e9064e25280f4831712b407a41898d9203d20c3c62d01e9060631480f482f71b2c07a41778d9a03d20bac6fb021a029a0b8c0f5094a058a07ac0f505d1053e85e814f039e003e2c7800e829f42f40a7416f8102001a0b5c1031c3d058e081894c80db01b48c1916b06060b1a0b0c2cd0311034e8b480d303e6015c589915318b5012e35e804a82bf116c4a3401b8d7a006a07cc6bd01f1056e35e837e82af1af410141558d7a0802009c013128d053635e89f8828f1af40ca405f8d7a017a09ec6bd0661019635e806482631af4192412f8666071a092c6bd03250486199821c823706b44a3410f88f2251a07ec313128d03ee400894681ef0ccc0f840f5837a2552079c5b3128d03c635e8e5c81df1af482a40ed8d7a19aa074c6bd0bf5039e19981c281cb1af492a40df95e6251a06cc6bd0fed030e35e8e928177) (ReplayFast.packedGroup 6 0x9400f80290b4e0b340278213023a042c02d83a501c900a61618001004a007c16b891b12b2001c00581b7026a0fbc014802d043a17e4085802781b208b2012c2c302c6010c000891b034a002c0038361018225640db91c7026a01e42ad82d7010200a410e82090bf20434059400182c60b0c01281a10002001c005895901d6255c67481b5004e256c021895703020ddc38b9355119d009e0b1803d268100961618001002f0b341ee895880030b0c003800b036e005c16b895901060094060800107de00a40138035028a17e40594017836e019c00040078586002c0db85bb002e069c0028959036601ac018800702c606846748b3f0002364c1938191033e43240a64007858600c400581b7002e01ac4ac81b3034e199c0f185bb05ae001c0288035025a00a403f8f530166076c18d89f102823c4416c403182c6002c0db801700d600c448d812500f60b5c0b78051024e063c9708077010b06544a9407b82c601e60d08d6a806304dc018804480d70b0c4ac85a700d60d0203bcd0917560894695406b82c606840358ce880df0e940a6406b8586002c0da8959002e06cc0d380050586010c4ac91c712ae06dc467806b01f20a0c4ad857303f501ae0b181a11b2501a615c8d6880c34e840b140178586005c0198958802f058c00581b7002e00ec02840578b4e4a8a028c2c312b2014409d40178586058c02180570016256403491a9238e06d44ab8017039e23741aa8e7d138602fc04c401f9236051c030401785ae005c00f8111010603a41164069801606dc06d806905ae00a2034c163036e036c0d08067024a35aa033c16303420c9c18d89570302254c18c894480c3058c02181a1034a061c6b34059874a056a02bc1b700ae07fc02b800b036a1c9202bc2c302c6256400581b7027633a40d0805182de0b34982404d8a3e3b3a024c21502c5011e0b18041832a33a201dc1a119d100e60b181950b32255c16185c512b220ec10e88530c4a05ea01ac3ef0702063c004836c80570384015858f03ee0aec046402b83ee038498c808c804f0fbc1044023a3e246dc51786ed090a1a7c0e240218ea607ea00fc2d703ce058200ec14b0629002e0098042800b078c1468049001606bc00f85f1046200140108023186e30ec0048c31107e1f0c3e28e170fba288400e8c0918560214077861d020a052c8fc80348047008c0f1801f0be2002c118800500420a340518287027a1dac3b68acd159e0482011c02305da007a011c1e3003e17c40058231000a00841468c3c804302540b3401d87460aa2002c005004604ac08a8c44800b078c01180090c4a00ac1cd81e3051a002c0d7801f0462008c004802b007217c40a58085003a2d345b3802102ce0014196401d8be2436c00e87c90f3a009c0338041179d00e63128b6d18be319c5ea82a1041900ae0f1800b003e08c40d780a3050e189401d811919dd008e005801f046217c40d781e3051a0a1c024862500460114015827d00421f243ce8039004e01845e040398092189404f800b003e06bc0f1828d050e0114024862502d600e403082eb193500ae0f1828d009218940308c34804701240118c64803f028c024801f1a41008e0888ce8803f007c09580a31971007e00581af03c60a3405182870c4a008c0c3802b00121a6c01d8047010a11745ca83f9003e2fe46258e35012a00fc06b40478c4a014a01dcec9009900ae00581af03c60a340518287009218940154023801606bc0f1828d01460a1c0248625004600ae02280611a3d008e00581af03c60a3405182870c4a00240a5802b0076021419b804716ca2e3c5a88b8900463efc71a40478c4a007c0238bcd188e3b8462540478efe1e643cd8e170f4238d4071403b835e346c5c98c4d17fe008c11a877f205238d2015c1e301460a1c08c80531d9232d2005c1e301460a1c68881e3051a002c1438049183e00ac5ab812b17cd00ae0f1828700160a340248c1f001230741fc82330fb600fc5e8811917cd002e0f180a3050e012431280210056002c0558bab007617fc86d8233000a1f243ce8067020600e402b400b8056028c0f182870076024c005403b8be21894106816710660bac17182ed16e22e9c5d8814305fa391a005c1e3050e00ac00480950076002c6298119199d00ee051866703c60a1c31282210466061c4198b6902962be408c914d00d60042005c095000a18940f182870056002400583f9007604645bc400b83c6028c333828702961f6c5b481191236095c042914d00d62ebc005821e8057012402880950146078c14382eb05c601640348c55191600ac0234069822a316202cc059022a31440a18c3e80b30b440a18c8a80a3078c14380a3051a014409e85f102ce08840c3822705c602046988625019a06a439182fd0612032c02c8b1f164214c2028c5f103c60a1c028809502ce08840c382270102033417682e31a5e0bf46ad40518092078c143805118aa04ac620405183c60a1c08a82ed1ad101260cd805103c60a1c333806900923592034c1e3051a028c143819b033212143128171008a01846118d0d175e0834002918680c3028c0f1828700a64554077405183c60a340cd80a3050e17bc1fa8c271a2200840b8843b076e1fe405b4049800617fc0d14027a702059a009c02700c201445c88959002606ac0c68283009101860288b9112b2))) (q (q (ReplayFast.packedGroup 5 0xce6d58042806307b40b1402d8abe010a014c1d70085009e0ea8042804b073c0b1401f839a010a00ec1c702c500660df8162802f06f40b140158856058a009c1a5008500361ba8042800f06840b1400586e2010a001c37700850006021801305862564001800d000207840b98017000a4d6400340058586005c006800102e607840018959000a04fc89a800782c6254c4a88387208500160218163002e000c003801503420034000817306c200640578069035e00140d380c1023a05ac02980f11b15006616189590e0648140ae8c9e802b000c00a801901da007200cc163002e000c0d0824b0e8a34841768d96802f058c00181a1002a255c0c08d930bea01ba007c1630342072a006c1630076000e00a8007040a15ec00080b5000604dc023800e8007010c00a8205086a001c0008003042200341058361018205cc86181530086058c00a82050af6000405a800700060d84146858f0b1a01540428338801b010c00a820506c2001c0008003052610d410880c1045a246c0e093432185000e161804312b2011400680031236069403040018002240200ac00101c22402003c00701c2045c00a8001043233a2003c2c300860d840ec891b12b2001c094801905ae005c11682050b1e2a041c2821d027e01b409340198086058c003812302520d840ec891b000211740d08187003e00642fa801a803330cc5df8c63007e006404a80d4803f010c1b081d91236001c09485bb009a120428c852d0a56393400f801d890201342dd801c803f058c0d0828f04bd001e0b180150082001a00ac00100562402003c163000e04cc0008911029e00ec03e40078586010c0b1836103b2246c14b8959023e03040038057001e166400f8201002a1a7c87592ae803f0a5c16b8017045a0fbc34f8038802b058c0008599030e0804433869f107212048578f7d07ae3ea413b890e801f00040078910800f0b0c48d89590002011c0078911119603ac2d38213028e001a007c04306c2030405e923f002a003c83b401d8a5a14642fa804a800f058c0d08187003d00060b180430002002c1b081d91236001c0d08187003a364a00fc063177d00760218007001600041b081d9003a17d402c401d82c6001c00580010342045c67440078586002c000895905ae001c065821d020e043400b8113048e007c00e857b0b1a1d143b7401f8586256401980c326b21abc0dc8e850281005e161895905ae032c10e82050af60172003c2c30086001c16b800b00020d840ec8959036e255c00f8127002e087200fc06519d1005e16b8001001604a408b80bb004d001e16180168003010c161800b000e00041b089590182) (ReplayFast.packedGroup 4 0x3e467800f006e2404005817302da029404e80e1043e06c4677400f801e00544678953005e005c4ab8033128a0c6c48d812500bd005e00b8049106a06dc4ad81f3043e06ea00bc2e91f560dac02488410fe600a400e4015801e233c0f182e90002002400a801712ae44d44a9895100360076193891a803700f418f8944802f078c398804712a5005600b851b0ab6255c00d891b12a60c6c00a401b85d21d5400084850016052c009801b003e1a7c3c4836b005a254a00dc001090a002c0a588571d6e052200bc2e9001600040a5801712ae40fc38f86af0d620c9c742874b0366006a00bc2e9001600040a58953002a0a6c0128950802b00cc4a2400f8016003c2aa804d0029003e00e800f0016013c0fb8015036a012c4a781f912b50056174801d000e003c0db88e7042e236c00a8031002e01c4468881512ae05946e6804111b9013e1748007001e002c2d380010baa471c0da895711ce236c00a808e803b0ba400585a7042606d4467400f85d2002c00782cd00ea0f72007c2e90016169c06481d10eaa06cc0be869f0122255c8f886ed000e00740e988dd10a21524007404d83ee0002025c2c316fd010e1608042808f01cc02140458136010a020c36702c500fe1f98162807b05a4021403b9d2a058a01cc48902c500d60b181f50085)) (q (ReplayFast.packedGroup 3 0x246489a803b1385001e0c08007001a256a008c00b009a0002006c00105d247c437681c50d3e0282002c00d00020ba400580b503c2012c0c0802312b60034005800103c2012c01580b5000a00444a28035129d00160028020801b00042d382e88003254c00780150002004c4a2800d0e360bda00ac01712b5004e01b8013010e254c00b800b01c2087c00d4013802a036c00b8013003a0114480401d801e005c00081f30086254a009c01503c6002c0098cd703b20562009c013063a246a00dc087129e034401c4001890a00040174017802e00dc05f4017802a0264174801526b205747d580370272036c058401582fe) (q (ReplayFast.packedGroup 2 0x7ac48680031dbd00260f18011001e0014174800112ae471c0049135001a243c4868151007d00360f18011001e0ba40008957238e002489a800d007626c2006c1e300020ba400780070006255c8e38009226a009c00c87ff0f6207bc9bd891b063a2592003c2e90002003c00281e3000e255c8e380910012) (ReplayFast.packedGroup 1 0x60ba4000800507b9000e0018001001601d2002c003059a0002001c011000a003c003800903021c5c831885b105e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27488 : (runProg 6 (evenMask 217) (s27488,get4 s27488 0) p27488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h64 h78 h87 h90 h92 h118 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u26 := (R (R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87) u90 90)
  have good : Claims4 f s27488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z5333 u23 23) u87 87),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1862,Z6944,Z1862,Z1862⟩,(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z185,Z3886,Z185,Z185⟩,⟨(R u30 Z1112 30),Z5739,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2047,(R (R Z7201 u64 64) u128 128),Z2047,Z2047⟩,(R u118 Z2772 118)⟩,⟨⟨Z366,(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),Z366,Z366⟩,⟨(R u92 Z1390 92),Z6308,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,Z7418,Z2205,Z2205⟩,Z2983⟩,⟨⟨Z567,(R (R Z5147 u14 14) u78 78),Z567,Z567⟩,⟨Z1599,(R Z6773 u16 16),Z1599,Z1599⟩,⟨(R u109 Z2319 109),(R (R Z7802 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5478,Z989,Z989⟩,⟨Z1885,Z6977,Z1885,Z1885⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4766 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1218,Z5838,Z1218,Z1218⟩,⟨Z2063,Z7285,Z2063,Z2063⟩,Z2790⟩,⟨⟨Z392,(R (R Z5079 u14 14) u78 78),Z392,Z392⟩,⟨(R u92 Z1456 92),Z6452,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2233 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u92 Z611 92),(R (R Z5164 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1625,Z6812,Z1625,Z1625⟩,(R u45 Z2337 45),Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1024 92),(R (R Z5539 u23 23) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1967 u54 54),(R Z7056 u16 16),(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z2665⟩,⟨⟨Z285,Z4878,Z285,Z285⟩,⟨(R Z1249 u87 87),Z6056,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2088,(R Z7315 u16 16),Z2088,Z2088⟩,Z2847⟩,⟨⟨(R u65 Z437 65),(R (R Z5099 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,(R (R Z6672 u64 64) u128 128),Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z7572,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u92 Z3082 92)⟩,⟨⟨Z750,(R (R Z5181 u14 14) u78 78),Z750,Z750⟩,⟨Z1771,Z6871,Z1771,Z1771⟩,Z2435,Z3467⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨Z1077,(R (R Z5575 u23 23) u87 87),Z1077,Z1077⟩,⟨Z2017,(R (R Z7157 u64 64) u128 128),Z2017,Z2017⟩,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨Z335,(R (R Z4917 u14 14) u78 78),Z335,Z335⟩,⟨(R Z1306 u81 81),(R (R Z6232 u64 64) u128 128),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5130 u14 14) u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u30 (R u26 Z1530 26) 30),Z6731,(R u30 (R u26 Z1530 26) 30),(R u30 (R u26 Z1530 26) 30)⟩,⟨(R u45 Z2298 45),Z7667,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z812,(R (R Z5230 u23 23) u87 87),Z812,Z812⟩,⟨(R u107 Z1818 107),(R (R Z6916 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2506 113),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z5338 u23 23) u87 87),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1867,(R (R Z6958 u64 64) u128 128),Z1867,Z1867⟩,Z2575⟩,⟨⟨Z189,(R (R Z4752 u14 14) u78 78),Z189,Z189⟩,⟨Z1127,Z5776,Z1127,Z1127⟩,⟨Z2051,Z7230,Z2051,Z2051⟩,(R u118 Z2776 118)⟩,⟨⟨Z380,(R (R Z5064 u14 14) u78 78),Z380,Z380⟩,⟨(R u92 Z1394 92),Z6332,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2214 43),Z7428,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2993⟩,⟨⟨(R Z589 u28 28),(R (R Z5151 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1605,Z6779,Z1605,Z1605⟩,⟨(R u109 Z2323 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z5503,Z995,Z995⟩,⟨Z1889,Z6987,Z1889,Z1889⟩,Z2645⟩,⟨⟨(R u65 Z237 65),Z4798,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1222 u23 23),Z5982,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2067,(R Z7294 u16 16),Z2067,Z2067⟩,Z2818⟩,⟨⟨Z396,(R (R Z5083 u14 14) u78 78),Z396,Z396⟩,⟨(R u92 (R Z1460 u90 90) 92),Z6476,(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u107 Z2237 107),Z7489,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z634 45),(R (R Z5168 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1657 92),Z6822,(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u109 Z2360 109),Z3388⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1029 92),(R (R Z5544 u23 23) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u118 Z1979 118),Z7070,(R u118 Z1979 118),(R u118 Z1979 118)⟩,Z2670⟩,⟨⟨(R Z295 u78 78),Z4894,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1253,Z6080,Z1253,Z1253⟩,⟨Z2093,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2093,Z2093⟩,(R (R Z2864 u54 54) u64 64)⟩,⟨⟨Z455,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),Z455,Z455⟩,⟨(R Z1513 u94 94),(R (R Z6708 u64 64) u128 128),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2269 107),Z7607,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u92 Z3098 92)⟩,⟨⟨Z756,(R (R Z5185 u14 14) u78 78),Z756,Z756⟩,⟨Z1776,(R (R Z6883 u64 64) u128 128),Z1776,Z1776⟩,(R (R Z2459 u16 16) u64 64),Z3495⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨(R Z1093 u81 81),(R (R Z5580 u23 23) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2023,(R (R Z7166 u64 64) u128 128),Z2023,Z2023⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z349 u87 87),(R (R Z4923 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1315 26),(R Z6250 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2177,Z2177⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z531 43),(R (R Z5134 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R Z1543 u14 14) 30),Z6736,(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,⟨(R u45 Z2306 45),Z7676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z822,Z5253,Z822,Z822⟩,⟨(R u107 Z1830 107),(R Z6924 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2512 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z5367,Z970,Z970⟩,⟨Z1876,Z6964,Z1876,Z1876⟩,(R u113 Z2602 113)⟩,⟨⟨Z193,(R (R Z4758 u14 14) u78 78),Z193,Z193⟩,⟨(R u118 Z1137 118),Z5791,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2055,(R (R Z7247 u64 64) u128 128),Z2055,Z2055⟩,(R u118 Z2780 118)⟩,⟨⟨Z384,(R (R Z5068 u14 14) u78 78),Z384,Z384⟩,⟨Z1404,(R (R Z6348 u64 64) u128 128),Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R (R Z7433 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u92 Z597 92),(R (R Z5156 u14 14) u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1614,Z6788,Z1614,Z1614⟩,⟨(R u109 Z2327 109),Z7835,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,(R (R Z5528 u23 23) u87 87),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R (R Z7021 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2650⟩,⟨⟨Z263,(R (R Z4820 u23 23) u87 87),Z263,Z263⟩,⟨Z1241,(R (R Z6026 u64 64) u128 128),Z1241,Z1241⟩,⟨Z2079,(R Z7301 u16 16),Z2079,Z2079⟩,Z2830⟩,⟨⟨Z400,(R (R Z5087 u14 14) u78 78),Z400,Z400⟩,⟨(R u92 (R Z1465 u90 90) 92),Z6528,(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,⟨(R u107 Z2241 107),(R (R Z7511 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3052⟩,⟨⟨(R u109 Z663 109),(R (R Z5172 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,Z6827,Z1731,Z1731⟩,(R u45 (R u43 Z2383 43) 45),Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1033 92),(R (R Z5554 u23 23) u87 87),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u118 Z1985 118),Z7107,(R u118 Z1985 118),(R u118 Z1985 118)⟩,Z2674⟩,⟨⟨Z300,(R (R Z4909 u14 14) u78 78),Z300,Z300⟩,⟨Z1292,(R (R Z6166 u64 64) u128 128),Z1292,Z1292⟩,⟨Z2097,(R Z7337 u16 16),Z2097,Z2097⟩,(R u118 Z2869 118)⟩,⟨⟨(R u26 Z475 26),(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1517 u94 94),Z6716,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),Z7618,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z773,(R (R Z5189 u14 14) u78 78),Z773,Z773⟩,⟨(R Z1780 u97 97),Z6889,(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2479,Z3501⟩⟩,⟨⟨⟨Z173,Z3876,Z173,Z173⟩,⟨(R u30 Z1097 30),(R (R Z5586 u23 23) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2029,(R Z7177 u16 16),Z2029,Z2029⟩,(R u113 Z2726 113)⟩,⟨⟨Z353,(R (R Z4970 u23 23) u87 87),Z353,Z353⟩,⟨(R u26 Z1327 26),(R Z6270 u16 16),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2195,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2195,Z2195⟩,Z2958⟩,⟨⟨(R u107 Z548 107),(R (R Z5138 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1576,Z6752,Z1576,Z1576⟩,⟨(R u45 Z2310 45),(R (R Z7686 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3211⟩,⟨⟨(R Z826 u78 78),Z5263,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1841,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1841,Z1841⟩,(R u49 Z2526 49),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z984 u81 81) u87 87),Z5473,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1881,Z6971,Z1881,Z1881⟩,(R u113 Z2612 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4762 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1212,Z5807,Z1212,Z1212⟩,⟨Z2059,Z7276,Z2059,Z2059⟩,(R u118 Z2784 118)⟩,⟨⟨Z388,(R (R Z5072 u14 14) u78 78),Z388,Z388⟩,⟨(R u92 Z1446 92),(R (R Z6400 u64 64) u128 128),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2228 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u92 Z605 92),(R (R Z5160 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1621,Z6801,Z1621,Z1621⟩,⟨(R u45 Z2331 45),(R (R Z7847 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1017 92),(R (R Z5532 u23 23) u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1943,(R (R Z7030 u64 64) u128 128),Z1943,Z1943⟩,Z2661⟩,⟨⟨(R Z272 u14 14),Z4863,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1245,(R Z6040 u16 16),Z1245,Z1245⟩,⟨Z2083,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2083,Z2083⟩,(R Z2838 u87 87)⟩,⟨⟨Z404,(R (R Z5093 u14 14) u78 78),Z404,Z404⟩,⟨(R u30 Z1471 30),(R (R Z6628 u64 64) u128 128),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2245 43),(R (R Z7560 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z746 u16 16),(R (R Z5177 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1755 u33 33),Z6858,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u109 (R u107 Z2409 107) 109),Z3439⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R (R Z1064 u17 17) u23 23),(R (R Z5562 u23 23) u87 87),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨(R u118 Z1989 118),(R (R Z7117 u64 64) u128 128),(R u118 Z1989 118),(R u118 Z1989 118)⟩,Z2678⟩,⟨⟨Z328,(R (R Z4913 u14 14) u78 78),Z328,Z328⟩,⟨(R (R Z1301 u81 81) u90 90),Z6176,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2101,(R Z7345 u16 16),Z2101,Z2101⟩,(R u118 Z2878 118)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u30 Z1523 30),Z6724,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2277 107),Z7637,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z808,(R (R Z5194 u23 23) u87 87),Z808,Z808⟩,⟨(R u43 Z1789 43),(R Z6901 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2485 u128 128),Z3521⟩⟩,⟨⟨⟨Z178,Z3882,Z178,Z178⟩,⟨(R u30 Z1103 30),Z5671,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2041,Z7189,Z2041,Z2041⟩,(R u118 Z2768 118)⟩,⟨⟨Z359,(R (R Z4977 u23 23) u87 87),Z359,Z359⟩,⟨(R Z1385 u28 28),Z6296,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,Z7406,Z2201,Z2201⟩,(R u26 Z2965 26)⟩,⟨⟨(R u107 Z557 107),(R (R Z5143 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,(R Z6767 u16 16),Z1584,Z1584⟩,⟨(R u109 Z2314 109),(R (R Z7722 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z883,Z5324,Z883,Z883⟩,⟨Z1853,Z6939,Z1853,Z1853⟩,(R u113 Z2551 113),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z5335 u23 23) u87 87),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1863,(R (R Z6945 u64 64) u128 128),Z1863,Z1863⟩,(R u113 Z2556 113)⟩,⟨⟨Z186,(R (R Z4733 u14 14) u78 78),Z186,Z186⟩,⟨Z1122,Z5753,Z1122,Z1122⟩,⟨Z2048,Z7210,Z2048,Z2048⟩,(R u118 Z2773 118)⟩,⟨⟨Z369,(R (R Z5061 u14 14) u78 78),Z369,Z369⟩,⟨(R u92 Z1391 92),Z6320,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2206,(R (R Z7422 u64 64) u128 128),Z2206,Z2206⟩,Z2984⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5148 u14 14) u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1601,(R Z6774 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2320 109),Z7803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z5481,Z990,Z990⟩,⟨Z1886,Z6979,Z1886,Z1886⟩,Z2626⟩,⟨⟨(R u65 Z231 65),(R (R Z4767 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1219,Z5843,Z1219,Z1219⟩,⟨Z2064,(R (R Z7286 u64 64) u128 128),Z2064,Z2064⟩,Z2795⟩,⟨⟨Z393,(R (R Z5080 u14 14) u78 78),Z393,Z393⟩,⟨(R u92 Z1457 92),Z6462,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u107 Z2234 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z613,(R (R Z5165 u14 14) u78 78),Z613,Z613⟩,⟨(R u30 Z1627 30),Z6813,(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u109 Z2356 109),Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1026 92),(R (R Z5540 u23 23) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u118 Z1972 118),(R Z7062 u16 16),(R u118 Z1972 118),(R u118 Z1972 118)⟩,Z2666⟩,⟨⟨Z286,Z4879,Z286,Z286⟩,⟨(R Z1250 u87 87),Z6070,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2089,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2089,Z2089⟩,Z2850⟩,⟨⟨(R u65 Z440 65),(R (R Z5101 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,(R (R Z6686 u64 64) u128 128),Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z7573,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u92 Z3087 92)⟩,⟨⟨Z752,(R (R Z5182 u14 14) u78 78),Z752,Z752⟩,⟨Z1772,(R (R Z6873 u64 64) u128 128),Z1772,Z1772⟩,(R Z2456 u64 64),Z3488⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5576 u23 23) u87 87),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z2018,Z7158,Z2018,Z2018⟩,(R u118 (R u113 Z2712 113) 118)⟩,⟨⟨Z341,(R (R Z4918 u14 14) u78 78),Z341,Z341⟩,⟨(R u30 (R u26 Z1312 26) 30),(R Z6236 u16 16),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨Z2155,(R Z7372 u16 16),Z2155,Z2155⟩,(R u113 Z2924 113)⟩,⟨⟨Z512,(R (R Z5131 u14 14) u78 78),Z512,Z512⟩,⟨(R u30 (R u26 Z1532 26) 30),(R Z6732 u16 16),(R u30 (R u26 Z1532 26) 30),(R u30 (R u26 Z1532 26) 30)⟩,⟨(R u45 Z2299 45),Z7668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z813,(R (R Z5234 u23 23) u87 87),Z813,Z813⟩,⟨(R u107 Z1819 107),(R Z6917 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2507 113),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z958 u17 17) u23 23),(R (R Z5339 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1870,Z6959,Z1870,Z1870⟩,(R u49 Z2576 49)⟩,⟨⟨Z190,(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),Z190,Z190⟩,⟨(R u118 Z1128 118),Z5777,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2052,Z7232,Z2052,Z2052⟩,(R u118 Z2777 118)⟩,⟨⟨Z381,(R (R Z5065 u14 14) u78 78),Z381,Z381⟩,⟨(R u92 Z1395 92),Z6340,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2216 43),Z7429,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2994 u90 90)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5152 u14 14) u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1608,Z6780,Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z7820,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R (R Z5521 u23 23) u87 87),Z996,Z996⟩,⟨(R u45 Z1892 45),(R (R Z7015 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2646⟩,⟨⟨(R u65 Z239 65),(R (R Z4814 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1238,Z5984,Z1238,Z1238⟩,⟨Z2068,(R Z7295 u16 16),Z2068,Z2068⟩,Z2819⟩,⟨⟨Z397,(R (R Z5084 u14 14) u78 78),Z397,Z397⟩,⟨(R u92 (R Z1461 u90 90) 92),Z6482,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u107 Z2238 107),Z7506,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z5169 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1659,Z6823,Z1659,Z1659⟩,(R u109 Z2361 109),Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1030 92),(R (R Z5549 u23 23) u87 87),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u118 Z1981 118),Z7075,(R u118 Z1981 118),(R u118 Z1981 118)⟩,Z2671⟩,⟨⟨(R Z297 u78 78),(R (R Z4904 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,Z6092,Z1254,Z1254⟩,⟨Z2094,(R Z7332 u16 16),Z2094,Z2094⟩,(R Z2865 u64 64)⟩,⟨⟨Z459,(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),Z459,Z459⟩,⟨(R Z1514 u94 94),(R (R Z6710 u64 64) u128 128),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2270 107),Z7612,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z758,(R (R Z5186 u14 14) u78 78),Z758,Z758⟩,⟨Z1777,(R Z6885 u16 16),Z1777,Z1777⟩,(R (R Z2460 u16 16) u64 64),Z3496⟩⟩,⟨⟨⟨Z166,Z3868,Z166,Z166⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5581 u23 23) u87 87),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z2025,(R (R Z7171 u64 64) u128 128),Z2025,Z2025⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z350 u87 87),(R (R Z4938 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 (R u26 Z1324 26) 30),(R Z6252 u16 16),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨Z2178,(R Z7389 u16 16),Z2178,Z2178⟩,Z2942⟩,⟨⟨(R u107 Z542 107),(R (R Z5135 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1572,Z6737,Z1572,Z1572⟩,⟨(R u45 Z2307 45),(R (R Z7677 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u118 Z3189 118)⟩,⟨⟨Z823,Z5255,Z823,Z823⟩,⟨(R Z1833 u97 97),(R Z6926 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2515 113),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z5391,Z971,Z971⟩,⟨Z1877,Z6965,Z1877,Z1877⟩,(R u113 Z2603 113)⟩,⟨⟨Z194,(R (R Z4759 u14 14) u78 78),Z194,Z194⟩,⟨(R u118 Z1140 118),Z5792,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2056,Z7267,Z2056,Z2056⟩,(R u118 Z2781 118)⟩,⟨⟨Z385,(R (R Z5069 u14 14) u78 78),Z385,Z385⟩,⟨Z1412,Z6356,Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z7439,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u92 Z599 92),(R (R Z5157 u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1617,Z6790,Z1617,Z1617⟩,⟨(R u109 Z2328 109),(R (R Z7836 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z5529 u23 23) u87 87),Z1005,Z1005⟩,⟨(R u109 Z1930 109),Z7022,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2651⟩,⟨⟨(R Z268 u14 14),(R (R Z4821 u23 23) u87 87),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1242,(R (R Z6028 u64 64) u128 128),Z1242,Z1242⟩,⟨Z2080,(R Z7302 u16 16),Z2080,Z2080⟩,(R Z2835 u87 87)⟩,⟨⟨Z401,(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),Z401,Z401⟩,⟨Z1466,(R (R Z6532 u64 64) u128 128),Z1466,Z1466⟩,⟨Z2242,(R (R Z7545 u64 64) u128 128),Z2242,Z2242⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z5173 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1742,(R (R Z6828 u64 64) u128 128),Z1742,Z1742⟩,(R u45 (R u43 Z2393 43) 45),Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,(R (R Z5556 u23 23) u87 87),Z1034,Z1034⟩,⟨(R u118 Z1986 118),Z7111,(R u118 Z1986 118),(R u118 Z1986 118)⟩,Z2675⟩,⟨⟨Z309,(R (R Z4910 u14 14) u78 78),Z309,Z309⟩,⟨Z1293,(R (R Z6168 u64 64) u128 128),Z1293,Z1293⟩,⟨Z2098,(R Z7338 u16 16),Z2098,Z2098⟩,(R u118 Z2870 118)⟩,⟨⟨(R Z481 u14 14),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1518,Z6717,Z1518,Z1518⟩,⟨(R u107 Z2274 107),(R (R Z7622 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z774,(R (R Z5190 u14 14) u78 78),Z774,Z774⟩,⟨(R Z1781 u97 97),Z6895,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R Z2482 u128 128),Z3505⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,⟨Z1098,Z5653,Z1098,Z1098⟩,⟨Z2032,(R Z7180 u16 16),Z2032,Z2032⟩,(R u118 Z2762 118)⟩,⟨⟨Z354,(R (R Z4972 u23 23) u87 87),Z354,Z354⟩,⟨Z1360,(R Z6272 u16 16),Z1360,Z1360⟩,⟨Z2197,Z7398,Z2197,Z2197⟩,(R u26 Z2959 26)⟩,⟨⟨(R u107 Z551 107),(R (R Z5139 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1578,(R (R Z6763 u64 64) u128 128),Z1578,Z1578⟩,⟨(R u45 Z2311 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z827 u78 78),Z5267,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1847,Z6932,Z1847,Z1847⟩,(R u49 Z2532 49),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z985 u81 81) u87 87),Z5474,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1882,Z6974,Z1882,Z1882⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4763 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1214,Z5818,Z1214,Z1214⟩,⟨Z2060,Z7280,Z2060,Z2060⟩,(R u118 Z2785 118)⟩,⟨⟨Z389,(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87),Z389,Z389⟩,⟨(R u92 Z1447 92),(R (R Z6446 u64 64) u128 128),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2229 107),Z7471,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u92 Z607 92),(R (R Z5161 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1622 u87 87),(R (R Z6805 u64 64) u128 128),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2332 45),(R (R Z7848 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1020 92),(R (R Z5533 u23 23) u87 87),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1956,(R (R Z7035 u64 64) u128 128),Z1956,Z1956⟩,Z2662⟩,⟨⟨(R Z273 u14 14),Z4868,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1246,Z6042,Z1246,Z1246⟩,⟨Z2084,(R Z7308 u16 16),Z2084,Z2084⟩,(R Z2839 u87 87)⟩,⟨⟨Z405,(R (R Z5094 u14 14) u78 78),Z405,Z405⟩,⟨Z1477,(R (R Z6650 u64 64) u128 128),Z1477,Z1477⟩,⟨(R u43 Z2246 43),Z7567,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z5178 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,(R (R Z6862 u64 64) u128 128),Z1768,Z1768⟩,(R u109 (R u107 Z2419 107) 109),Z3460⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5567 u23 23) u87 87),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1991,Z7149,Z1991,Z1991⟩,Z2679⟩,⟨⟨Z330,(R (R Z4914 u14 14) u78 78),Z330,Z330⟩,⟨(R (R Z1302 u81 81) u90 90),Z6190,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7348 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u118 Z2879 118)⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 (R u26 Z1524 26) 30),Z6725,(R u30 (R u26 Z1524 26) 30),(R u30 (R u26 Z1524 26) 30)⟩,⟨(R u107 Z2278 107),Z7641,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3141 109)⟩,⟨⟨Z809,(R (R Z5223 u23 23) u87 87),Z809,Z809⟩,⟨(R u43 Z1792 43),Z6902,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R Z2486 u128 128),Z3524⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,⟨(R u30 Z1106 30),Z5716,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2043,Z7190,Z2043,Z2043⟩,(R u118 Z2769 118)⟩,⟨⟨Z360,Z5000,Z360,Z360⟩,⟨(R u92 Z1387 92),Z6302,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,(R (R Z7410 u64 64) u128 128),Z2202,Z2202⟩,Z2973⟩,⟨⟨(R u107 Z558 107),(R (R Z5144 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1585,(R Z6768 u16 16),Z1585,Z1585⟩,⟨(R u109 Z2315 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u26 Z894 26),(R (R Z5328 u23 23) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1856,Z6940,Z1856,Z1856⟩,(R u113 Z2552 113),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z932 u81 81),(R (R Z5336 u23 23) u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1864,Z6947,Z1864,Z1864⟩,(R u113 Z2557 113)⟩,⟨⟨Z187,(R (R Z4737 u23 23) u87 87),Z187,Z187⟩,⟨Z1124,Z5756,Z1124,Z1124⟩,⟨Z2049,Z7215,Z2049,Z2049⟩,(R u118 Z2774 118)⟩,⟨⟨Z372,(R (R Z5062 u14 14) u78 78),Z372,Z372⟩,⟨(R u92 Z1392 92),Z6326,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2211 43),Z7423,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2986⟩,⟨⟨(R Z587 u16 16),(R (R Z5149 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1602,(R Z6776 u16 16),Z1602,Z1602⟩,⟨(R u109 Z2321 109),(R (R Z7807 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,Z5483,Z992,Z992⟩,⟨Z1887,Z6980,Z1887,Z1887⟩,Z2628⟩,⟨⟨(R u65 Z232 65),Z4796,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1220,Z5972,Z1220,Z1220⟩,⟨Z2065,(R (R Z7292 u64 64) u128 128),Z2065,Z2065⟩,Z2815⟩,⟨⟨Z394,(R (R Z5081 u14 14) u78 78),Z394,Z394⟩,⟨(R u92 Z1458 92),Z6464,(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2235 107),(R (R Z7487 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z618,(R (R Z5166 u14 14) u78 78),Z618,Z618⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6817 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u109 Z2357 109),Z3378⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,(R (R Z5541 u23 23) u87 87),Z1027,Z1027⟩,⟨(R u118 Z1975 118),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u118 Z1975 118),(R u118 Z1975 118)⟩,Z2668⟩,⟨⟨Z289,Z4884,Z289,Z289⟩,⟨(R Z1251 u87 87),Z6072,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2090,(R Z7326 u16 16),Z2090,Z2090⟩,Z2859⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,(R (R Z6688 u64 64) u128 128),Z1509,Z1509⟩,⟨(R u43 Z2251 43),(R (R Z7577 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u92 Z3093 92)⟩,⟨⟨Z753,(R (R Z5183 u14 14) u78 78),Z753,Z753⟩,⟨Z1774,(R (R Z6877 u64 64) u128 128),Z1774,Z1774⟩,(R Z2457 u16 16),Z3489⟩⟩,⟨⟨⟨Z162,Z3863,Z162,Z162⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5577 u23 23) u87 87),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z2020,(R (R Z7162 u64 64) u128 128),Z2020,Z2020⟩,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨Z344,(R (R Z4919 u14 14) u78 78),Z344,Z344⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z6246 u16 16),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨Z2175,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2175,Z2175⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z5132 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1534 30),Z6733,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2300 45),(R (R Z7672 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z820,Z5247,Z820,Z820⟩,⟨(R u107 Z1827 107),(R Z6919 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2508 113),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z959 u17 17) u23 23),Z5362,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1874,Z6960,Z1874,Z1874⟩,(R u49 Z2579 49)⟩,⟨⟨Z191,(R (R Z4756 u14 14) u78 78),Z191,Z191⟩,⟨(R u118 Z1131 118),Z5786,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2053,(R (R Z7237 u64 64) u128 128),Z2053,Z2053⟩,(R u118 Z2778 118)⟩,⟨⟨Z382,(R (R Z5066 u14 14) u78 78),Z382,Z382⟩,⟨Z1398,Z6344,Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z7431,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2995 u90 90)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5154 u14 14) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1610,Z6781,Z1610,Z1610⟩,⟨(R u109 Z2325 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R Z5522 u23 23) u87 87),Z999,Z999⟩,⟨(R u45 Z1898 45),Z7016,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2647⟩,⟨⟨Z244,(R (R Z4815 u23 23) u87 87),Z244,Z244⟩,⟨Z1239,Z6000,Z1239,Z1239⟩,⟨Z2069,(R Z7296 u16 16),Z2069,Z2069⟩,Z2821⟩,⟨⟨Z398,(R (R Z5085 u14 14) u78 78),Z398,Z398⟩,⟨(R u92 (R Z1462 u90 90) 92),(R (R Z6490 u64 64) u128 128),(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,⟨(R u107 Z2239 107),Z7507,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z5170 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1668 92),Z6824,(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u109 Z2363 109),Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z5550 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1982,Z7079,Z1982,Z1982⟩,Z2672⟩,⟨⟨(R Z298 u78 78),(R (R Z4905 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1255 26),(R (R Z6098 u64 64) u128 128),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2095,(R Z7335 u16 16),Z2095,Z2095⟩,(R (R Z2866 u54 54) u64 64)⟩,⟨⟨Z463,(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),Z463,Z463⟩,⟨(R Z1515 u94 94),Z6713,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2271 107),Z7613,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z767,(R (R Z5187 u14 14) u78 78),Z767,Z767⟩,⟨(R Z1778 u97 97),Z6886,(R Z1778 u97 97),(R Z1778 u97 97)⟩,Z2474,Z3498⟩⟩,⟨⟨⟨Z167,Z3874,Z167,Z167⟩,⟨Z1095,(R (R Z5582 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2026,(R Z7173 u16 16),Z2026,Z2026⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z351 u87 87),(R (R Z4967 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z6262 u16 16),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨Z2179,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2179,Z2179⟩,Z2946⟩,⟨⟨(R u107 Z545 107),(R (R Z5136 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1573,Z6745,Z1573,Z1573⟩,⟨(R u45 Z2308 45),(R (R Z7681 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u118 Z3201 118)⟩,⟨⟨(R Z824 u78 78),Z5257,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1837,(R Z6927 u16 16),Z1837,Z1837⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3682,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z982,(R (R Z5420 u23 23) u87 87),Z982,Z982⟩,⟨Z1879,Z6966,Z1879,Z1879⟩,(R u113 Z2604 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4760 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u94 94),Z5797,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2057,Z7270,Z2057,Z2057⟩,(R u118 Z2782 118)⟩,⟨⟨Z386,(R (R Z5070 u14 14) u78 78),Z386,Z386⟩,⟨(R u92 Z1444 92),Z6372,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2226 107),Z7442,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨Z602,(R (R Z5158 u14 14) u78 78),Z602,Z602⟩,⟨(R Z1619 u87 87),(R (R Z6792 u64 64) u128 128),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2329,(R (R Z7841 u64 64) u128 128),Z2329,Z2329⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R (R Z5530 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u109 Z1931 109),Z7024,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2659⟩,⟨⟨(R Z269 u14 14),(R (R Z4823 u23 23) u87 87),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1243,Z6034,Z1243,Z1243⟩,⟨Z2081,(R Z7304 u16 16),Z2081,Z2081⟩,(R Z2836 u87 87)⟩,⟨⟨Z402,(R (R Z5090 u14 14) u78 78),Z402,Z402⟩,⟨(R u30 Z1467 30),Z6610,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2243 43),Z7552,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z5174 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1743,Z6856,Z1743,Z1743⟩,(R u45 (R u43 Z2394 43) 45),Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1035 92),(R (R Z5560 u23 23) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1987,Z7112,Z1987,Z1987⟩,Z2676⟩,⟨⟨Z322,(R (R Z4911 u14 14) u78 78),Z322,Z322⟩,⟨Z1296,(R Z6172 u16 16),Z1296,Z1296⟩,⟨Z2099,(R Z7341 u16 16),Z2099,Z2099⟩,Z2873⟩,⟨⟨Z489,(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),Z489,Z489⟩,⟨(R u30 (R u26 Z1520 26) 30),Z6718,(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u107 Z2275 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z775,(R (R Z5191 u14 14) u78 78),Z775,Z775⟩,⟨(R Z1782 u97 97),Z6898,(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2483,Z3517⟩⟩,⟨⟨⟨Z176,Z3880,Z176,Z176⟩,⟨(R u30 Z1100 30),Z5658,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2035,(R Z7186 u16 16),Z2035,Z2035⟩,(R u118 Z2763 118)⟩,⟨⟨Z356,(R (R Z4974 u23 23) u87 87),Z356,Z356⟩,⟨Z1371,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1371,Z1371⟩,⟨Z2198,Z7399,Z2198,Z2198⟩,(R u26 Z2962 26)⟩,⟨⟨(R u107 Z554 107),(R (R Z5140 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1579,(R Z6764 u16 16),Z1579,Z1579⟩,⟨(R u45 Z2312 45),Z7707,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z828,Z5276,Z828,Z828⟩,⟨Z1849,Z6933,Z1849,Z1849⟩,(R u118 (R u113 Z2549 113) 118),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z986 u81 81),Z5476,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1883,Z6975,Z1883,Z1883⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4764 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1215,Z5819,Z1215,Z1215⟩,⟨Z2061,Z7281,Z2061,Z2061⟩,(R u118 Z2786 118)⟩,⟨⟨Z390,(R (R Z5076 u14 14) u78 78),Z390,Z390⟩,⟨(R u92 Z1448 92),(R (R Z6448 u64 64) u128 128),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2230 107),Z7474,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u92 Z608 92),(R (R Z5162 u14 14) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1623 u87 87),Z6806,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u45 Z2334 45),Z3357⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z1022,(R (R Z5536 u23 23) u87 87),Z1022,Z1022⟩,⟨(R Z1964 u54 54),(R (R Z7036 u64 64) u128 128),(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z2663⟩,⟨⟨Z276,Z4871,Z276,Z276⟩,⟨Z1247,Z6044,Z1247,Z1247⟩,⟨Z2085,(R Z7312 u16 16),Z2085,Z2085⟩,Z2840⟩,⟨⟨Z406,(R (R Z5097 u14 14) u78 78),Z406,Z406⟩,⟨Z1503,(R (R Z6652 u64 64) u128 128),Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z7570,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z5179 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,(R (R Z6868 u64 64) u128 128),Z1769,Z1769⟩,(R u109 (R u107 Z2420 107) 109),Z3463⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5569 u23 23) u87 87),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1996,(R (R Z7151 u64 64) u128 128),Z1996,Z1996⟩,Z2680⟩,⟨⟨Z331,(R (R Z4915 u14 14) u78 78),Z331,Z331⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z6229 u64 64) u128 128),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7350 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u118 Z2882 118)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5127 u14 14) u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u30 (R u26 Z1526 26) 30),Z6726,(R u30 (R u26 Z1526 26) 30),(R u30 (R u26 Z1526 26) 30)⟩,⟨Z2294,(R (R Z7642 u64 64) u128 128),Z2294,Z2294⟩,(R u109 Z3143 109)⟩,⟨⟨Z810,(R (R Z5224 u23 23) u87 87),Z810,Z810⟩,⟨(R u43 Z1793 43),Z6904,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2490 49),Z3546⟩⟩,⟨⟨⟨Z180,Z3884,Z180,Z180⟩,⟨Z1107,Z5721,Z1107,Z1107⟩,⟨Z2044,Z7191,Z2044,Z2044⟩,(R u118 Z2770 118)⟩,⟨⟨Z363,Z5042,Z363,Z363⟩,⟨(R u92 Z1388 92),Z6304,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,Z7411,Z2203,Z2203⟩,Z2975⟩,⟨⟨Z559,(R (R Z5145 u14 14) u78 78),Z559,Z559⟩,⟨Z1588,(R Z6771 u16 16),Z1588,Z1588⟩,⟨(R u109 Z2316 109),Z7797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3250⟩,⟨⟨(R Z906 u17 17),(R (R Z5329 u23 23) u87 87),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1858,Z6941,Z1858,Z1858⟩,(R u118 (R u113 Z2553 113) 118),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3658,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z933 u81 81) u90 90),(R (R Z5337 u23 23) u87 87),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1866,Z6954,Z1866,Z1866⟩,(R u113 Z2558 113)⟩,⟨⟨Z188,(R (R Z4751 u14 14) u78 78),Z188,Z188⟩,⟨(R u118 Z1125 118),Z5763,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2050,(R (R Z7226 u64 64) u128 128),Z2050,Z2050⟩,(R u118 Z2775 118)⟩,⟨⟨(R Z378 u16 16),(R (R Z5063 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1393 92),Z6328,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2213 43),Z7427,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2989⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5150 u14 14) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1604,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R (R Z7811 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,Z5489,Z993,Z993⟩,⟨Z1888,(R (R Z6981 u64 64) u128 128),Z1888,Z1888⟩,Z2639⟩,⟨⟨(R u65 Z233 65),Z4797,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1221,Z5976,Z1221,Z1221⟩,⟨Z2066,(R Z7293 u16 16),Z2066,Z2066⟩,Z2816⟩,⟨⟨Z395,(R (R Z5082 u14 14) u78 78),Z395,Z395⟩,⟨(R u92 Z1459 92),Z6474,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2236 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u45 Z633 45),(R (R Z5167 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u92 Z1656 92),Z6818,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u109 Z2358 109),Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R (R Z5542 u23 23) u87 87),Z1028,Z1028⟩,⟨Z1976,Z7068,Z1976,Z1976⟩,Z2669⟩,⟨⟨(R Z294 u78 78),Z4885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1252 u87 87),Z6078,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2092,(R Z7329 u16 16),Z2092,Z2092⟩,(R (R Z2861 u54 54) u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R (R Z6706 u64 64) u128 128),Z1510,Z1510⟩,⟨(R u43 Z2252 43),Z7583,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u92 Z3094 92)⟩,⟨⟨Z755,(R (R Z5184 u14 14) u78 78),Z755,Z755⟩,⟨Z1775,(R (R Z6882 u64 64) u128 128),Z1775,Z1775⟩,(R (R Z2458 u16 16) u64 64),Z3491⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5579 u23 23) u87 87),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2021,Z7164,Z2021,Z2021⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨(R Z347 u87 87),(R (R Z4920 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 (R u26 Z1314 26) 30),(R Z6248 u16 16),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨Z2176,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z522 43),(R (R Z5133 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 (R u26 Z1537 26) 30),Z6734,(R u30 (R u26 Z1537 26) 30),(R u30 (R u26 Z1537 26) 30)⟩,⟨(R u45 Z2301 45),Z7673,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3158⟩,⟨⟨Z821,Z5248,Z821,Z821⟩,⟨(R u107 Z1828 107),(R Z6920 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2511 113),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z960 u17 17),Z5364,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1875,Z6963,Z1875,Z1875⟩,(R u49 Z2588 49)⟩,⟨⟨Z192,(R (R Z4757 u14 14) u78 78),Z192,Z192⟩,⟨(R u118 Z1134 118),Z5789,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2054,Z7246,Z2054,Z2054⟩,(R u118 Z2779 118)⟩,⟨⟨Z383,(R (R Z5067 u14 14) u78 78),Z383,Z383⟩,⟨Z1403,(R (R Z6346 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u43 Z2223 43),Z7432,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u92 Z594 92),(R (R Z5155 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1611,Z6786,Z1611,Z1611⟩,⟨(R u109 Z2326 109),(R (R Z7826 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R (R Z5527 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u45 Z1899 45),Z7017,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2648⟩,⟨⟨Z247,(R (R Z4817 u23 23) u87 87),Z247,Z247⟩,⟨Z1240,Z6012,Z1240,Z1240⟩,⟨Z2077,(R Z7299 u16 16),Z2077,Z2077⟩,Z2827⟩,⟨⟨Z399,(R (R Z5086 u14 14) u78 78),Z399,Z399⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (R Z6492 u64 64) u128 128),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u107 Z2240 107),Z7510,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3047⟩,⟨⟨(R u109 Z660 109),(R (R Z5171 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6826,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R Z2381 u78 78),Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1032 92),(R (R Z5551 u23 23) u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u118 Z1983 118),(R (R Z7081 u64 64) u128 128),(R u118 Z1983 118),(R u118 Z1983 118)⟩,Z2673⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1258 26),(R (R Z6100 u64 64) u128 128),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2096,(R Z7336 u16 16),Z2096,Z2096⟩,(R u118 Z2867 118)⟩,⟨⟨Z474,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),Z474,Z474⟩,⟨(R Z1516 u94 94),(R Z6715 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z772,(R (R Z5188 u14 14) u78 78),Z772,Z772⟩,⟨(R Z1779 u97 97),Z6887,(R Z1779 u97 97),(R Z1779 u97 97)⟩,Z2476,Z3500⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,⟨Z1096,(R (R Z5584 u23 23) u87 87),Z1096,Z1096⟩,⟨Z2028,(R Z7176 u16 16),Z2028,Z2028⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z352 u87 87),(R (R Z4968 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z6264 u16 16),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨Z2192,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2192,Z2192⟩,Z2952⟩,⟨⟨(R u107 Z547 107),(R (R Z5137 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1575,(R (R Z6747 u64 64) u128 128),Z1575,Z1575⟩,⟨(R u45 Z2309 45),Z7685,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z825 u78 78),Z5258,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1840,(R Z6929 u16 16),Z1840,Z1840⟩,(R u49 Z2525 49),Z3617⟩⟩⟩,⟨⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5421 u23 23) u87 87),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1880,(R (R Z6970 u64 64) u128 128),Z1880,Z1880⟩,(R u113 Z2605 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4761 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,Z5798,Z1201,Z1201⟩,⟨Z2058,Z7273,Z2058,Z2058⟩,(R u118 Z2783 118)⟩,⟨⟨Z387,(R (R Z5071 u14 14) u78 78),Z387,Z387⟩,⟨(R u92 Z1445 92),Z6384,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2227 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u92 Z603 92),(R (R Z5159 u14 14) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1620 u87 87),Z6794,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2330 45),(R (R Z7842 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R (R Z5531 u23 23) u87 87),Z1016,Z1016⟩,⟨(R Z1939 u97 97),(R (R Z7026 u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2660⟩,⟨⟨(R Z271 u14 14),(R (R Z4824 u23 23) u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1244,(R Z6038 u16 16),Z1244,Z1244⟩,⟨Z2082,(R Z7305 u16 16),Z2082,Z2082⟩,(R Z2837 u87 87)⟩,⟨⟨Z403,(R (R Z5091 u14 14) u78 78),Z403,Z403⟩,⟨(R u30 Z1468 30),Z6612,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2244 43),(R (R Z7556 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z724,(R (R Z5175 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1754 u33 33),Z6857,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u45 (R u43 Z2395 43) 45),Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,(R (R Z5561 u23 23) u87 87),Z1038,Z1038⟩,⟨(R u118 Z1988 118),Z7113,(R u118 Z1988 118),(R u118 Z1988 118)⟩,Z2677⟩,⟨⟨(R Z323 u23 23),(R (R Z4912 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1299,Z6174,Z1299,Z1299⟩,⟨Z2100,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2100,Z2100⟩,Z2876⟩,⟨⟨Z500,(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),Z500,Z500⟩,⟨(R u30 Z1521 30),Z6719,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2276 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z776,(R (R Z5192 u14 14) u78 78),Z776,Z776⟩,⟨Z1784,(R (R Z6900 u64 64) u128 128),Z1784,Z1784⟩,(R Z2484 u128 128),Z3519⟩⟩,⟨⟨⟨Z177,Z3881,Z177,Z177⟩,⟨Z1101,Z5662,Z1101,Z1101⟩,⟨Z2038,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2038,Z2038⟩,(R u118 Z2764 118)⟩,⟨⟨Z357,(R (R Z4976 u23 23) u87 87),Z357,Z357⟩,⟨(R Z1383 u28 28),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,Z7405,Z2199,Z2199⟩,Z2963⟩,⟨⟨(R u107 Z556 107),(R (R Z5142 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R Z6765 u16 16),Z1582,Z1582⟩,⟨(R u109 Z2313 109),Z7710,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z829 u78 78),(R (R Z5313 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1850,Z6934,Z1850,Z1850⟩,(R u113 Z2550 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z988 u81 81) u87 87),Z5477,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1884,Z6976,Z1884,Z1884⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4765 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1216,Z5828,Z1216,Z1216⟩,⟨Z2062,(R (R Z7282 u64 64) u128 128),Z2062,Z2062⟩,Z2787⟩,⟨⟨Z391,(R (R Z5077 u14 14) u78 78),Z391,Z391⟩,⟨(R u92 Z1449 92),Z6450,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2232 107),Z7476,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u92 Z610 92),(R (R Z5163 u14 14) u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1624 u87 87),Z6811,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u45 Z2335 45),Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1023 92),(R (R Z5537 u23 23) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1965,Z7041,Z1965,Z1965⟩,Z2664⟩,⟨⟨Z277,Z4876,Z277,Z277⟩,⟨(R Z1248 u87 87),Z6054,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2086,(R Z7314 u16 16),Z2086,Z2086⟩,Z2846⟩,⟨⟨(R u65 Z434 65),(R (R Z5098 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,(R (R Z6670 u64 64) u128 128),Z1504,Z1504⟩,⟨(R u43 Z2248 43),Z7571,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3080⟩,⟨⟨(R Z749 u16 16),(R (R Z5180 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,Z6869,Z1770,Z1770⟩,(R u109 (R u107 Z2421 107) 109),Z3465⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,⟨Z1076,(R (R Z5572 u23 23) u87 87),Z1076,Z1076⟩,⟨Z2006,Z7155,Z2006,Z2006⟩,(R u49 Z2694 49)⟩,⟨⟨Z333,(R (R Z4916 u14 14) u78 78),Z333,Z333⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z6230 u64 64) u128 128),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7351 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5129 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u30 Z1528 30),(R (R Z6730 u64 64) u128 128),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2297 45),(R (R Z7666 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z811,(R (R Z5225 u23 23) u87 87),Z811,Z811⟩,⟨(R u107 Z1815 107),Z6905,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3572⟩⟩,⟨⟨⟨Z184,Z3885,Z184,Z184⟩,⟨(R u30 Z1109 30),Z5738,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2046,Z7200,Z2046,Z2046⟩,(R u118 Z2771 118)⟩,⟨⟨Z365,(R (R Z5057 u14 14) u78 78),Z365,Z365⟩,⟨(R u92 Z1389 92),Z6306,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,Z7417,Z2204,Z2204⟩,Z2978⟩,⟨⟨Z565,(R (R Z5146 u14 14) u78 78),Z565,Z565⟩,⟨Z1591,(R Z6772 u16 16),Z1591,Z1591⟩,⟨(R u109 Z2317 109),Z7798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3255⟩,⟨⟨Z921,(R (R Z5331 u23 23) u87 87),Z921,Z921⟩,⟨Z1859,Z6943,Z1859,Z1859⟩,(R u118 (R u113 Z2554 113) 118),Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27488 ok27488)
