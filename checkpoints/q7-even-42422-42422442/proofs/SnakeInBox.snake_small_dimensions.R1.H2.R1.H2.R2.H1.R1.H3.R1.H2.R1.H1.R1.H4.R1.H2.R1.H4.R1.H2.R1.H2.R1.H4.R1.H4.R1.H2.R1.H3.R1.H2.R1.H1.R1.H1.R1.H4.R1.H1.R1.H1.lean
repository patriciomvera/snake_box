import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 991297) (lf 96766553096206) (lf 57349)) (node (lf 1302559) (lf 17046986878) (lf 1098981670956531768) (lf 1302559)) (node (lf 35737953558569) (lf 112161460944936) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023575) (lf 1004399483859370004) (lf 2023575) (lf 2023575))) (node (node (lf 40133852274697) (lf 3162411) (lf 9002857866071852417044) (lf 40133852274697)) (node (lf 57727649128485) (lf 864774695634042904) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114341563) (lf 1117005965339246638) (lf 17114341563) (lf 17114341563)) (node (lf 1826975) (lf 1098994318696153126) (lf 1826975) (lf 1826975))) (node (node (lf 43431850270727) (lf 3457359) (lf 130855037943876) (lf 43431850270727)) (node (lf 130304007577765) (lf 86864505847836) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211819656) (lf 112162668904506) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449976939) (lf 130856849883240) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509573) (lf 92369915805724) (lf 846767993437749286) (lf 46731190509573)) (node (lf 92487031319405306755432466) (lf 7600815249972386922526) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223437) (lf 14161084424) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 6936642381429482881036) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 3211529) (lf 6936777490517815869454) (lf 1204363)) (node (lf 29140078370853) (lf 756683905322778640) (lf 936856481612562500) (lf 29140078370853)) (node (lf 94298575369917379513745432) (lf 11543101484) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564368537) (lf 14161412144) (lf 14564368537) (lf 14564368537))) (node (node (lf 92919001391241) (lf 3227955) (lf 96768163708966) (lf 92919001391241)) (node (lf 96768365985928) (lf 774702701878804504) (lf 96768365985928) (lf 96768365985928)) (node (lf 4362575929) (lf 7822239241346715402292) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 116010288742448) (lf 1925349) (lf 1925349))) (node (node (lf 7600770206283894702214) (lf 3440987) (lf 747687705076613156) (lf 7600770206283894702214)) (node (lf 61026184060971) (lf 1116987273641295900) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344237589254090412032012) (lf 8265069192104676802624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 7674512142180183867400) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087250813060) (lf 13087637548) (lf 6936777505910978658346) (lf 954862087250813060)) (node (lf 64325524299827) (lf 7084387480700872769566) (lf 64325524299827) (lf 64325524299827)) (node (lf 941365585509941392) (lf 1004380791624548364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9150688575524852891828) (lf 6272631652368769122316) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 9932570644) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 8264961079325340647440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107355) (lf 123156845821996) (lf 12685107355) (lf 12685107355)) (node (lf 1827037) (lf 15973736558) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 3473723) (lf 134151828045866) (lf 11476770955)) (node (lf 26941055131685) (lf 7084369463003828371480) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 116560312827956) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 1071972721737187378) (lf 7315726437) (lf 7315726437))) (node (node (lf 82209907429028706310520840) (lf 3309933) (lf 801730897383931940) (lf 82209907429028706310520840)) (node (lf 35737416622121) (lf 1144013269854748700) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707800064226900869260) (lf 116561655005256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485263) (lf 738665112659066888) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330428896601853558792) (lf 1597486) (lf 6936777509209513541680) (lf 10330428896601853558792)) (node (lf 103915996995733) (lf 9371900839435329765406) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 116007872823308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131113) (lf 7674611223571009454092) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 6494019607249497178132) (lf 2617368583)) (node (lf 1035920284480454790) (lf 9150503874056812068880) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738221977629) (lf 927843783054671918) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321749) (lf 1062972118612672548) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000834017453136398098436) (lf 3260741) (lf 134152364916786) (lf 81000834017453136398098436)) (node (lf 33538124849165) (lf 9150449835259330035736) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503843527) (lf 113261912113206) (lf 15503843527) (lf 15503843527)) (node (lf 1099008066820014244) (lf 1062972120223285308) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 936845489248256136) (lf 3416479) (lf 8781587017975575740452) (lf 936845489248256136)) (node (lf 106114751766673) (lf 1116998268757737500) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297806) (lf 123159127523406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909361) (lf 1062924286098341896) (lf 909361) (lf 909361))) (node (node (lf 10671579283) (lf 1144021520621748288) (lf 936845486496284720) (lf 10671579283)) (node (lf 65424767508531) (lf 7084360464600666636328) (lf 65424767508531) (lf 65424767508531)) (node (lf 581655) (lf 950357387439915022) (lf 581655) (lf 581655)) (node (lf 16846315707) (lf 1098955282677432332) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 6272631653468280750094) (lf 155655)) (node (lf 1288081172555022350) (lf 9150269686876188377104) (lf 129749620686904) (lf 1288081172555022350)) (node (lf 66524279136297) (lf 9371873823335123632168) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 950367283447365652) (lf 5973385289) (lf 5973385289))) (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 91270471270436) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 1143997876691763224) (lf 31339370061833) (lf 31339370061833)) (node (lf 12550856863) (lf 1117009263874179118) (lf 12550856863) (lf 12550856863)) (node (lf 1013431976714764496) (lf 122606955855914) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43433863667727) (lf 3391829) (lf 130855843250256) (lf 43433863667727)) (node (lf 103915460010125) (lf 92362064068636) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 9150593969139103825978) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 1099008065611399276) (lf 7181262891) (lf 7181262891))) (node (node (lf 99516071190675) (lf 1597468) (lf 846767996390572070) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 94568603549726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436416017) (lf 950356287525617672) (lf 5436416017) (lf 5436416017)) (node (lf 112434528969722038816768052) (lf 91268860657676) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1597587) (lf 3244301) (lf 7231970431693979353102) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 7379472327789397770256) (lf 1062963868517335120) (lf 88255274414891845003001860)) (node (lf 1531963) (lf 100067101294636) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1728568) (lf 16711885001) (lf 16711885001))) (node (node (lf 6198790635083801870468) (lf 3375413) (lf 107763280150566) (lf 6198790635083801870468)) (node (lf 90068884532267570048622626) (lf 864774695634190360) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12953559217) (lf 9371765743541136310324) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1071972721602969648) (lf 1925351) (lf 1925351))) (node (node (lf 927828394254614662) (lf 3375457) (lf 765702100364902436) (lf 927828394254614662)) (node (lf 25841409253391) (lf 109955994992668) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 116561118134336) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307833233580) (lf 97865662087176) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3691241495) (lf 102265520603182) (lf 7231970447087142141994) (lf 3691241495)) (node (lf 33538930286629) (lf 9371783745845017919518) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1004392886252634124) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7674584201973245181964) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 9932963860) (lf 13221568645)) (node (lf 30239724216359) (lf 7084387473004291375120) (lf 30239724216359) (lf 30239724216359)) (node (lf 12550824091) (lf 837768490630152238) (lf 12550824091) (lf 12550824091)) (node (lf 1810587) (lf 950352990869733412) (lf 1810587) (lf 1810587))) (node (node (lf 13624500363) (lf 3244349) (lf 107763951239216) (lf 13624500363)) (node (lf 33538124898341) (lf 8264961083723387158552) (lf 33538124898341) (lf 33538124898341)) (node (lf 125908377247941) (lf 9372062981116543303732) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 122609505796152) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 3482023) (lf 846766893926121508) (lf 79724190736521)) (node (lf 4362477615) (lf 954863182198259740) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 9372062992111659581512) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 6936723444023752441864) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573028832560988168) (lf 878307492667850806) (lf 936845484885475376) (lf 10330573028832560988168)) (node (lf 134702322573461) (lf 9150359772062875484200) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 1071979316256817164) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643491687329514818043960) (lf 9002776796880513089548) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 792714902036152340) (lf 13355786375)) (node (lf 26940786663461) (lf 113259361976336) (lf 26940786663461) (lf 26940786663461)) (node (lf 11658630518499585720364) (lf 918839882200645678) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6241820701) (lf 1004396186532397094) (lf 6241820701) (lf 6241820701))) (node (node (lf 95117487743109) (lf 3408201) (lf 852024) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 9150485864056349065240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 950373883738456132) (lf 6912794663) (lf 6912794663))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 8781713118765142343716) (lf 82814444134824463330082835)) (node (lf 97318323159184) (lf 1144024264971190300) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 9371954912317672259668) (lf 53331750412365) (lf 53331750412365)) (node (lf 893009) (lf 882780300735184904) (lf 893009) (lf 893009))) (node (node (lf 12550627467) (lf 13691543628) (lf 8781713125362212110384) (lf 12550627467)) (node (lf 11437512781245968695334) (lf 7084369471799921393704) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1827033) (lf 1004406080526581774) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902529118) (lf 8707709956493916209164) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7231871352502177021966) (lf 1138821)) (node (lf 319523) (lf 864770297587531792) (lf 8707800054874742849596) (lf 319523)) (node (lf 66524816023605) (lf 123156577386536) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967257) (lf 1071972719723921428) (lf 8120967257) (lf 8120967257))) (node (node (lf 84122371432583) (lf 3506479) (lf 11006312484) (lf 84122371432583)) (node (lf 97318121824421) (lf 86871619387416) (lf 97318121824421) (lf 97318121824421)) (node (lf 105565600006302) (lf 15033172014) (lf 105565600006302) (lf 105565600006302)) (node (lf 123709958062288) (lf 950357389721616432) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 87420906365067) (lf 3539285) (lf 16375513192) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 918826688060915740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 139650460008506) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 6936606350433440595976) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235077) (lf 13087522846) (lf 8781713119864653971494) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 1144001175226794014) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858316945) (lf 950362884595482632) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641320629) (lf 9395699724) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 8781496933888400261134) (lf 1409359877)) (node (lf 125905692598437) (lf 900799095143514128) (lf 1099009158747635816) (lf 125905692598437)) (node (lf 67624059232299) (lf 109962706092076) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007709) (lf 14161576004) (lf 1007709) (lf 1007709))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 96768432144426) (lf 7379454317793767399558)) (node (lf 102815948431499) (lf 7084360455804573614104) (lf 102815948431499) (lf 102815948431499)) (node (lf 1614019) (lf 7822284277342989189172) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 116010422566962) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3514795) (lf 8707628904894762926116) (lf 44531361898509)) (node (lf 11142049619144025096206) (lf 376860) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 114912724033677) (lf 136352327729216) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307430383788) (lf 114358336749576) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282175639) (lf 113260637044782) (lf 8781496949281563050026) (lf 12282175639)) (node (lf 64325255864357) (lf 105563719991326) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 950356287794053132) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 747674507715854348) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 6272631656766815633428) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 7527136352371890192400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224218816401005428890) (lf 12080021550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 116009483042852) (lf 1728715) (lf 1728715))) (node (node (lf 15944059559941) (lf 3375425) (lf 130853695766576) (lf 15944059559941)) (node (lf 59927477723179) (lf 7379535382582227583000) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412634141899923931268) (lf 9150449851752004452406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 129757338239032) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059465) (lf 3277173) (lf 1098968476816965668) (lf 114908697059465)) (node (lf 3288702993) (lf 918836583665713180) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 113263388508236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 765686710423339016) (lf 7449976937) (lf 7449976937))) (node (node (lf 118757524684948) (lf 12483584058) (lf 7231970450385677025328) (lf 118757524684948)) (node (lf 134702322458773) (lf 837761893560336424) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 14966439950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712122584) (lf 7231916387398939181068) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 801722101290909716) (lf 13356032135)) (node (lf 31339370061863) (lf 136349106503696) (lf 31339370061863) (lf 31339370061863)) (node (lf 103916399665325) (lf 1008916274136809518) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832804045) (lf 116009617260582) (lf 14832804045) (lf 14832804045))) (node (node (lf 774698310208405636) (lf 3391821) (lf 114361826410556) (lf 774698310208405636)) (node (lf 103915460059301) (lf 112160387203096) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135164195684672269221896) (lf 7379562422871689527354) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1098994320709419076) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 107212047613968) (lf 6567833615037838524454) (lf 12013723795)) (node (lf 1466419) (lf 1117005965339246620) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 139653010145376) (lf 5436465225) (lf 5436465225)) (node (lf 860209) (lf 78074720927756) (lf 860209) (lf 860209))) (node (node (lf 33537050976269) (lf 14228676692) (lf 1071954575231483954) (lf 33537050976269)) (node (lf 12282388631) (lf 9150422822457658785832) (lf 12282388631) (lf 12282388631)) (node (lf 1728711) (lf 1062972117136277518) (lf 1728711) (lf 1728711)) (node (lf 1148555360443678942) (lf 8781532961585907662860) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 765690008958222350) (lf 1138823)) (node (lf 1368227) (lf 1143993478645252112) (lf 1071960072790016060) (lf 1368227)) (node (lf 35737953443865) (lf 139649252048936) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 14161330214) (lf 8120901657) (lf 8120901657))) (node (node (lf 110512261111943) (lf 3244337) (lf 11006705700) (lf 110512261111943)) (node (lf 792726454291169416) (lf 6862945483724127797272) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 139650863120542) (lf 17046683694) (lf 139650863120542) (lf 139650863120542)) (node (lf 942187) (lf 950362887279837232) (lf 942187) (lf 942187))) (node (node (lf 113810124972175) (lf 3473751) (lf 6494001601647080685604) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 11274616860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 78074452492296) (lf 16846250155) (lf 16846250155))) (node (node (lf 954846693886673028) (lf 1116985077504344104) (lf 7231916403891613597738) (lf 954846693886673028)) (node (lf 31339638579221) (lf 98966650126366) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 1062965519663857672) (lf 123709085556937) (lf 123709085556937)) (node (lf 134705544077493) (lf 129751768203276) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 3522833) (lf 90169885884436) (lf 2483134469)) (node (lf 99517413499013) (lf 1143993478645399568) (lf 99517413499013) (lf 99517413499013)) (node (lf 11585104750433446215706) (lf 9371864818334892130348) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1007691) (lf 1826920) (lf 1007691) (lf 1007691))) (node (node (lf 2885787659) (lf 3277113) (lf 107763548586026) (lf 2885787659)) (node (lf 1053936882281627786) (lf 9150395792063801491480) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 46734412161093) (lf 9150485879449511854132) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 936846585403932722) (lf 1990819) (lf 1990819))) (node (node (lf 26939175837705) (lf 3309929) (lf 6936768495413189017636) (lf 26939175837705)) (node (lf 1450033) (lf 927840484519739420) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 9150503904843137646664) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 6125057697579801018376) (lf 8523735087) (lf 8523735087))) (node (node (lf 12282159239) (lf 123156241842222) (lf 1071950177185366058) (lf 12282159239)) (node (lf 64325524299797) (lf 9371864810638310735902) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972254741) (lf 122604942196748) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 6567806579146423091212) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1105927) (lf 3490077) (lf 6936714443421567451156) (lf 1105927)) (node (lf 127005875314855) (lf 8265042144118633463824) (lf 127005875314855) (lf 127005875314855)) (node (lf 33539064504365) (lf 954863182198259758) (lf 33539064504365) (lf 33539064504365)) (node (lf 1663131) (lf 1004417077119418404) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3547567) (lf 107764085456946) (lf 42334217805837)) (node (lf 59926672416805) (lf 102264782405656) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302198343) (lf 9371846809433940754486) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 950367286131720252) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559501) (lf 3408249) (lf 8781496945983028166692) (lf 114910844559501)) (node (lf 4362477585) (lf 918839882200645660) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967695) (lf 9372062994310682837068) (lf 131405666967695) (lf 131405666967695)) (node (lf 909417) (lf 6936768480020026228744) (lf 909417) (lf 909417))) (node (node (lf 2080612379) (lf 954870336271843392) (lf 8781496952580097933360) (lf 2080612379)) (node (lf 1098977826827436180) (lf 1008898681950552104) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729111) (lf 1004393985898496014) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 8707664920497642422284) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40133315338247) (lf 3227943) (lf 846758097833099284) (lf 40133315338247)) (node (lf 57728185999399) (lf 83565970948120) (lf 57728185999399) (lf 57728185999399)) (node (lf 103916332548268) (lf 1117004865827602478) (lf 103916332548268) (lf 103916332548268)) (node (lf 778271) (lf 1062965521677123622) (lf 778271) (lf 778271))) (node (node (lf 918828891447050372) (lf 3539277) (lf 134153036005436) (lf 918828891447050372)) (node (lf 130304812884139) (lf 123155503644696) (lf 130304812884139) (lf 130304812884139)) (node (lf 972891882211819716) (lf 105565599039546) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121032745) (lf 1098994321514725456) (lf 8121032745) (lf 8121032745))) (node (node (lf 46731190509587) (lf 13087408144) (lf 792724800862027814) (lf 46731190509587)) (node (lf 32439284424723) (lf 15033171996) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465169) (lf 950336496316022792) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 8707502790911056789516) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478164998020038606868) (lf 15033172035) (lf 936852081955274808) (lf 10478164998020038606868)) (node (lf 35737953558581) (lf 7527172394363048755240) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023647) (lf 14161182740) (lf 2023647) (lf 2023647)) (node (lf 1040481) (lf 1098955282677825548) (lf 1040481) (lf 1040481)))))) (node (node (node (node (node (lf 90117) (lf 8120967233) (lf 9529917454) (lf 90117)) (node (lf 10551960965571011592206) (lf 17047249022) (lf 107759119401016) (lf 10551960965571011592206)) (node (lf 35737953558553) (lf 9371864816135868874792) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002143725928598) (lf 950357387842568212) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 40134926016521) (lf 3195179) (lf 8781532965983954173972) (lf 40134926016521)) (node (lf 31338833158153) (lf 918817891967795224) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953510047) (lf 13825065006) (lf 12953510047) (lf 12953510047)) (node (lf 1843297) (lf 1004399485335765034) (lf 1843297) (lf 1843297))) (node (node (lf 25840603766799) (lf 3490127) (lf 134153572876356) (lf 25840603766799)) (node (lf 103915728511117) (lf 819741997224149020) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211803272) (lf 9371864826031473524794) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315742763) (lf 134154579509352) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 107214597963804) (lf 936839987327336486) (lf 46732801187861)) (node (lf 102816619602099) (lf 9150341752166807830558) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 14966390792) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 8707529812508821061644) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335435) (lf 3293449) (lf 8781451897892126474254) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 7600815242275805528080) (lf 8707800059272789360708) (lf 88253503491431971867082756)) (node (lf 94300641436780481776877608) (lf 1144008871808188460) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15101272265) (lf 14966718512) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187435657) (lf 3277107) (lf 97867675353126) (lf 110511187435657)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 4362575921) (lf 8264961099116549947444) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 122607358509104) (lf 1990885) (lf 1990885))) (node (node (lf 927820697673220230) (lf 3473755) (lf 8707610890496253411364) (lf 927820697673220230)) (node (lf 26941189316623) (lf 11543085084) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 9150512907644345892928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 91268592222216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 98966985670702) (lf 8707664936990316838954) (lf 1237015)) (node (lf 29140480991253) (lf 7822257243650597011486) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322190992) (lf 950340894631034892) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1103514964915290292) (lf 6493992581253686394892) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3293461) (lf 103364025614356) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 9150404794865009737744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16845873339) (lf 136350985551916) (lf 16845873339) (lf 16845873339)) (node (lf 1810643) (lf 16376291444) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3506491) (lf 97868346441776) (lf 13624254603)) (node (lf 33538393350187) (lf 7379517368183718068248) (lf 33538393350187) (lf 33538393350187)) (node (lf 125907840344261) (lf 9150593965840568942644) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 116011093688376) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605750796) (lf 3342701) (lf 7674647265562168016932) (lf 10035389090457605750796)) (node (lf 26941189333009) (lf 837769590141796380) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707854109071898132620) (lf 9371900862525073948744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 8707601867903835865096) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573011789929414664) (lf 878307492533633076) (lf 7674647272159237783600) (lf 10330573011789929414664)) (node (lf 134702859460787) (lf 123155906297886) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 122604942589964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131065) (lf 765688909446594572) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 6936741465019331723284) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 112159850332176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738221912093) (lf 954865381221548078) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321741) (lf 1071972720797663268) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3293509) (lf 12616958008) (lf 95117487743115)) (node (lf 59927477723173) (lf 105563317338136) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165191) (lf 116560447045686) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 1071972722408276028) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248239752) (lf 3359103) (lf 1062939679261524004) (lf 936845489248239752)) (node (lf 106114751733905) (lf 12885426204) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092016033906830) (lf 136353267253326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 893033) (lf 7674692286165279014920) (lf 893033) (lf 893033))) (node (node (lf 10671579275) (lf 954873085252239432) (lf 1062946276331290672) (lf 10671579275)) (node (lf 31339772698647) (lf 7379508369780556333096) (lf 31339772698647) (lf 31339772698647)) (node (lf 974871) (lf 116008006647822) (lf 974871) (lf 974871)) (node (lf 16846250171) (lf 7231970430594467725324) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 6936714440123032567822) (lf 155659)) (node (lf 10671579279) (lf 83572547584016) (lf 1071986461069115448) (lf 10671579279)) (node (lf 66524279136281) (lf 9150539916047970631720) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 950373880517230612) (lf 8120901717) (lf 8120901717))) (node (node (lf 79791760605869319544422404) (lf 3375405) (lf 93469494558756) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 6862900447727854010392) (lf 57728186064937) (lf 57728186064937)) (node (lf 17114292407) (lf 14227767342) (lf 17114292407) (lf 17114292407)) (node (lf 1013431976714764496) (lf 1062965521945559082) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 134154378182736) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 819747494782369820) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 123157785346106) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1099009165123027054) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 139651063988252) (lf 882796793409601574) (lf 117108257235091)) (node (lf 8929061901273753084066) (lf 837756396002197534) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510223377) (lf 1004399483054063624) (lf 6510223377) (lf 6510223377)) (node (lf 13724904574675183108148) (lf 93467883945996) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 7674692289463813898254) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 94567664025616) (lf 8781713142954398154832) (lf 88255274414894044026257412)) (node (lf 33539064487979) (lf 102266124582956) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 1826872) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379382255801213173892) (lf 3506485) (lf 114360350015526) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 1116976278525034520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12953551024) (lf 7379535397975390371892) (lf 12953551024) (lf 12953551024)) (node (lf 1990887) (lf 1071979318672736304) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3408225) (lf 6936741473815424745508) (lf 1187857)) (node (lf 61026049810471) (lf 113254932529180) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 9150593972437638709312) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 9127264264) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 107214866432046) (lf 7674692304856976687146) (lf 10268893331)) (node (lf 33538930286613) (lf 7379562407478526738462) (lf 33538930286613) (lf 33538930286613)) (node (lf 696403) (lf 950350790235832332) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 738667311682322444) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10000375941) (lf 3473689) (lf 129752305074196) (lf 10000375941)) (node (lf 30239724199943) (lf 7379535378184181071888) (lf 30239724199943) (lf 30239724199943)) (node (lf 16845856947) (lf 900818886352863278) (lf 16845856947) (lf 16845856947)) (node (lf 1827019) (lf 1004396186398179364) (lf 1827019) (lf 1827019))) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 114361021104176) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 9150404799263056248856) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 139650057355316) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 14160822328) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015053) (lf 3178869) (lf 936838887815708708) (lf 97316511015053)) (node (lf 3288719377) (lf 1116992771199516700) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139599) (lf 139651399532616) (lf 44535523139599) (lf 44535523139599)) (node (lf 139654017663182) (lf 747672311913824264) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10330573028832560971784) (lf 12215148598) (lf 96764003024944) (lf 10330573028832560971784)) (node (lf 103915996881045) (lf 94569274638376) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 1098994316951322636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712122612) (lf 6567833600744187363340) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 6936768486617095995412) (lf 11208351879)) (node (lf 31338833174565) (lf 116557896908816) (lf 31338833174565) (lf 31338833174565)) (node (lf 11658617006051033448476) (lf 927847081589604398) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241755165) (lf 950356289538883622) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787525) (lf 3424585) (lf 15838576696) (lf 112709673787525)) (node (lf 97318390292645) (lf 109961363914776) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 136351656640566) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 116011630919748) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3506559) (lf 6494019617145101828134) (lf 10134659219)) (node (lf 105564995944592) (lf 1117004865827602460) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465229) (lf 136353669906516) (lf 5436465229) (lf 5436465229)) (node (lf 892977) (lf 8707800026287440527368) (lf 892977) (lf 892977))) (node (node (lf 837756402512576650) (lf 13691805772) (lf 9003074054247129382960) (lf 837756402512576650)) (node (lf 11437512781245968695318) (lf 9150404808059149271080) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777863) (lf 116008007041038) (lf 1777863) (lf 1777863)) (node (lf 17114816759) (lf 8781496932788888633356) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 8707610878401625505806) (lf 1204357)) (node (lf 352291) (lf 900799095143366672) (lf 8781587031169715273788) (lf 352291)) (node (lf 31339638497305) (lf 9371954888128416448552) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288921) (lf 1098994317488193556) (lf 6510288921) (lf 6510288921))) (node (node (lf 110510650499207) (lf 3522863) (lf 103365099356196) (lf 110510650499207)) (node (lf 92919941079177) (lf 756688303369289752) (lf 92919941079177) (lf 92919941079177)) (node (lf 139650863153334) (lf 1144037459110920238) (lf 139650863153334) (lf 139650863153334)) (node (lf 876645) (lf 1004400585250062384) (lf 876645) (lf 876645))) (node (node (lf 113809185431691) (lf 3359063) (lf 130857722298476) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 927833887449874460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 630578721601978376) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 92369915854888) (lf 6567833617236861780010) (lf 117110136316053)) (node (lf 1482805) (lf 6715425577628246376478) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 950367282642059272) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641205973) (lf 103363488743436) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483101701) (lf 3408145) (lf 9002947934765865107470) (lf 2483101701)) (node (lf 99517145063557) (lf 1008885487811018768) (lf 9003083094431732973676) (lf 99517145063557)) (node (lf 11584825526706189451290) (lf 7822338316140471222316) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 761883) (lf 14161674320) (lf 761883) (lf 761883))) (node (node (lf 7379454317793767399556) (lf 3506487) (lf 97867943788586) (lf 7379454317793767399556)) (node (lf 129205167038635) (lf 7379508360984463310872) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630403) (lf 9150449850652492824628) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 122607492333618) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 3539297) (lf 8781415881189735350308) (lf 26939175854089)) (node (lf 11142328842871013457958) (lf 139646432821276) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 121510062301325) (lf 139650862661696) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 9127657480) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 113262784528430) (lf 9002857878166480322602) (lf 10671546515)) (node (lf 64325255864341) (lf 109961766567966) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 1004399483322499084) (lf 1990867) (lf 1990867)) (node (lf 16712130743) (lf 7231871351402665394188) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 6493992585651732906004) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 105562780467216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 837769590141796398) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 122606552809508) (lf 2056403) (lf 2056403))) (node (node (lf 24740957921293) (lf 3408193) (lf 134152230699056) (lf 24740957921293)) (node (lf 59926403964941) (lf 7527109335172172431384) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 130856044576824) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559503) (lf 3309941) (lf 7674692301558441803812) (lf 114910844559503)) (node (lf 35737416572945) (lf 1116994970222805020) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929432590) (lf 116561923440716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909421) (lf 8707628889501600137224) (lf 909421) (lf 909421))) (node (node (lf 972861642219094152) (lf 13087752250) (lf 7674692308155511570480) (lf 972861642219094152)) (node (lf 846776247694688404) (lf 900812289283047464) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002017000365523092) (lf 950349690858405902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712106200) (lf 8707655913298387664908) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 6936777493816350752788) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 139647641436176) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557138605) (lf 1117002666804314158) (lf 106115557138605) (lf 106115557138605)) (node (lf 794719) (lf 950362886608748582) (lf 794719) (lf 794719))) (node (node (lf 918813498284261508) (lf 3440973) (lf 12617318460) (lf 918813498284261508)) (node (lf 95119232770189) (lf 9371864807339775852568) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 7527136375461634375738) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 116012436226128) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013756563) (lf 878307490117713936) (lf 792724797640802342) (lf 12013756563)) (node (lf 32439284441139) (lf 13825064988) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 139654620758136) (lf 44535523123217) (lf 44535523123217)) (node (lf 7047094321) (lf 6051171644292049518604) (lf 7047094321) (lf 7047094321))) (node (node (lf 51129237020685) (lf 1144030866671910996) (lf 1098976173398360114) (lf 51129237020685)) (node (lf 16577388723) (lf 102265856147496) (lf 16577388723) (lf 16577388723)) (node (lf 2023635) (lf 1071972719321268238) (lf 2023635) (lf 2023635)) (node (lf 1040505) (lf 8707800028486463782924) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8707628892800135020558) (lf 1204359)) (node (lf 1400995) (lf 6198817656675055681552) (lf 1098981670956892220) (lf 1400995)) (node (lf 66524816023593) (lf 819749693805674540) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 14966636582) (lf 15101272277) (lf 15101272277))) (node (node (lf 84122371432581) (lf 3309873) (lf 129753378816036) (lf 84122371432581)) (node (lf 96768366002340) (lf 7084306412609045069848) (lf 96768366002340) (lf 96768366002340)) (node (lf 139650460467358) (lf 6863008549512073887796) (lf 139650460467358) (lf 139650460467358)) (node (lf 942147) (lf 1004406082808283184) (lf 942147) (lf 942147))) (node (node (lf 113810124955787) (lf 3539287) (lf 747687701855387684) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 1144006672784883740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 7600977398250670227520) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 6936615357632695353352) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087250813074) (lf 11275624488) (lf 792726999885283370) (lf 954862087250813074)) (node (lf 64325255864371) (lf 8264961087021922041886) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724066449) (lf 1071972718918615048) (lf 114912724066449) (lf 114912724066449)) (node (lf 1117027414004498644) (lf 130851279847436) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4630618117) (lf 3424531) (lf 93468420816916) (lf 4630618117)) (node (lf 125906229502117) (lf 7084360451406527102992) (lf 125906229502117) (lf 125906229502117)) (node (lf 11585104749883086422042) (lf 9150512896649229615148) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 614427) (lf 15839420524) (lf 614427) (lf 614427))) (node (node (lf 2885804043) (lf 3359035) (lf 114360618450986) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 98966247473176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 116010422960178) (lf 1597603) (lf 1597603))) (node (node (lf 44531361882121) (lf 3342697) (lf 7674638258362913259556) (lf 44531361882121)) (node (lf 26941189365801) (lf 954862082686615580) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306960629901) (lf 112163608428616) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 6272631650169745866760) (lf 7449731119) (lf 7449731119))) (node (node (lf 6715326495144419672198) (lf 123158389325870) (lf 8781713122063677227050) (lf 6715326495144419672198)) (node (lf 64324987297813) (lf 9150512888952648220702) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 950362884863918092) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372063017957968363702) (lf 765688906225369100) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 7674584206371291693076) (lf 1006706695)) (node (lf 127005875298439) (lf 109960827043856) (lf 127005875298439) (lf 127005875298439)) (node (lf 33539064504349) (lf 1008906378532012078) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056347) (lf 116009483436068) (lf 2056347) (lf 2056347))) (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 114361155321906) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 7527136356769936703512) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893181639) (lf 9150503894947532996662) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 950373883201585212) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559497) (lf 3449251) (lf 9002857874867945439268) (lf 114910844559497)) (node (lf 91880723694654925561987088) (lf 927847081589604380) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405532684431) (lf 139651667968076) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944145) (lf 792708308187611144) (lf 7449944145) (lf 7449944145))) (node (node (lf 3959660571) (lf 12885426211) (lf 9002857881465015205936) (lf 3959660571)) (node (lf 1098981675319459988) (lf 1116985074618056744) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 680007) (lf 1004396184921784334) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 846753699786588172) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40133852209159) (lf 3260711) (lf 936830091722686484) (lf 40133852209159)) (node (lf 57727112241161) (lf 810731499300290584) (lf 57727112241161) (lf 57727112241161)) (node (lf 105565801316524) (lf 13690830894) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843423) (lf 1062972118746890278) (lf 1843423) (lf 1843423))) (node (node (lf 918828891648401540) (lf 3359055) (lf 114362363281476) (lf 918828891648401540)) (node (lf 130303739125901) (lf 136349643374616) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 7527172404258653405242) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 129756532932712) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 756688304778575896) (lf 801731996895559718) (lf 29139004497941)) (node (lf 92484965266054652776169490) (lf 16643981340) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 1004379691844468744) (lf 53331750395977) (lf 53331750395977)) (node (lf 8255332403) (lf 81373255860236) (lf 8255332403) (lf 8255332403))) (node (node (lf 10478164998020038606860) (lf 15033983072) (lf 103361072824376) (lf 10478164998020038606860)) (node (lf 31339772813353) (lf 9150485872852442087464) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826967) (lf 950349691261059092) (lf 1826967) (lf 1826967)) (node (lf 1040449) (lf 8781713105571002810380) (lf 1040449) (lf 1040449)))))) (node (node (node (node (node (lf 155653) (lf 794689) (lf 103363622961166) (lf 155653)) (node (lf 1288081172555055126) (lf 684626310076760080) (lf 114356189265976) (lf 1288081172555055126)) (node (lf 66524816023607) (lf 9150512894450206359592) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 116008409301012) (lf 1777753) (lf 1777753))) (node (node (lf 40134926082057) (lf 3244331) (lf 8707800032884510294036) (lf 40134926082057)) (node (lf 57728185999397) (lf 1116976278524887064) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114341559) (lf 1144027563506122798) (lf 17114341559) (lf 17114341559)) (node (lf 12986944728738600517712) (lf 122606955462698) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789811215) (lf 3539279) (lf 13959495760) (lf 43432789811215)) (node (lf 130304812916909) (lf 864777994168942620) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 113262180548666) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1071986467847127148) (lf 7449960491) (lf 7449960491))) (node (node (lf 83417800140907063963435012) (lf 112161125400604) (lf 91266444886054) (lf 83417800140907063963435012)) (node (lf 100617462112403) (lf 92369580261406) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510223433) (lf 950349690455752712) (lf 6510223433) (lf 6510223433)) (node (lf 64328208916533) (lf 8781316788803793485836) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1597579) (lf 3326217) (lf 846754799298215950) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 92368640737296) (lf 1062957271447568452) (lf 88255274414894044227608610)) (node (lf 94300641405253634983526424) (lf 98967589650476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711950553) (lf 14161428530) (lf 16711950553) (lf 16711950553))) (node (node (lf 110512261177481) (lf 3309875) (lf 11140530214) (lf 110512261177481)) (node (lf 32438747504683) (lf 94568200896536) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362543153) (lf 9150404814656219037748) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 1062965522348212272) (lf 1876163) (lf 1876163))) (node (node (lf 927828394321764490) (lf 3490139) (lf 6494019616045590200356) (lf 927828394321764490)) (node (lf 61026184060967) (lf 98959536537628) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 113262583201856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 93467615510536) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080579607) (lf 100066497314862) (lf 846770192461004842) (lf 2080579607)) (node (lf 64324987412517) (lf 9150422816960100646942) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322158224) (lf 14161117196) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117027413064843444) (lf 738667308461096972) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 107762072190996) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 100065222246416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399648939) (lf 9372062976718496792620) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 950350791846445092) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3522875) (lf 11811618864) (lf 11476787339)) (node (lf 26941055131661) (lf 7527091320773662916632) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713432342661) (lf 123157382692916) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 116011630624824) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605750792) (lf 3285391) (lf 8707664933691781955620) (lf 10035389090457605750792)) (node (lf 3288719401) (lf 900819985864507420) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983758) (lf 6494001586253917896712) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573028832560988180) (lf 12080930868) (lf 8707664940288851722288) (lf 10330573028832560988180)) (node (lf 99517816152213) (lf 136350046027806) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 1062965519932293132) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306077753) (lf 8707628891700623392780) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 8707628896098669903892) (lf 9597689991)) (node (lf 1035927981061849222) (lf 9371864802941729341456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 33538661785629) (lf 1116994970222805038) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321693) (lf 1071979317867429924) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 3342661) (lf 13153894456) (lf 112709673787531)) (node (lf 59926403915789) (lf 9371810764144247308312) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486430125394151096454) (lf 9371900852629469298742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1071979319478042684) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3383707) (lf 1071946878650482724) (lf 1204243)) (node (lf 864788446778294416) (lf 1117002666804314140) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 139651802185806) (lf 1712209) (lf 1712209)) (node (lf 7315726417) (lf 846751503716155400) (lf 7315726417) (lf 7315726417))) (node (node (lf 12550660251) (lf 13423370312) (lf 1071953475720249392) (lf 12550660251)) (node (lf 65424767508519) (lf 9150395800859894513704) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038938879508502) (lf 122605076414478) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1144052310303654074) (lf 7674692288364302270476) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8707601871202370748430) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 79167924437008) (lf 8707746011679214305340) (lf 999886538786652302)) (node (lf 35737953542185) (lf 116559507521576) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385241) (lf 116008409694228) (lf 5973385241) (lf 5973385241))) (node (node (lf 79791760605869320014209030) (lf 3506477) (lf 96768029491236) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 7526983234382605828120) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114292383) (lf 1144030862041055278) (lf 17114292383) (lf 17114292383)) (node (lf 123709958095064) (lf 1062972119015325738) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81605370723237347941498886) (lf 3473749) (lf 15838576744) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 837761893560287260) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 136351925076026) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 76974940848136) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283283) (lf 756694358199435294) (lf 936839988938145830) (lf 117110136283283)) (node (lf 8929043885775664726162) (lf 1116979577059917854) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 950357387037261832) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724918087123332661300) (lf 96766418878476) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 1089541) (lf 3326221) (lf 846754802251038734) (lf 1089541)) (node (lf 99517413531813) (lf 819734300642885648) (lf 1071986461069115496) (lf 99517413531813)) (node (lf 33539064487963) (lf 105564659515436) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 14161510460) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 11140923430) (lf 7379454313395251101828)) (node (lf 90068884532266470469812234) (lf 10200924184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 1098994319367241776) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 3440993) (lf 7674611236765148987428) (lf 9346855575561)) (node (lf 61026049810447) (lf 116553870065692) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871693) (lf 123158187999296) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307833036972) (lf 103363220307976) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10671562903) (lf 109962102112302) (lf 846770195413827626) (lf 10671562903)) (node (lf 64325524332597) (lf 7822284265248361283614) (lf 64325524332597) (lf 64325524332597)) (node (lf 679955) (lf 1004393985764278284) (lf 679955) (lf 679955)) (node (lf 16712130803) (lf 8707601870102859120652) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 130851816718356) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 102264245534736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12550758555) (lf 927840484519739438) (lf 12550758555) (lf 12550758555)) (node (lf 2056415) (lf 1004399484933111844) (lf 2056415) (lf 2056415))) (node (node (lf 1155085) (lf 3309885) (lf 11812012080) (lf 1155085)) (node (lf 59926403964965) (lf 100065759117336) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 102266795671606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 14966128696) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059469) (lf 3195253) (lf 90166933258276) (lf 114908697059469)) (node (lf 3288703017) (lf 12214255644) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 8265069198701746569292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017630414) (lf 8707610875103090622472) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 84122707067016) (lf 13087719478) (lf 1062946276330897456) (lf 84122707067016)) (node (lf 134702859460773) (lf 810740295393460264) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 950340894765252622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708437720) (lf 792710503989641228) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 7231916391796985692180) (lf 13355835527)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557187765) (lf 12885426222) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101305045) (lf 1004399485067329574) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552868493) (lf 3539273) (lf 16375513144) (lf 112711552868493)) (node (lf 97318390292621) (lf 9371846792941266337816) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 9372062982216054931510) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1062965523690389572) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403094675) (lf 3539327) (lf 6936741474914936373286) (lf 10403094675)) (node (lf 105564995911824) (lf 13690830876) (lf 105564995911824) (lf 105564995911824)) (node (lf 44535523155985) (lf 139652204838996) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315529777) (lf 1062924286098735112) (lf 7315529777) (lf 7315529777))) (node (node (lf 15944730714125) (lf 13826023502) (lf 846774590507515954) (lf 15944730714125)) (node (lf 11437512781245968597014) (lf 100066832859176) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023641) (lf 122605076807694) (lf 2023641) (lf 2023641)) (node (lf 17114816751) (lf 9002857861673805905932) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8781397854696597929998) (lf 1335429)) (node (lf 417827) (lf 1116971880478375952) (lf 9002947960054632546364) (lf 417827)) (node (lf 66524279119913) (lf 136350717116456) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 14161313828) (lf 8120901705) (lf 8120901705))) (node (node (lf 92919001325703) (lf 3178801) (lf 107763145932836) (lf 92919001325703)) (node (lf 97318121824393) (lf 6641584554839210524696) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019870952112286) (lf 16643981358) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 876647) (lf 116010288349232) (lf 876647) (lf 876647))) (node (node (lf 87420906365063) (lf 3408215) (lf 134156257230956) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 954855485616750620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710789) (lf 7600959383852160712768) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 8707493781512778776584) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 810740302842593320) (lf 792726996664057898) (lf 117110136283269)) (node (lf 33538930286643) (lf 7527082316872943042590) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858284177) (lf 116007604387848) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905641205941) (lf 107761535320076) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630585349) (lf 3440913) (lf 1062927584633618446) (lf 4630585349)) (node (lf 125906229469349) (lf 1116971880478523408) (lf 125906229469349) (lf 125906229469349)) (node (lf 11585104750433446281258) (lf 9150503889449974857772) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 680011) (lf 14966980688) (lf 680011) (lf 680011))) (node (node (lf 1138699) (lf 3178809) (lf 11408965674) (lf 1138699)) (node (lf 837764100167843978) (lf 7822230218754297856024) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663171) (lf 105565196386356) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 950362887414054962) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 3342691) (lf 6567833613938326896676) (lf 44531361898505)) (node (lf 11142328842871013457934) (lf 819754091852234780) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 130306155323533) (lf 7600977402648716738632) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 129751499767816) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159251) (lf 116559171977262) (lf 8707800044979138199594) (lf 12282159251)) (node (lf 33538661720085) (lf 9150503881753393463326) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 950357387305697292) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 747674510937079820) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 6567779561946705330196) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 7527172381168909221904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738222026805) (lf 900819985864507438) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728667) (lf 950362886474530852) (lf 1728667) (lf 1728667))) (node (node (lf 42333143965709) (lf 3440961) (lf 11945836594) (lf 42333143965709)) (node (lf 33538393350181) (lf 7822257240352062128152) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 7527172402059630149686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 130856849883192) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316510998665) (lf 3342709) (lf 846766896878944292) (lf 97316510998665)) (node (lf 4362477609) (lf 12482723868) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967751) (lf 123158993305676) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976913) (lf 8781415865796572561416) (lf 7449976913) (lf 7449976913))) (node (node (lf 118757524684936) (lf 900827140743299136) (lf 846773493948710960) (lf 118757524684936)) (node (lf 1098981675319574692) (lf 927833887449923624) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 729159) (lf 1004392886386851854) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 8781442889593360089100) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3162407) (lf 7674647256766074994708) (lf 1122313)) (node (lf 57727649128487) (lf 711652306021744664) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565801365684) (lf 13422362670) (lf 105565801365684) (lf 105565801365684)) (node (lf 778319) (lf 950367284655325222) (lf 778319) (lf 778319))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 129754989428796) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 113259898847256) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 7600923351756606799930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108016365720617126) (lf 122609505992784) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 6936768496512700645414) (lf 7748434236364146507923)) (node (lf 30240126951443) (lf 1144027563506122780) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510223439) (lf 116009617580070) (lf 6510223439) (lf 6510223439)) (node (lf 663601) (lf 6124958620587021942796) (lf 663601) (lf 663601))) (node (node (lf 10478020865789331144716) (lf 15033172003) (lf 8781496953679609561138) (lf 10478020865789331144716)) (node (lf 12282290327) (lf 7527136365566029725736) (lf 12282290327) (lf 12282290327)) (node (lf 1728663) (lf 1071979316391034894) (lf 1728663) (lf 1728663)) (node (lf 8523817057) (lf 1062926485121990668) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 6567833601843698991118) (lf 1335431)) (node (lf 1466531) (lf 9150296708473952649232) (lf 8781713131959281877052) (lf 1466531)) (node (lf 66524816023577) (lf 1008900880973807660) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 14161362986) (lf 14564368585) (lf 14564368585))) (node (node (lf 92919001325701) (lf 3162419) (lf 134151425392676) (lf 92919001325701)) (node (lf 92919873962120) (lf 9150341748868272947224) (lf 92919873962120) (lf 92919873962120)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 950367285326413872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124955783) (lf 3359067) (lf 6936723459416915230756) (lf 113810124955783)) (node (lf 26941189349415) (lf 94561087356956) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 9150503900445091135552) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 81372987424776) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 13087604776) (lf 8707655929791062081578) (lf 7822230218758660702340)) (node (lf 33538661834789) (lf 9150404802561591132190) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085556881) (lf 1071979315988381704) (lf 123709085556881) (lf 123709085556881)) (node (lf 1117027414004498612) (lf 134149814779916) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 96766955749396) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 7379508356586416799760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685107379) (lf 113261241024556) (lf 12685107379) (lf 12685107379)) (node (lf 1007643) (lf 15839518828) (lf 1007643) (lf 1007643))) (node (node (lf 9597722763) (lf 3391803) (lf 11409358890) (lf 9597722763)) (node (lf 1053944578863022218) (lf 9371756720948718764056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 122607492726834) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398541) (lf 3178861) (lf 792723701350400036) (lf 44533509398541)) (node (lf 26941189365777) (lf 1116991671687872540) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 8265069196502723313736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 6493992579054663139336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 136352529055790) (lf 9003074050948594499626) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 113260301500446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1004406080392364044) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 6936741460621285212172) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 8707601874500905631764) (lf 2617319431)) (node (lf 819747502366670982) (lf 7600977371862391160848) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 33539064438813) (lf 12214255662) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956932425629850) (lf 122606553202724) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 11946229810) (lf 81000834017446539126980612)) (node (lf 59927477755949) (lf 7822284261949826400280) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503794375) (lf 112162400469046) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 116011094048828) (lf 16443547813) (lf 16443547813))) (node (node (lf 792713258540826760) (lf 3187075) (lf 7674728330355460833316) (lf 792713258540826760)) (node (lf 106114751766697) (lf 954868679756480540) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297862) (lf 116562057658446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944113) (lf 846751500763332616) (lf 7449944113) (lf 7449944113))) (node (node (lf 3959676955) (lf 12886237248) (lf 8707746005082144538672) (lf 3959676955)) (node (lf 1499191) (lf 11274666024) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 950356287928270862) (lf 679959) (lf 679959)) (node (lf 17114816747) (lf 76972793724940) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40133852209157) (lf 3309863) (lf 1098959680723943444) (lf 40133852209157)) (node (lf 31339370061861) (lf 819738698689249304) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953542839) (lf 954876376337989678) (lf 12953542839) (lf 12953542839)) (node (lf 1827023) (lf 1071972720931880998) (lf 1827023) (lf 1827023))) (node (node (lf 1171471) (lf 3408207) (lf 13154189380) (lf 1171471)) (node (lf 103915728511141) (lf 9372062965723380514840) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 109963645616186) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108807751456828358694338600) (lf 129757338239080) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46731190542357) (lf 10939990040) (lf 6936777503711955402790) (lf 46731190542357)) (node (lf 92487031319406406334308386) (lf 17046683676) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436448841) (lf 950337595827666952) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 6272559594774731063308) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 1144037463741677664) (lf 1062952873400696888) (lf 85837127663780156267462668)) (node (lf 31339772813337) (lf 109962437656616) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023623) (lf 950350790772703252) (lf 2023623) (lf 2023623)) (node (lf 8523620417) (lf 9003074034455920082956) (lf 8523620417) (lf 8523620417)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 130851414065166) (lf 90119)) (node (lf 1288081172555055118) (lf 7526956208386795044880) (lf 1062963868517138488) (lf 1288081172555055118)) (node (lf 31339772715033) (lf 113260972589096) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 950362885400789012) (lf 6510288981) (lf 6510288981))) (node (node (lf 79790579942186610048679940) (lf 3260715) (lf 9002947938064399990804) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 10200776728) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114341535) (lf 1008922871206674478) (lf 17114341535) (lf 17114341535)) (node (lf 123709890961617) (lf 1004406082405629994) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 43433863553039) (lf 3375445) (lf 129756331606096) (lf 43433863553039)) (node (lf 130304007577741) (lf 10603446300) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 116560715481146) (lf 5302231115) (lf 5302231115)) (node (lf 8255266859) (lf 1071986468652433516) (lf 8255266859) (lf 8255266859))) (node (node (lf 83418980840614172431630340) (lf 1335324) (lf 1062940778772758566) (lf 83418980840614172431630340)) (node (lf 102816485367955) (lf 9150359766565317345310) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750363153) (lf 1004392885984198664) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724918087124272316468) (lf 90169349013516) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1335443) (lf 3178765) (lf 1071934784022183950) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 9371702673355143708688) (lf 8781713136357328388164) (lf 88255274378863047984037892)) (node (lf 94300641436780481642561560) (lf 9150404810258172526636) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 15101272217) (lf 14966734898) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261243017) (lf 3326259) (lf 103365233573926) (lf 110512261243017)) (node (lf 90067113590792198824411146) (lf 837753097467314200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1441187618913452080) (lf 100067638165556) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 1062972119417978928) (lf 1876131) (lf 1876131))) (node (node (lf 927828394321764486) (lf 3318163) (lf 6567806592340562624548) (lf 927828394321764486)) (node (lf 61026184060943) (lf 102258474074140) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 8265096213702441074752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233612) (lf 96766150443016) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3691192343) (lf 100060054863918) (lf 1062942977796014122) (lf 3691192343)) (node (lf 64324987412501) (lf 102265185058846) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229187940496) (lf 14966423564) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 6936714439023520940044) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 114359142055956) (lf 11074084997)) (node (lf 1368103) (lf 9371765723749927010320) (lf 1368103) (lf 1368103)) (node (lf 12550824107) (lf 139649520484396) (lf 12550824107) (lf 12550824107)) (node (lf 2056413) (lf 1004393987374891044) (lf 2056413) (lf 2056413))) (node (node (lf 11476885643) (lf 3178813) (lf 103365904662576) (lf 11476885643)) (node (lf 59926672416811) (lf 7822239225953552613400) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111478853765) (lf 136351522422836) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 116012436029496) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389090457605734408) (lf 3441009) (lf 9002812838871671652388) (lf 10035389090457605734408)) (node (lf 35737416622097) (lf 918834384642424860) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898083468) (lf 136352864600136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 747672308692598792) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 84628054252196339615170568) (lf 13087703092) (lf 846773490995888176) (lf 84628054252196339615170568)) (node (lf 134702322573477) (lf 139648580960286) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 1062972117002059788) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121032761) (lf 8781415867995595816972) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 6567833605142233874452) (lf 11208302727)) (node (lf 1384489) (lf 9150512881256066826256) (lf 1384489) (lf 1384489)) (node (lf 95507501207548606221221916) (lf 12482723886) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6241820749) (lf 1098994318561935396) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835723) (lf 3375433) (lf 13959299128) (lf 112711552835723)) (node (lf 59927477723149) (lf 7527172385566955733016) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1098994320172548156) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 3408255) (lf 1098968476817358884) (lf 3422724115)) (node (lf 105564995944616) (lf 13422362652) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315726385) (lf 8781496930589865377800) (lf 7315726385) (lf 7315726385))) (node (node (lf 12550627475) (lf 1144024269602144328) (lf 1098975073887125552) (lf 12550627475)) (node (lf 11437233557518980268054) (lf 98967321215016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1777875) (lf 950362884998135822) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 846753702739410956) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 6936723447322287325198) (lf 1106053)) (node (lf 303139) (lf 837748699420655632) (lf 936852083566051388) (lf 303139)) (node (lf 35737953542169) (lf 9150593959243499175976) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 1062965520469164052) (lf 6510288969) (lf 6510288969))) (node (node (lf 79791760605869320014209028) (lf 3457327) (lf 97867541135396) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 9150296712871999160344) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114259615) (lf 1117015860944044078) (lf 17114259615) (lf 17114259615)) (node (lf 123709958095056) (lf 1071979318270083114) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 81605370723245044590043146) (lf 3490133) (lf 15972810856) (lf 81605370723245044590043146)) (node (lf 130304812884109) (lf 900812289282998300) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 9372062984415078187066) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 6051162634893771505672) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 10940039198) (lf 1062940778773151782) (lf 99516071190661)) (node (lf 8929061900174174208146) (lf 10603577374) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 116007603994632) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905641320661) (lf 97865930522636) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 872488965) (lf 3162383) (lf 8707709957593427836942) (lf 872488965)) (node (lf 95119098552453) (lf 837748699420803088) (lf 1099008059235991656) (lf 95119098552453)) (node (lf 67624059232307) (lf 9150485875051465343020) (lf 67624059232307) (lf 67624059232307)) (node (lf 761931) (lf 14966816828) (lf 761931) (lf 761931))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 129753513033766) (lf 7379454317793297612932)) (node (lf 90068884532267569981440010) (lf 6715425574329711493144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565315) (lf 7527136372163099492404) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1099000916437008432) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854093) (lf 3473761) (lf 765702103586127908) (lf 26939175854093)) (node (lf 61026049777679) (lf 136347495284764) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 9371954901322555981888) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 107761266884616) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893319) (lf 109964249595950) (lf 8707709972986590625834) (lf 10268893319)) (node (lf 31339638464533) (lf 8265006123018195828766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 1004396184787566604) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 8781388846397831544844) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 134150351650836) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 7379562399781945344016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16845856939) (lf 954862082686615598) (lf 16845856939) (lf 16845856939)) (node (lf 1826971) (lf 950357388916310052) (lf 1826971) (lf 1826971))) (node (node (lf 15944059559947) (lf 3350935) (lf 129754184122416) (lf 15944059559947)) (node (lf 33538124898317) (lf 9371765728147973521432) (lf 33538124898317) (lf 33538124898317)) (node (lf 7822338331541218279556) (lf 7527136373262611120182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 129756532932664) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316511015049) (lf 3228021) (lf 1062939679261130788) (lf 97316511015049)) (node (lf 35737416605713) (lf 864793387331960860) (lf 35737416605713) (lf 35737416605713)) (node (lf 100948774286038799349235726) (lf 9150512914241415659596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 6936741458422261956616) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972861642219094152) (lf 1144021519950659638) (lf 1098975073886732336) (lf 972861642219094152)) (node (lf 134702859460757) (lf 819747494782418984) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 14161133582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 6936768482219049484300) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 8707655917696434176020) (lf 11208417415)) (node (lf 57727112241189) (lf 9371954874934276915216) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557187757) (lf 954873077803057198) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101305037) (lf 950357389050527782) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3375437) (lf 107764756545596) (lf 112711552835717)) (node (lf 130304007577771) (lf 9150503878454858579992) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877828) (lf 139650191573046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1071972722945146948) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 1597475) (lf 765703203097755686) (lf 12013707411)) (node (lf 864788446778294416) (lf 1144026463994478620) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750412361) (lf 136354475212896) (lf 53331750412361) (lf 53331750412361)) (node (lf 860241) (lf 8781713103371979554824) (lf 860241) (lf 860241))) (node (node (lf 33537051025429) (lf 14228414548) (lf 936846584397103154) (lf 33537051025429)) (node (lf 12282388647) (lf 7084387486198430908456) (lf 12282388647) (lf 12282388647)) (node (lf 1777815) (lf 1062965520066510862) (lf 1777815) (lf 1777815)) (node (lf 17114783983) (lf 8707745985290935238668) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 6936741461720796839950) (lf 1597573)) (node (lf 1351843) (lf 9663905808) (lf 1062952873401057340) (lf 1351843)) (node (lf 66524279119897) (lf 9372062974519473537064) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 14966620196) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187370119) (lf 3211569) (lf 114360215797796) (lf 110511187370119)) (node (lf 97318121808009) (lf 6715371531134182948888) (lf 97318121808009) (lf 97318121808009)) (node (lf 139650863153310) (lf 1144050653250650158) (lf 139650863153310) (lf 139650863153310)) (node (lf 942183) (lf 122607358115888) (lf 942183) (lf 942183))) (node (node (lf 113809185431687) (lf 3424599) (lf 6272640672762163413028) (lf 113809185431687)) (node (lf 8707709976289488486540) (lf 1116985074618007580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 9150485886046581620800) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 8781280757807751200776) (lf 16040943787) (lf 16040943787))) (node (node (lf 810731505810817156) (lf 1008898686447255592) (lf 6936768498711723900970) (lf 810731505810817156)) (node (lf 31339638579237) (lf 9150395795362336374814) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573265) (lf 122604674154504) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641074869) (lf 9396092940) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 8781713106670514438158) (lf 1409392645)) (node (lf 125905424130181) (lf 9664053264) (lf 125905424130181) (lf 125905424130181)) (node (lf 11585104750433446281242) (lf 112161729380396) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 679963) (lf 1728616) (lf 679963) (lf 679963))) (node (node (lf 1006739467) (lf 3211577) (lf 103365502009386) (lf 1006739467)) (node (lf 1053944578930204834) (lf 8264952076524132401176) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1613893) (lf 7527172400960118521908) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 950367285460631602) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398543) (lf 3211625) (lf 792723698129174564) (lf 44533509398543)) (node (lf 11142328842871013425166) (lf 918833285130780700) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 130306960629957) (lf 8265060189303468556360) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 130851011411976) (lf 8523735119) (lf 8523735119))) (node (node (lf 12282224791) (lf 116561319460910) (lf 1062942977796407338) (lf 12282224791)) (node (lf 64325524299813) (lf 112160789856286) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 116007872430092) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 6494019602851450667020) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7231862348606289805445) (lf 3473693) (lf 738671706507608084) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 7600959357463881646096) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026781) (lf 927841584031383598) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056395) (lf 1004406082002976804) (lf 2056395) (lf 2056395))) (node (node (lf 42334217707533) (lf 3506497) (lf 103366038880306) (lf 42334217707533)) (node (lf 26941055082509) (lf 9150422813661565763608) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 134154579509304) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697043081) (lf 3252619) (lf 8707709969688055742500) (lf 114908697043081)) (node (lf 3288670225) (lf 900825483422728220) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 136353133035596) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976881) (lf 792708304966385672) (lf 7449976881) (lf 7449976881))) (node (node (lf 118757524668552) (lf 918841539252813888) (lf 8707709976285125509168) (lf 118757524668552)) (node (lf 1098981675319574676) (lf 954855485616799784) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974937) (lf 950350790370050062) (lf 974937) (lf 974937)) (node (lf 8523833451) (lf 9002803818478277361676) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13745036271623) (lf 3211559) (lf 9002812830075578630164) (lf 13745036271623)) (node (lf 31338833174537) (lf 756688302966538264) (lf 31338833174537) (lf 31338833174537)) (node (lf 105565801365676) (lf 1144024264971190318) (lf 105565801365676) (lf 105565801365676)) (node (lf 1040479) (lf 116009617653798) (lf 1040479) (lf 1040479))) (node (node (lf 918828891648401546) (lf 3490125) (lf 130854501072956) (lf 918828891648401546)) (node (lf 103915460059277) (lf 116558433779736) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912455598217) (lf 7822284280641524072506) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032777) (lf 1062965524495695952) (lf 8121032777) (lf 8121032777))) (node (node (lf 1220629) (lf 10939924496) (lf 7674638259462424887334) (lf 1220629)) (node (lf 32439150206995) (lf 14227767324) (lf 32439150206995) (lf 32439150206995)) (node (lf 53331750412305) (lf 116010288668720) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577299093589848621104) (lf 6936615359831718608908) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 882808885621522488) (lf 10478164980977407000588)) (node (lf 1107986125593821334) (lf 105564391079976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827015) (lf 1098994317085540366) (lf 1827015) (lf 1827015)) (node (lf 8523817025) (lf 1071933684510949388) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 6936768483318561112078) (lf 1597575)) (node (lf 1351717) (lf 86871082516496) (lf 9003074060844199149628) (lf 1351717)) (node (lf 66524279021593) (lf 1116987273641312300) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 14966669354) (lf 16711885013) (lf 16711885013))) (node (node (lf 110511187370117) (lf 3195187) (lf 93469628776486) (lf 110511187370117)) (node (lf 96768366002312) (lf 92369177608216) (lf 96768366002312) (lf 96768366002312)) (node (lf 35738222010417) (lf 7379517383576880857140) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 1004410480854859824) (lf 1892581) (lf 1892581))) (node (node (lf 711647915559436422) (lf 3391835) (lf 7674593222366639472676) (lf 711647915559436422)) (node (lf 26941189349391) (lf 837764092583575580) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 112163071557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 7231790284410349322248) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087049461892) (lf 11544059948) (lf 9002803834970951778346) (lf 954862087049461892)) (node (lf 33538661834773) (lf 100066161770526) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085524113) (lf 1098994316682887176) (lf 123709085524113) (lf 123709085524113)) (node (lf 1117027414004367540) (lf 6125057699778824273932) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 97866467393556) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 98965710602256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685107371) (lf 116559775957036) (lf 12685107371) (lf 12685107371)) (node (lf 104576584825608356753915930) (lf 15973638254) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403029131) (lf 3440955) (lf 129753781469226) (lf 10403029131)) (node (lf 1417261) (lf 6863008534118911098904) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 113261777895476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1062965522482430002) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398537) (lf 3244397) (lf 8707655926492527198244) (lf 44533509398537)) (node (lf 3288719405) (lf 12080021532) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 113263120072776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 6936714436824497684488) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 1335342) (lf 801737494453698608) (lf 31337759285257)) (node (lf 103915996995749) (lf 116558836432926) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 950367282910494732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440393785) (lf 7231889365801174908940) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 9002749779680795328532) (lf 1543626759)) (node (lf 1035927981128999074) (lf 8265060158517142978576) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738221977645) (lf 900822184887795758) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017453136196747268) (lf 3227973) (lf 129754318340146) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 8265006119719660945432) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 9371864823832450269238) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1062965523153518652) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638247921714299016) (lf 3219847) (lf 8707800041680603316260) (lf 7674638247921714299016)) (node (lf 97318390276241) (lf 1008911876090232860) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191291231262545068174) (lf 9371900865823608832078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909393) (lf 74773770469384) (lf 909393) (lf 909393))) (node (node (lf 3959644179) (lf 13087801408) (lf 8781532981377116962864) (lf 3959644179)) (node (lf 31339772796967) (lf 1144006672784932904) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 1004399483456716814) (lf 974919) (lf 974919)) (node (lf 17114816699) (lf 1062926485121597452) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 8707709960891962720276) (lf 22541666230281)) (node (lf 26940786647049) (lf 837753097467166744) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953542815) (lf 1008919572671741998) (lf 12953542815) (lf 12953542815)) (node (lf 2089183) (lf 1071979318001647654) (lf 2089183) (lf 2089183))) (node (node (lf 17043571204103) (lf 3440975) (lf 129755526299716) (lf 17043571204103)) (node (lf 97318390243469) (lf 139648178307096) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 9150503897146556252218) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 130856044576872) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 13087473688) (lf 7674647266661679644710) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 756691601904173086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 950340894362599432) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 6493920523659648335884) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038557708) (lf 16644595832) (lf 1071960072789655608) (lf 10478164998020038557708)) (node (lf 66524279136309) (lf 9150503887250951602216) (lf 66524279136309) (lf 66524279136309)) (node (lf 1630359) (lf 950356288330924052) (lf 1630359) (lf 1630359)) (node (lf 991329) (lf 93468018163726) (lf 991329) (lf 991329)))))))
set_option maxRecDepth 524288 in
private def p33978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea41ff923ca6df0dcc0eb45cf8326173a9b6c38307ad4dae08c858ca6d31ecc3e653678102070a9b2c60f0b0e1a12433c8d910cd4d8e87190f90762424a345c66f0b3a1a2a458c95b11614d86496935f92b621229aec7b10f5a1af24a7c957129d4cde0d3935ca66b19cc0ee8685125225940d2933490bb4cdc42e535d8c2619cc0ee934304094d6e3ee87db0d794d66025819726af008407c48438b5e210a9aac32d23b14d4e2d786710b9d4d462d785ce8b9713042e5534f8b5e172a9a6c16f07114d2e0ed845703f14d260fc934790a6211a9a2c1d9034a4c241025343a48e0712059c1a5264d02c6058800f01654d063c887950d794cfe0be93178b564c5a99ec37310ca075c49888c2a67718b40e8533987fa0faa99bc96512514cd642e8204a66718b4988532b8cf64caa998c1e30222083298ec60d0b564c72997c93111ad258e4b28962a65b04b40fb532b8c3e19b4346532989b61402993c67903ba0812992c4f512132424991c96111d14c8631693129217256c485531f92c2259a98ec5c3038a4c6e4848961108d4c66484896110bd4c5e2e193159216256c42a81f8a62706b40e8531183620742987c10502894c36498886490a72584429530b83b248fc984c1f9260f21744b288508a23144432e47318cf61cc2982c7af26071e5c980c61f0f994bfe3098684844f010411352fd8ce213042e65233818248ca97dc6f30de2180a97cc7170e8d4bde35a86a900ce098297ac04b01f12136498884ca5e7030407852f1909e21a217bc21b01820bdc15d52ef857e1ca2976c6d50e514bae0a580f0a5d3031c32e52e78e220ada95ec0c1056903ee10e92bc81ef03dc00880faa5cb1aa439452e38c5a074a2a3c6ef0e2e151c13252e18efe1f32945c6a325154b7e0d683f109214b6610e92d8a5bb1b6c3ce52db8e0a0cb405d82aa9197251446552d982de0f2493e4423841e1b1c3e38225084622de435895f116d4b5e31487cea5ab031415c52d3895e147425f52d1910221a2471c92711c54b3e296853b0cb94b360b792cb8096065a964c6e50df94b1e3818720a58b0bb415d52c389be00aa960c4af0b7a12f295fc21d0d521ac4132801b07214af600c802104ca1aac1c846d1841e1b441db8224a57702dc09780daa4c71874301495580a617240cf481980a6498a3e9c81912a91f2e3e585ed0fa54ae63858728a56f07a40f3802aa56b12143a352b38d621d1a403c80700194ac638882b8a55f04bc1ad52ad84220f7c1be52ab8db21ca2954c94d12be24da26ac4b10a721352953c4af0d9e16f425f4537842e01441e582448a5714dc295865c913b0afc257872f0d9e16f42898809097d213e4ae889c903b207442752a58cae150a40ac81512a54a8e25884d4a53f01c4301495191c220464a289509013059c3bc821511b623844048811113a21044a8929f06fd4a862058788a53f1e242058186a53b085c0268309047949de03582609287097412f80190d520af249ac21724ed21e640c894290eb257443a480d842e015436f82428d3b203443c455b8d3a206449a406d896601b42ad86ed09c90aa638182a8a5371c34387865ca533085c36e877d048a004c1c6529790ee220e4af8882a50b0a4410b929704821a7c3509284a52f003c00882610d520ae294ac16706f5228e40888a2a52707c405c82cf08ce0a9c948c881118d22d644e895d11694a3e3888728a51b12c402a86df09a14a2e3588728a51312c402a86df09a5210e30f85d0902b2054421488192ba2202943c7c30f11227e4af889e8a07085413c83df0a0600241bf528584c2151e00c82b88a83151c3228540a5072504390482b924e20aa940c4a116c549fe41488df92ae237a93ec77d071d49ee10b80550dbe0902436c95710d949e638d80c9057549de36e877d071e004c12252338e2e0ae2398c66d0c361a2a396c72d0d421cc2918c83114bb259442e41278cb214fa092c1250032049a52bca570b1215f452e4a57a46229742b58a56a463160c2bc8d34a45f48c49198753245d48c69199230a4eb15f437b92289ed33da47b6851d1e25297652e857114a930be02e86e504a12f265e486fb185d48ce3b18759246549ce0628711057949c633d86230b3e1a2a937c67b0b5e186c3014f4184ea09a47a0526d8cf61894346526b81820bb40784e9f9d3e3a743015269a4d21dcc3b69208a4d3472c3b291cca4cf19fc24c526588a21f863f187e10d79140e372825289fb140c2f584fca4c712c42e486db09a91c5638a87130cb9498631581d2a4bf18ac0ea525d92c2242292dc6690b8207dc92cc90b24af256c42a525590a6258449552538a0e1482481c50f0ac5206e40d8902a4a3188c33d8593249e1914344458d8cfa136c284858d0abd493e26d867b0b26157a926c67b0b3219bc3444f299e563c8c1ef8f28a4973d147ab82791eb51d3638b82bc8e971d34354874aa4930724923c85d12ca2112922c62d03a925ae432893112d5075e0ed845b086d07360eb85ef0399490e1b1824100220ae2920c3590b0603540a1523f8cf2076491d523d86e60faa668c5fd0bda329605384fe95c30dcc22a83bc8eb712bc2c2858109751d563ad8755242d2b2e5658ca519a20ff46594acb95c22b2c1fc8ab8994b103c2018ca4a47706a41025239817e030c32e523782de0e3291ac04b01e5) (ReplayFast.packedGroup 6 0x496e43088ff24b5509e286853ea84b069c20581c8a847012426754218daa1f3aa0fc50b0cb9507605e80f8a83718943445419834a076410153f3814a18a49f95417a6ee1532a0ac4b9279e147ca09c8f51219256633384b912b24f3a991c4ef2646147aa08c16d04194e6626c9398a81f08340f28492870b0e140ba540d8a1215723d2c73b0aa51e7e3d286a30f3d502e3128690a81318ec2a754078dde0992a02c5d3251a0f6a217c42f12314d16335817d26e612e49a254038ea21532a00d31b03854fd602a86df04894fa6283854ca7cb19949fe53bd8bfa1f429b2c5090abd4d1698d93cea67f18a427f85fd0f9d4cd60ec93d8a5ff19bc34452e78e6e1532969c80b10514b16336868ca57b101c97f5295808a01242e6406980d2180a949c4c9269d499e28f854d11f623ba44ec39b1139496e33a93f4a48718849f24f418cd24ef2617c67926892b86334933e90130e6c4044423850a108a4b2c213252525862d5925a92bf0d84921495d8f564e724adc6132669255e3409266929b0fe4570494987724fa24a2c67326c9089e36982269287086c4a1493b85da4af2498c21b25cd249e10d92c4924b1b2c96945478436151a491c2731e81248610a929491b309ec61742a984260aa2103c679040d0936108824c86ff08541bf437d842a0df21c0c21507010dee10a837a84a30844128425584220952127c211049d0aae10982aa854f084c15342ad84260ab2157c213055d12ee25784ba897b12bc25e44bf895e12fa112c20f044908ae107822a8a9f19d42a745c38b56170a2dfc5ab0b7d080e33c8202841319e410447e98cee1fa22a9c6750aa5153633a854c8aa319d42a84229841e08a2111c20f0445231646c88c4923724c448d485992622162405c957101520fe4ab883e923f257c4a648dd92be2372435c95f10d523d64a488f4906f252441b483b92b620ea0b4c95b02d1245e4b0891691e32584478491992ca246245dc9651175233e467893a91cb233c4724823924e208a45cc945117121064a28840900f2574403482f92ba20ba31fc9230c7d2476490863e9237249431f4919923a18fa48bc91f0c7d179648c85e4922b246c2f2483b922e179240bc9150bc905a641d8168801b205c006480f901e0032405c80b00194ffe37282538422094a102c67904094ff630986858ce61a122e5c61d0ce2172a345c67b0d154fee31693d6a69b08749a652a7807e4a9a96dc21325b54b5610d92d4a4ef086493b5233843648ca939c21b24e549f610e927c926b0f1c49a5299878e4a62481c67d12051d3610d874c848b085c1224243842e090a266c4b10999134e25884d282eb16d40ba423f842e08fa120c217048108f610b823c84c7086413142658432099215ac21b05691a3e33d868e8d1b19ec34646898cf61a22130c21904c1097e10c825e84bb086412e45d38b5e174a2e6c5af0b9917462d785d0899f12c426744d1896213422afc67d0abd1a4633d869089cb12cc27242bd84360af215bc21b056d0aee10d82ba8573086c15c45618cfa15822aec67d0ab9158e33e85628fe319fc3f8438f843a0e3a1c8c21d07210e3610e838c871308741c4438b843a0e2a91bc21d246d4fe60d89244841b1a041065279843649e2942c2eb25094936311924ca7ef06ac0e753f5840618ec2a753f389b6165428052ff834e184c33981c926c24bfa9f8c5090a854fbe998802aa7db010c05453eb8cfa136c30153e987660eec8a453e7a702217a9f2c1d103aa062c9c453318d024cc298ec407034e4c729f1c5bd1d594f863d787d091ef24c447b53df8f021f2a991d32311e11f363c087cc92b3242427747c992b21f229eec50927b719bc2c7853ca7b319e40d28204a65f19a40be934a91d7256c47545c18b5605f49a592590b812196432932f094d4f269e484a690b7236442d48a192ae228298fc85526be070245ed31f11794f5e3d987d0a7ab1f649b753d3897213d29e8c0eb00554f3e2d585c0a79b03540fd53cb82f619a43c1931ca793214c46953c791d6256c41a53c589b213ca447c949111e0cda9e1c8fb10614e563359394a62f19a498b53c18c5a1f329dfc21707a94ef60c19316a7771ebc3e653b9897213ba9dbc18303f14eb61ea93ad07ad4ed643088b107d9204e006892710254ece0d281c4a76301fc0e453af8b5605dc2e153ad80a209029d5c0a3039948ee33c923aa753214c419490f9262243a41cc8d9107123ee4b288faa74f011405452b1808603c20e5c21b256107060e585d903814e9631e863103f14e8e2d5860b03061e0c33485c28b9716bc2e553a181aa15b40a152fd8b5e4bf29cfc5ef0c021f329b9c60d26e504460d68681041a07540e88111273d492e8bc828f24954e7e0c4938891272364449539d84920fb29cdc949111d495e0be81f88b9f16bc2e74849a68e07120cac66b01aa212492b81f6831b06540c6802aa7331bdc279539783b6116c0bd81f8a72b03540fb53938a1219729c8c1830cd21e0c98b538f8c4207429bec67b26f94e362ac8124a717028c92f4959a4ba25629c4c09b012200aa9c3c3eb270b10dc9c1c8af2703258445e537f8b5612e42df48ad92ca22b29bec6270d194dee26c891392ca244c2f247b78f6a1edc35e5379873a42429bbc969120325244805375810207229b9c17d03894dc606a8f98a47b)) (q (ReplayFast.packedGroup 6 0x47528cdd19b05860b54897519ba27a0b248cd4bc997961be45e455a3808a02baad0d5a122a60b2c7f255a1859e0b247d4559fa3563f04170912cab3b0f6c0b78390ab3716f4605557fab3655fc7de82cd1f4d55fe169957eab373fa48ab82cb235d5666acc82cf05c244c2acccfc505923eb2acbc2d32421565600880210331564e007801b0331564629a85a2803b007400f87b6ab1f011cac6c6d90481515e3039456ab171f1c7ed54f18c0e53c2ac4c45b1e81561e06a8146ab0b163c34455838dba08faac0cf8b05923e1aabfc2e5225555f6026823c85ef1c5c17b557ba47250baabcc84710a607d292ad25503f551564299454aaef1c5c15b5575813a02540155573859a412aab8c27b223155be1fd923d849242928f9c2970479451633294e728fd22be0ee88af247921260d386131091449e89391f3238a0b048a251f3858e0b3489a51478042067a893d1a323260b648934c5b8ffe316a83bd1f320ee451c1d99054a0ef0ec41d79076a3e747cc83883bb228155b630593908f931e0c3e4556b8db208faab4c04b033d22be4579381086551be33580d903f907fe377946e83eb07d431981feaacf014c01555658aa218bc3425563823a046c0155561817a03caaafc05100aa1732aaeccbd0e3e3092aadc8631202218433c810509b220ec31ac6350a9d511ea23885eaab3217caabc0d50cd6511aaaac6d50f39554630d866d269e55449a8555386a23e32aa8c053032d553e97d8264a5fb187497e554d8096013c2e654178e7e136428394170fd1552e48085e4aa130134a845549817a048a9b0d36126e5551e2f785ff09fd551627181170abd550e9f38436a94b529425d5541835248f40ee88b3261a080a006c0d100190ef69d1818308b60dcc1de484982f619944249396aa7f010c07955238a0e1542537c7f314dd505691e9523289d4b9e2be850709b24b9aa01c57d0a0e500ca0a55298cde54a2a9ec0d51ef54d0e0be860d03b24d0aa9dc373270a48f2a9cc5970d1d54de0d4952189b25482a9ac7f315112c0e0d381a5160554ce6af873b191954c63f98a72aa5f116c666537b8cea4deaa96c8eb0f8213baa95c6230b3e1a423e4c60b0f92170aa94c59d0d1d509630c8081284948f60d4923caa4f231448a55258d621caaa91d30d1165548608494d5a9aa080aa4ac373207d510633384b929294d0e0d493432475243e26c9440877b243c1de551f9a221fd46855519aa325484a8f919705c23edaa90c2c105ae0b547de551f85920b2c7e75519aa3244e47d182cf22495466a8c8fa105b644aaa8ec2c105b20b548d7551b85920b348eb5519858a0b0c7d3551782d606ea8cfd1db1fae0b3c8cf551580a2544e36e824497531fcc5d45511834a4d0c9ec550f8cce141c4ac8763282951060409440aa1b199c2e1550b8cc2170aa7ec57d264953ee33385252826170aa7cd4fd29f20e84a7d55098db20c3412255078d0219fc24d41c5834e0712a7ed0f929fa4382a82c4b9279d540e3c18a3eaa03004415c54ff81760c7c15354fd873a4272a7dc3b7211d53e686b83a5212553de17d81ca921f243c45554f58f062bda9c1c1a706e61eac9ea938307d53dc644188969e333dc478c81392001531ea6384f8a99b05eca6654f390b2230aa78c85d2979068620f807f0381066e0d08013033553be923944ea9db004405554eb8c4a4da2996c1a503b218340be86692802170c483891114ba216c9968202a633081498c85c2a9d3214c0fc54e7a96e2142006c0d5019e12ec472800ca9cb013407854e3818a00aaa70c34b0289537e2438b88a9bb1c4495554dba9623102a6ccc4729af1fe462054d5a866154aa69c6450d1153463be87a0a99f21849af81c2a99b0ff40e253b1883e4ec2a65c0c1057153264568844a98f012495154c5896a1972a61c6dd0f3553060848202a97f13640838552a97b198434254bb8bd61572a5cc34b02060512a5bca5d289d52d60818208a9674d6c3f854b18ffe310aa57c1dd040d52b60268244a9571b5438586bca89b0414a268550a953041410154a780fe4af2a52c8e510e5528e3a187410d79528625c818312c1527e0c18958a9231fc439994910aa55276015949b83c6046c106549983b20812a4bc4e50c0552562df94130a4d524e3339253282616faa48c90510ce081aa47c85114ba23eca29d453040552369d087570a49522e52e8206a9131b6c2665487817a03c2a42c1b103a9520e26d855ca90318e4292547f83b207e2a3ec507123151ee02784cea8f318040e85477809e51d636d84d2a8e713649f4547189a61b5c2a1546f80d60992a36c7c521d551ae42e8684a8d302840e654678f5e1fc2a32c0a103a9518e36f92a2a8c3029c930545f8c020752a2ec901125d516e0d681d4a8af515c2e15459a79e515e92e945592561a12a29c5e10a9d5146119802aa89f077491d544d8c76080aa25c70b0e554b1630d92c4a893019c14d544790a607daa22c66f24d94d869b093e4a887069c2059372a64b12e43339325279d51060d28105038650fe9af925aa87b1364082943d24b55006a0085c2a87b23ac279543b8c461a32a1cc6570a8950de47a8856a86b006c0cb54339202218a9d7c781275d50c629e804f09a550be02580f0a85b4c6c0e0542b8a161af2a14c6ab0f35242627a8385921216fa0dac1b50709) (q (ReplayFast.packedGroup 6 0x1d44753486b90562332327d2db110e232c234842b07de3a4a326c1b516fe377c604800704ce19f4340874f0dde3a0c12f864d07de3a4c2158d0518ce04245d341b5981208645bf800704ce0e4c33e864f0c9619fc1b0874b10e621ac63f8ed51cca08e417f80cb1e020a3c6ce806704ba098405486ad005606240da4c7f96fe37441c9800706c221cc63f8a2f865a387a510c737190521ae1c9800710e619f433f874b06c2099c10f8dd51b72376c14282831d1221ac196864d145e10ac5108ebc9bb71d647664db99b723b52439c67d0cfe1d2c1b082bf05d60bbc17688731bb33b547328db9850a3c02439c7010e431d4c73047018cfa19ec6ec8ed11b721c043668039045621cc43c87210a26146c2d18ec89bb319f433d82851b863bf401c87010d9a08ac43988790e42144c28d85a31de937566f28dd5050a37b2604cb7f1812001c33e867f0e9637641b08e411ba231fe33e867b147328e439b87f918fd37666f88dd91bea39fc1948e8e9bb33764197832b1bb537666ec832d1cd137c617582ef1b0e365e6cb87531cf5365e1978de504d637526c3ce7f1daa09ac7324c09800e3a5c73682791d452dfe003867d0d0204941b08b7e970301ac12e4b7f9c4638e41458e2a944f289c14782831cb9289e6cb82851b0d288e01b81f12b2128861f7886a9437019c130486b84ba019c6cb470580ce097201ec03d0e090bee33e867f10d60bec5ef4007800e57546f884aa800f001caea867d0d020d840928a1b1ba22e045bf4a1b8cfa19fc3a58681024a289c5108a1b144621ac0848df485f719f433f82fa90d71ce439b8bd485f71cec6044007abaa37c400380cd057e0e4c116835d0622380417d886b1bea1d846ef486b90d6388c19387711e01225e02d808890d75774ae4886b112e12749578e2285f7394c06282fb053157767328e4d0eba39724b5c96b0fd12e0633e8681020e040c5c055db983257663fc8c109c7b38e43a88e3c9b43111c6d055d5abaa19ec69695d50cfe10be3fc8d32885b10b421755d78ef21e1a604c739181157566f88e2f094238aaae9c5f90cfe17ec34083f70931573671e87631c71564641580da9ee31ff46084eaf80ce1bbc1304e8d8cfa1a040a78124800f001c6f8c47108e636826d6c8050ff635c26d0c67f0d02125a3fbc05d04a51b1e3fb88031ae1001e00386c68e0b3a3c18f8df48d8f2e4472042fb8cfa1a040328128844b1c14155403d8cfa1a041908325064e39a46ed806b017a04a2003c761000e0e4c01e86c710d221d411282ef05da371c17d8dad0e9e1d4c6e442fb85da19f433f82fb1b425734030832f2bad0bee176867d0cfe1a04062812502520d8402c84990e960f746e486e704a5089601e8393000e1b1c43488810cfa19fc3408b8b06c20494112874b1c81089615f822525b6368418387531be108966d783070ea63a3201ec0072ba60afc1c9867d0d0236cc74d822506263a0c01e886910ea22045c88eab25b6377c05e812900d60164736832b2bad08966d98007057e0bec1124e5980ce00aa112ce9b1d5e0e4c75386cd044a21bc46580c11d363964753874d0ea63aaa757c4a11d2d396621484689c031d3c14d46d18ea23a8a01ec20f0bee17e42fd85e9044e088c3688e9f007a3abc29c88191c011b1e15f82250d8e1b3477e83071b8522660a58124800f574c6d495d50cfe1a0400388990cfe1a04723c471092d2e2e33f868111332e2c4ab40079c9619f433f8681093a11cc003836106ba04943a58dd51cca0cb45bf8a20800f392c15f867d0cf61a047268313172239943828321000e04946ea80bb1ee204dcac88e58800f0c8438282bf0cfa1a0409580e31ee20d6c00380bb1132375434e812900d6391caebc6e704a12e4633e867f0e952e2e3268496947319f433f8681172232140828a38945f19f43408b8b18c2041451747238e461af2aead5d31b520bb472682fb2baa39823a7c67d0cfe1d3aaeac7671cb91d3e38b874eaba303143a6464d8c9e1934ae855d3845a574c3fc867b1821574e33f8c18a97b181ca5e55d1870611425bfc67d0d022dfc0828bd48e9f1bbc3a755cf919e21faae6c74b1b913dc67b8835aab971bbc93b55c98072088a729c67d0d020314035812887d30fa47668e970502394aae3c6f9068a10248e5515b8c5a1f422f1c3ab075e456a1f4c3e91d460a1472643e984fa0a2c72e43e787d2178c1f340af8c5218b405755c580e201ac2af55c38e220bbc96a55c18e161bbc2ac8748ab7f13dc9464f719ee20aaaadec0892b772394412507181720c74155439d873a41c41da9140873b0e7c1ce9056a7070ff49c155b98d22056c25555618c4e1a2a8a1c62703a10fd630087f10dde0fd4132507b8efa0e3282dd05b20f6452c1d191eea26b010c0a49560a0eb0ebc1cc9134a0b7416c83a83af2285416e1cb839920b534d62c08d34ab6f15ac2b88d369a6b15d42c28d34ab6b1c2c39355b3a10a457c1d79206ab6318b49b455af8b8649649ca54418c125102ad6c5d50bc21a1442e8204ab57188404d8191039d56a67e7913905ca475a956c7792559569e90391c90ece4812ad2d113221f43443b3910eaae30bcc02680f89e8b09248bc4f3d802a008c0784be38dee2f8a79ccf3d050209d41468f389e7b3cf4143826f1e893cf6ab88f3ca337466c8d691550582) (ReplayFast.packedGroup 6 0x469c16c91949ba30b0416691cc9b93216c0fe4d838cd2360a6cbc7b91b2d371e8e89029063e46a26dccfcd1fbe0b1c7dd4b8b9e723d6c89e826d22f1267635e8ae1171620143fc899d13fe277c50187af260627c46dc862d0c5225fc4f285851b8e121c4c84dc78cc212044ad89d29b7327c424089d30cfe1ebc2d880290966007c30193bb0f02121c4c88db90cc2181c6d089cd289e217c52e925d1252170c34281770b0a162c0e689e5014625e26dcc485037536a60ed895e933b2e2c40286bd15c226744ef4da78c3e17326d0c62d0b6212cc3d98d978362180a4cec7f9002e16c401484b313fe271c50189890f5e120433f8665071e274c22d81db1b42187c301899d02ee065c0fc81b1035a21444e694b71321267633f85b10f5e12cc0148481071e274c4c48da10c3e180c4e384b1003e17442e68647090e369c1fa817b090a25fc4e68d97138251a4ab7899c9b4326240ed89c708b6005c014819f13e2181c0c1903f1b423d026d3c485292a27326d0c39b2081367622d81db03f1365e258899112f226244e987a3139a0764332845b0b9a513c338885f13d6214c9e64d87a9e208126c1c18303b24c62622c2ef0e5530ee0be8c2e984708b41ae82a0983b18a43e84b918c5a4eea5c5c9fb0d792b863ff89fa93af275c25c89d8924f0304493450f88e208b41ea41138226143c2af4a57ab6a1c9c38687f0947313643358617097205f49e78959120e23eca014a2f8cda173221ac5c909a510ce21a863d0865257e3068ae08e9f0314390c7170571001e00387210e9d226608482068e9f19fc623867b29ad00f601e8e831d560cb46ef472185f637a43908e7b0e9e226474382d51c9522661618e568e9f3a6c72682c91d051c86723872105aa0b8c75347219c9a0b7473044d5809e1b5c26a45f78ff234422d1c075028d0bee17d8e1f0b460bec5c587210bee3742390c7211b4e0b3c7174721800e19f43408dd11c563a340928d8306c62f2c1478e388b47168c17d80070e422e445178e8f1dca0ca416782c905a239fc6e48e651e0e0a4471147018fe6323a320c9bf13821af22d1c2fb000e19fc33d85a318461fe460e45a38cfa17e433f85e91722168c1968e850fa23a243e38c3b0e7e31122d1ced50cfa17e434085e91e021f443e38c3b02122e1a24bc2b5056e004470d42fb8b460bec9428007092e3674498871105720064060825d08fa37b22d1c2fb0e9e4a1472984970436367400385a30e02030449d8e5d08fa28e46ec8bf68b47001c33e8681179630845c48c3d0212375217dc497000e19f433f86810b46190406295c325aa04a43508717001e090417d87011b0e3084623873f1879192e0838bbc8c83001c24b83690b46190424b80070c96226449884471d2e0f5244cc67d0cfe1d2c17d8d870e02365c61047019b7236f46d482e31b8d0bee33e867f0e962f2c6dc82fb1b91192eae6821b0db21c444af46419b42574a2d1c5a30bef19f434088988b4717e42f487d1092e1904060800705721acc35886a1043624ec22385f70bf617a49d6879b2a9a090474983d302aa01cc0c644978cfa17e434085e9092e0a446f883630fa2049433e867f0e961c0472044978cfe1a0452b849706c63a4c1b18a571c7a111c1e983d5053a19f4003867b1d2e3a8c2d185a51c69168e32585f70c8217a42d18543103213e271ec67d0cfe1d2c00389311c7a39022d1c67d0c9619ec32084f70a8a168a751c76f1c71295e14a8d8b06c63a4c52b83ef088e541a52bc00707a60f5452b8e978daa4a3a52bc5e90bf21f442fd81d514ae014c36d85c903321e6c01086b10571295e2f4867d0c9617dc33d86410a8a13fc2d18a571c693a4e10d893b088e3a4c1e94ded9bda30b2749c04b24d539ee06094f69cdb087410d845091b3084446c4e6980ce02a272ec25f0d520ae272bc2c11cad391e7708e9b05b2395a711c04d2b19386e35082409c03030415a4df5809a09026f8c67f0d024a1424b4499a5a2572224bc497093137b66d38e1705c238ba6f4cde91b6636f416a8da89bd337a472682db1cad37a616b82e11d35376e02382409b7336e417282e11dc1370e354872a9b73395c1738e609b17362c6cec67f0cf636b26c5c67f0cf631fe2178d2c98131fd45be4b7f8dde098a513c4072685255e0338262836b1c0c15540078cfe1a0400384731c8d001e0da8721068a001a390c67f0cf61b4664c87f91921125e2fc85fb07ee36845c541b58bf217ec0da8957171636841fb874f092e3a5c76a82ef0ea63b4224bc1b51716255c2fd85f91b420fdc3a7849705d60bd475586d11d4d125e24b81b51716255c2fd85f91b420fdc3a7800707d239941778720892f255c2fd85f9036a2e2c6d083f704361a0433f8497056210a41ee800704ce0afc1c9821f050a0fa41e982ef05da289c033804504c21ab40158efd1b863af40b286cd00720dec978822a92af06d44ab47fd9ae61ff46b74a398cfa19fc6368d330e7e3492380cdd11c360cbc38048738dde097a380c67f0cf6193e64c8c910fea3252326cceb19d21fd467741b5800e0e4c33e867f0cf62dfc0da8de91d360d843a58ee50c9a3a1c1968a388c9b19f433f874b1dca0afc17582ef05da1c0472b41b596fe12740038267057e0e4c60481b51bbe0fa474b864d1d563a8c1478d8b00ce09743278e8305ea)))) (q (q (ReplayFast.packedGroup 6 0x5d60c48174825305740b185950251015e315819100ad59c60ae816301fa15942a7566f84720c42b36ca5d264d37c612b8df0acd7166ca06566988c658fa278c4d90ace13c2b33c6f72c37141cb0d566580d6098a9cec1a927394ed60d4923b04924ed2b31c04b033159864828867040559662b884d902125962b2fc22d06be0c6a9b2c59126c959760d48202acb71ad439456598e765352b2bc71d1b720b4c16f91948f4b13643d25655834a492410156538b36130429f565180ca00aab27c62b0b361402b26c56119c1592e0d281a91599592606a84b912c1591e5bb8b6709722db2b04ccfd2c1234020f3ca6b14b612e4531417583ce05d2a38d4710a7d59161a48359146d18be31781faac8702740c781ccac8349346a5563f8cd603640fd563d9906041451b5459a8b2081ab1dc34702891e66352802a89931e6426485d2ac7314242c88542ac6f0d5458a55f985621142aa6c0d303f54a5625c95f928e5131eaa680f280af131c94a954d2abe015aa39c56728e558d6260861d2586024c27d4bf98df21bdc5fc540d81da058a931c66f0b1e498ca0656338b3e1cc2b18c4c91cad58be2308b54a917522c46852dd8b9a4b749a8560d896e5832a47c1050a0e523c0fd48d790b6241240dc81b11ad2abe2028411083a2abab16c405083a2b32b15c783197d589e20d841117cd57e6afc9626ac5320e448856178a0e585ab13c60b0cce16fa910d221099b1b5c266562584923242b11c10929214ee62be93b891f3160c06b88f92c0d588638f8f98ac0b188cb02561f8ada494ab0ed5f90b7d586e26c9322ac3301d4b0856178ada153ab0ac5f30fe1584e38f8a2aac23188c26d859309f54b0e25992c291f3050c41c88f8993b105c2058c9cac1f20c40a1560d82ee28baa1fc4d9287d531e2c984db0c46531c994560b820620dc74756098972341ab03c58301ae1c7c2925459a462050a2edc6790a0e04142b694590406176c48b885eac0b164c34456038b2e1cc2b00c507011d2f661a4835517b13a5e1ed86d51d2d21f6409887cabff15ac084947eabfb15ac0848203286651faafdc0a50a0157e6480890c8f3b1a9c35c879cabef0134a7e55f5a4020ed48a8439d873a45248f683a320f157ce13284e10dde158aaf8d2fb04c556de34f95b6abdf1ab435b87bb01d138be35b86b3096a38ba70dc6ad09661acc25a8e1aabdb0a5cac655eb80ca047aaf4c05528c5552e97384d92a952b5625c8ad4923b20ec48e55e7882e102c65355e580a2090aaf1c3c908a10fb645683ecaa1b4974a86559dab3a0f52af0c0bd023d577e0b7838eabbb097412f806f25f5575638f835101ae3f4aa92c6a32a49149e10b821b0621148e291862f0a4d2f8e37c8be2aba7040c1a58142ab9b1b6412155b78d521c9a26fc4df013213faad3c6a10d621e72ad0c1050a9d567e03280a8ab0b561487555918d421ac43cd558d8dba0bfc6fa5585a09606fc79a557187de0e42ab7c34d23c50fce0d294a887e30fcc1f88602aa770c1c39645e98bd21972a8dc77d29ad545626f8500aa0b1b6412254fd8dba090aa77cc1129de40ca753c67d09b63a9aa7bc25700555126a2482a0a9e353d455d5449a89202aa8ded1bd236d5386081833d0285044e26d8112a9af1b743ce5405a6a21874a0254cd842e0f4aa5ac103040d52561528438a9030d541ac8a24a8ff1ceca915479801e004408f53298c46164c99454598a0e041410194330a9d515e3189480a7ef030401553dba27e3bf48ce53cd996a1e0c69453b19df61d74782501ba05e4034164901aa37b469c3e291bca64b0aec350824481d312cc2d8860281c7038c074802aa63318840c593f682eb0e1c0ba4fd79fae16f47bf4175835605d2978c5ed28f14b6e0d78072a55f087410c83f69cff06c473f81d4a3a347448ed85bd20d537c626f80729bcb028c6f843859bca378c301408f8b56199c48b408d870a13ba000c08d0002023a956c57d0dee3f32947c1b128c949a61ed83d30efa0e424c7c98f132200aa933c1af012e073a931c5eb0d1148162cb86890bd617bc2af8659041947de3339504a3e749a4ad348af86e622ba8f0c1dd2a75463633593cca0e3069ca6650338c324ec2814c60929f93f36304932492b318244ac4c458e2231127a0c2c520e13ce62ba95b69e0f0e6c9564f018cc2515a2f1c3b30bc53bf6160951a9deb06a4a5a45ad8cca51fa0b4c5ad02d13a2633f8e88886b1b6c21a4ee58cde56121fac06f07e93b8606095709dab011c8f94ed18c4a4eea113c20f044d24ee10d893a9d9b0bbc498492580762492764c6070cc25162517c61b145d3af61e895149d571bb43a44ea78b5e498a751c50724cd3a5e1ed83d30efa1e6a749c1e504193a3e04094e09d1b06b40ea933127113a262d884b30c5a1ebc3014e85a3fa3f6c28e91f69cff17b41fb4e6593421c7c4f54e61820a40ca72ec4b1096a4f6a72bc61b0cda4d3a729c4b10966188c2cf84f89c9b0d84725c4730955391e337868c9c831ebc8ad4e3d8e6e535271cd20523c209c48c64e3589621adc35286210b9a4d3c0c9879c9c5f1f9432e4e1fa0ee41f41cb905e9c371d1c2b14b8b852e0902491cf391716248c890827f1e9537c625884b30c5613fa6f6d54724bd37a6ad0959e9bbf0d842554dd9843e55fc1719598889b113432e4dd59ba2) (ReplayFast.packedGroup 6 0x1a424a8c5bd258225443c64d2f82b203da363c8a70fa61e1a2ffc5ff0d8e1ffc3f98d2eae231c0c15656b183b24ed2b47cc951922200c636566bacd65a263af8769222559ae8848753220d58ce1a98c00ac1f03c4accc0bf041955fe00c80110159551e3ff96b094df29bc3fa8a728153006400880a8a8a755fcacc82e705a23e820c3c167030d50de3bc837ea85b0064130542787be5c2a0e2c40303894dd630b9374a6331e9c41d52c3922e259c3f441fda9e607f2902c0652a9137960d681d51d1a37260a88c5b83c2083259cd041269a43524ccc1052c16583a4cbd42d23ed265647d8a5d03b25a3a4c6c597240904560d781150419015e051862b0ce2130497e859b00ae13ec0c592c301ca509a40ac1670b7a1de40c388150f1506160b3818481eb009400b80f487930f2491b49818c5218942d347fd8036008409145ff8ffa34c21c4c00f0036067c93341719b9224420b1c389269a05c40e7412986c2028c92f81ab0bfe06bc6f280e328a607340b18129002239340cf49238ffe30522ffc16301460d84b3586a7002a4a8c0518dec82c7028c1b08163053258cc2ff89228533085c10c82989247085c10c8923132d17fe051945302c6028c1b0966b042e086410e862b24be073414c85ff02ee064caa38501124620642b28995131a26644c0968928a9058eb1981630d661adc35686a51339058e051931902c6038c0d7938a966f19ac6aa4b258a4a50dc0fe40c5818a0af20b1c0a306c2058c2ca859f0aca057407e966b24be0734a2981a3036205dc0c9970f0956114cb88971518b65c4c5aa81dd2a822c9459b95fd16715c4e0ec945519223584afe8d54a8ab184433294550b59316e62d8ce1169a5c4c66e5715992a358c5bd8d572e270764afe5711978a1ffc5e1570f88de12aa609cc13181e1fe460b4c13ae1e1fcc609570f8fea3062b86c2a10536019c132570b90ea213c3fb869706fd56ee36284eb000256ec25d5709854e4a5c1274799842e1e6412157078ffe3312198c42b06615c1606282b4ae0716d42d7819eae033b2c3e18f02adff1df41c54161835a4cc4106816103c24e22b2ec1dd2cb95bf61e895e4adf71b1446c84bb11ba21daad4c1391e593e9e00881228bc356a47d344f38bb2178427945cf8c42173ab7cc37307f645eab7bc3fb04920dcc8bd56f58b163c02992c249066d0aee1df82f1088a0aec1c7802126495bce01b81f101b50946030832304a15bc689b914d04ea446a82bd057074e4542ad4d6f12b520b5416b8fe8ab535bc47e982e12b515bc617182e505b23f3a7d3d6f11f4e3e8c17395a89f4f0b747d356f1a27e3eb416d9156a92f4beca4b4aaf893a2abc56556ef8e320adab76c17b185d514e0d6925ea74323ec52e94528aa3141c2b681070aa24f0c9d056eb82da065a9f5c5af2dd53a9e9f58ea72dd716cc3d1540f835a503a747c5891d1d4ca60539328a73b1ea4204939cadd3122c3dc82bd0e321fc2902c119240a1914324855f0bfe08329bbd3770fd15236283856d020a19ac06a81d90406598442f886311e220dca4656e78fbe1fc215dc0130022111417882bb0d620e3ab72c02f0d821474b71c4eb09755b861c4838b00361aac13256dfa0f241f41db9056adbb060c2328f80ab13076cac4411182220784746471b8e360ae2b6dc17d2a21530ea6183d6adb303dc9b852af83621ecc95756d787f2129ab05c8fb14ba5132ab2c8632aca24042ea8552a5271e4c949550bac16218a949c61f252551fe2b5947ea57f181ca8551f78c1247da933c62b24cd03ee1f7844701f64afc15e540389b2500a44ec03b113938f60d48e3cab5f19a4ad7550f8ae2543aaadc5732ab5505e2b39416a93f1824a4f49098c1224229a2c60d2689528630494a0a8031834a004a398ad628e22efc5df0fd15b561e396d38efa1e8a9dec5eb27795b4608281031901598608296610aa15b3e3ef9466ad9b0d1c0818336911f040c1a18249111e218a26ec4dd09f15b2e4028d28ad9320146924633821218cab63c17f1e015b163fc8d4aad87103c1fe8cd2ad834bf46a356bf8dba1e8a7d3c2df1f4d5af63d887d0ad77014412256b98daa1e8ab5bc5b50b660e32b5ac7f919952576203895cad671fe457f56b18ff22bf2b57c7f91ac95ab63fc8d72ad5715d4084873b2aca082268ac5851a295aa62c8815e839301fc0e453538c3e4d4a95ec0852579072620381c8a81323ec52e81050412081c2f09408993b327455883ff15815a9e37587ba8227165408954c58b625312b52d2fd15d5530ea6183d2ac5758ac6ae56a38b0a162c52756a18a8a150428485a4a99b0874a66569f8a121582b4ecce30f06329a9c9c07503a5173633e93928997132c2e6569b821229a2b4cc34b02061ce419a5697819a574ab4ac5350a5a1572b49c8dd126d5136082944d0bc2154ab48c1031d1d51760ee94b48c671fc43999565040e18cc31d868528ba1542b47c50728a70414a29556590c6297448089292ac934562ba8d14ad1b13640bb8958ad171194a37568988a653e2b43c05309f5517e2f6945ead0b05f42e153cb834a4f2ab38c0cd2ce14f2e20b93caad071174b1f56818b0a1604689567f8dae4a8ab3ec2cd216d59ee01986cd045159e60b7967780a2067a21ac053086959d62b28730ace712e45a34ad580a208f2569cad515a5)) (q (ReplayFast.packedGroup 6 0x1de494352a1837a066c0cb85b702ca05bc8598779254250dab21c2cd05ca3e2c027803300ea0b6485886cd0e3a0afcbbc903b2dca445411488711046590c04351158726497c88a83b12169497e02785c9086a067c0cd81ab24bd5de616682e51f160b6485886cd2ef20e4c87f5779809e00cc15f977904515e4e14190b4aef321c44119643010e5b96095804f01ee521c2988fff026a42eab21c05b1ffe4bae05e92eaa1ff087c41081bf075e05dc03a81cd1575437ebce90949043424416690b4900f0afcac18ebd0dba544ca568267005a015402388212ef25e641489643217e412c87f9793221a56148578213017212bc372805d0116207c43a88070fee059c1ee929921bd590e169903b217242f485a909f09d65b940df805d11ca2094045482184ce3decb218f991f2a3c3414886cb1f2e3e247c884eb00ba06fc045882111ba1c7c25d578baf163e4c7c582d11f315e7e845909b05a2424a88ad0c1059a4452bced0ff059a42e2ab9d57320755e6e85e82cd221959f6bcd82e32cf95e6e85f82c921e9249681d90b3216a16f401d880912495e6679a82d31e492e2e0238b8aaf2f5e5c84582e1216d5e5e16782cb212551b635887a28d7f0afc75e853707961afc36c946cab9f573c37e4a07940e035c06c8a04940f281c0698a82a8db0afc017805128da08f413382912d260b4c88690ff2f2642bc372805d0dfa24dc49c88dd104612ec06b8088ad2742fc85e90b9213e5b9427586e52d255e56254847aaf1f569c3975785af0a034c06b8b6aaf0f5e1cbc78a62af27443427590feaf1f036450b578781a6035c5b6546d857e5e1ca36978f2f221f1486082cf21f15e4685e82cf21e55e3e85a82cf21c551b629b86d928d95e1e169978721815e363e290b4a8db4454a36910caf175e2c85f82cf21e95e2e17382d3216d5e26bc490ed0f8e4442bc4c7c30f8243a2bc3d0b50f8a42f2bc2ca6101b22852bc1d7831f160b047c3578385ae0b14845577daefa5e0615f872caeff0afc07b577d857e5de407b9642aef70f34a895779aef20b7c16990b0aef342fc16290ceac873e347cc82c71f154e860509244869f04140ec80d3069e050c317c83110664e84429862ea93b06b4b21975103aa07442d0809503125272a69c6230b26534ca41463d8c7a1fa29ebc62927ad5daebb591f6906b100c9a144f38cd205f422b8c2e84131624a5c8103106220d452e88eb09e60822b38c4d90a0e59c4929577789b215cc2a957758ca6519abb9c7d919595dc674a8e9107be39aa77fc7570ece3bfabb7c17d279d5db630f93baaed7241c47d9472ad0b19a4b4254fb8c7653ea98fc17b263e07d2ad7c17d0c1a56babb4c79726a55d9e334817d03ed5d963d792d6ac3f4ea40fa53518cd60354b0f418d831a4d42bb1ca5d29315d863168110aebf4bc48ad575d8f2e173abadc183257d37260d693311b924e22a47c1d901aa15b4a475759932a2142babc17f2a2158d631493e0898b06ac99d40eb81d61964324859b25fa594c02b816d2dd60394b1a818c81d71964324859b098a03ac29f57558a12163426d853f029213eaba9c5590e955bf636e96fcadc71b14b71442587361092ba8c0a724bd5d3e1a19324ae9b0d1439d8336ae9706ac0c4933aae931ffc6985747825a070aba2d74117315d0e1a58c6cae832f143c18bbeae7f3e340968f26ae7b1ac41c8573ba4fe037a6cbc67f1b2d01a60d78068ae6f5cdc846573985a64492972c69f25c95cde85882cb1f19540e538950314d54f369e68d309d57180c38a8eaaae6b1ecc981573389b219d430b85ab02fa19a4a0081c30f02211448987a70f9d5cc642d8914a51f189c947572f89165cb6b7795770fe11d56b968755241e1d44908572da42648643b2921ca2af052c1064efda2ae547477e9196a2af44e48ab82c722555cae30681a503b2060cb769511075a360aa08c1ad03aa3a340a79410a49301fc30692490165078e0f1820cadbf004c1c855f588fe120c1c8521b8f8e486a4a4d6df129257d290dc7c324355ca60b7923708fa0e3a484c57f09722422a6ac4d90ae60414a6a566d8bb259b442853b78cd24eda45ac62d0f5e06b4340937d0c86191c324860328ce01b41064425884a22d4a1b572780621b0c27585bd097a5a4eb4986fca4470bf476a515da446457c365915ca4471b4c36692229d2706b47495725a6664fe4022819eae471a7c3d187cea7cf02cc9f3949583b61174a4a5721a83e1af2b8fc31707960c52038c07104c15c7631293e0ae3706bc04b925eae33204c444486587f2219491d50038bea179c0e948d982fe0ff44cb40e781ce03bc01542afa1c60abc86282c305ba0b6c46c42af855e424417182c905c2236687590b51cf63e42157c2af11b23e4416782e7216a537487548d9809a5c6c120829106c64294a43926b20060ca485a42af88ba1194b8e904103e23e44026971b04820a4414b8363214a3cac87480f724d603c446c90b5016a21dc168888311ba43ac15797190dfe4bb4876571d80a23af4876971b048a09041e28291052e43548528f2b21d21de446c86c310ee247c3e08786ae371a8436c90eb05a20b9c85a94cb1f215c662898539254e4392b8bd717208643e41d990e2ae2f5c5c82083ad209d5c5e1d583b921d925463678950ae2b145c27484ba8553220415457138c4e) (q (ReplayFast.packedGroup 6 0x56fcbbe90cd09ce16dc793812b0f8a1e240df80011046254a043c055057e1b7c12283bf24f6099cbbd853705a62e2c14880870782061c7868f911f2e3e747bd8f8f01163e221e0d10521ce436c8858f31208e42ac045c3df0f8a06fc0b38424810f0afc93d82910dbe2e2c02a8245077e0e4c13385370eca412486e8f3321d242b40df803109da017440f80870b12022a0c3c1590a6203da0b2c763006642640c380350ec605b4365800505a60b1c15f90cd1f2e43a4026977b22220f0429b83cb0d464a741338291215a1b0486e839b07be140c0cd9359032e16dc2898165097e5c2c46d4503a15a43a486e83df22220e6c03a84b71bda39fc64f84e9220a056407b80f10a660084281819e8d8310f4aef43c1857e0134bbd911121d200d403a84b7209207340df83b30b7a1b0486e83bf2f120f02360c6cb1029061e3b1816d000a0b4c16386c11e660afc02390cd1f2e43a4bbd922302aa44441e583bf2092061c86e46c180661d8c84c45cf8ed2425a28bc0f701e214cc010819f032e140e310934e87832ae44218ab4830f16f401f86cb057e202488a84be82db0014168876321e5001685a818721721b2c0b684e70066422c38e82bf07821b0486080050b9e08f4028804720763c946f690bd07660a3c0df8a94800b1c74019908b02da139c0c390b90d960f0436090c1057e5e2c85b804d05ba0eb4120823d217a42c434f87c50d9a40ec1e290b30ef21e1c4a5895310ea213c4718503213e145c25d8005006a50dc79283dd12ad145e38e818721720afcbc590b705ba42c428985171a5e42ea366d0bd007e2042360c2bf100e1b742e78241009a5e2a1e0c187217205b4273803321161c7415f8267078242dc16e90b1052e0a44792909f006a017436088071d7a0f1c1c990de8d8300cc84583c1216e0b7485890bd0522427c372818721720a5c792816d04ce430499f83ad123e1f1466343c184ce061c85c86cb02da139c019908b0e3a0afc2e78821100e488c14890c1217a3c9484f87c50dca5a4c37e97271f1624dc81d804d07811afe01f92c08b9f24941e5803f2075061e019908b057e1b7c0c38f25171620820c3d0b50066422c02a82bf0dbe09141c9927b04ce05b4273818721823af4bbd83c7207642dc8598031037e0b740b390b10522427c02e8ab2830f00cc84582bf24f6061c84f82911041061e364803321160afc93d826702da139c02e8187207600c40df808b104a233c85e87c5259113b60b39426830f1b24019908b057e49ec13380550dbe09140b684e7078a42cc1ef90bd0f8a1b94ae793fe82db00cc845871d057e05b479288211ffe099c14890bd213e42d436086e50d7e42e436f805509a609142db8393030e43043e284ed078a42cc1ef878d0fee21d44a544ed80aa0afc36f8245030e43043e284d3251a19c42e7903b26a606fc57484ed217614c4bc583bf2166059c36641878726015436f84d30b6e10d41e3903b216600c40df8167030e509c41e46bf904200cc8458fff217a0a4484f86e502da3c9402e90b504ce0afc01a84eb0d7e0e4c48f90c11d7a0f1c86fd03b216606fc0b38ab38116509c40f491f872613ac36087c52e4e1bf481d8937078a247caeb90b28d7f1c74019908b02da20847ff8267217a1b04148909f0dca1afc85b8f2509d642d440390c1075a1f143e58cb88d7f3c942758035096e42d415f8925100e430455987c500a21afc37e8f8b126e0f0646e83c0924b0f2c1e6903b218224949604fffa17a05b4792803321160afc93d90b909d642d41478bfc956740ec79290b5039a06fc1d98ab2924b0f3486085bd1249204693d90b90d960134ac6823d21820e4c2de92c111c22044bc6878c924b0efc859880921692086858876721790f0601a84eb097a5b8c2db8513033e008497a416da17a05b43b390b082db00cc84582bf217a1b04023871d1daa2e2c14b86dd0dbe430485c816d2f163e2c1df83cb124905b60aa90fe80670b6416690b105ca3e2c0198f2502aa1c7415f83c100825e7407b853102da42ea366c3df08490f061e08393043e208416680331e4a0b947c582d921621b3438e967d057e437c434887110ea238cbcd82851ffe139c16680331e4a1b3438e871f0eca12ec85d84f72f393ffe0aa804324be3ffc96fc0ab254300640784fff852a427c0aa804301e202fc05e8fff00c24ffc1ee83df216610f425492df041a1242943c3dd0721497e0aa804321ff55fc07850df84520a1485e43c185b20b34858871d2cfa0afcbca416d8eca5e6a019c2cd05ca3e2c16c90b10d9a1c7410f82bf00ea00cc0b690df10420a0c92f90ff2076012c94390bb2e2a13a447183c110e203dc0788229004214341d8819f0a7a171c86052878096056407b80f10a2614cc010819f032e16dc31084bf03aa4d3c47181b110e241ec11483972165497e10f882105061c740b690df00660b341728f8b05b242c436683932cf621c447197152176056492f96e32179497e15f91158a2603da1e0c12b029605647ff90bb00b656f4b8a416d8e3a0b34bc9964302da55cc0df90b482db0afc38e967d05b20b341728f8b2f26590c027803300ea42c4366821f222a08a4434886f102220840b690c1079e497a0b6c84f037a4a841e090b30ef24a1c2db8199004205940b6816b01e250dc1c0915707ba10a42548490a50f) (ReplayFast.packedGroup 6 0x139c3408487090606b431386cd131a0754048856f0d5e1ae44da84e524de4cac3dd46cd936e4cacaf7456f835a189c0ea8dc92e25084610886e70ab5078662181ad26624e2c0f089af135a490c2438c3f136611fc2418b290ade315c6308c7d16561b344d88c4c965326b44d7847f0906315462f8c6f16521b3462589b1aec21fd461e49ad935a15bc4d841e18aca06b42438119041a19640f0855f0ac217ac25984e11d1a1ad43a34c43992230fe2b29712936731dc642856f192526be4d7856f136530f6639856f190105866f2941102c130de0d693a098632404a394c2baa163bd2614c4d9293d309613591ca8aab15543a54c21834e0dcc99c4bc9832617425c4c1932ed12c8e05392448a4b23bc2924a2b80964d5c0cc49a181ee3e52278c0810c2a0694a1e87c71791109627880752ce10fd621287f307ea311a212cb89084a310a4cfc9630fd115263d59416884b422486d84250c4a1a3432484830cde502c2b28b23211230dc4cf89a118521eac2a48de5035a11fc515820d03aa30ac06a80fd00ea1f64610834b0e722a960a087e912c620c22a4c4250c4a1a349628c3f0cde30dca05856516462a942a48c3d0b2e164c5158c3118420d2c8544549884a1894346866f186e4b14591908907ea152439b90dd0b3e28ac07b80d50e963e6a5c4cc43184a2e22873c781292530966128c37288a109231bd55b107618dca544c25884a3094591866b145649b4336940b2a56165c8448c3f186230f425c86090f964b9c3c0961ca1bb2a9461f8c31147230f284bc40f02fe4eca612cb23212e06940ec8c2510be5262612c0d50a26214c8c693952ece114c0bb817b084a30fc612866d0f2e501284bd09721ba2a9421285930aca5d7c0bb8b23187a0764bac9394a1bb502c21250db8ff630b284bcc310256144c07b8b2301aa2a942898425258a437c7ca84b9187d140e30b936687eb1f9c84483f50a0630b21fac7e721120fd46214bc9820a06942c4943f26e90fd61fa8a2b084a425c6108bc9249a30dc59180f701aa3e425e4c48717120fd45158103212e30c430a8bc9154a0204b2a81d916452f266188425212e4df4962866f187e30dc25c90da87eb1094a94952b258a30dc6188c3f0972437455284252a5254ac96290df26fa191c31390970fce42249018bc906c60284a3283f5053d437e029942303994376212952b18624b1461f9529186e121c5c4909721b22c8a86dd0e529125e2286cc1a5268930ee0d281031876080a869c5ed0fe1425e84b87e72112310a84bcc2121a610942438b89090a30a42058aa50c4e5c4c5918ee50aca165c84b50d3884a30842438b89187a12042428c2b185207740d4840b2bfa2a9461b90cb8cde4df2864c5972e2542eeaaf9512a16719a492b50b18c4e3b92856c8090942145a855d29f292d023630484b90ace13640464477891a11da854c17d010247dcb149586a13f04acb6c5097986e28ac84ac1d90206252a845c1d912bd4226623971d084941168a08269237d3ffe0ec85ad260e08127c5c4a923893cce3d587d927aa22f645e87e89e634d348df477dae320aaa1e4c77d07913cbe856828521113a3e1e695829cff39fc8e4918304d2452a73fce7f227609c488f4e7f84d609f48bb4425884a53626f6d347038525760d3895c90930ff44244d2f9e561c148524c9fa1aa4de48714c41817a48d261dd2311d1d0ef63c183ff07792ce6051938b2e3607340d59566919f0dcc0bf83fd167110966208425119e537c61d94b10b0a58d46184c3b890230aca5e892914ba513c2428c28884b10946168485084a30b4a6f8c29164630fc61d8c25193e1204616847b07f211848714c9f984a30a45918c2b08f2116ca0a83731886435c3d793010f1e0e2a61dcc3f260a536a574c3fd21a92ae633281d928d648ea55ac40315292acea9688fe952b069c4cbd32f268e4dca4a9c0352dc5252e1a580d528b124963cb81968377007c01481bb01d1247e30f87d09213020426c81070ae605149e1855291b346141409172919f109461648b387f60dcc40a917a90b3080c49488438bb21a12410c37307f647ba40fc59b0a85206e8ba901f0652465a40ac67f10e65dd4aee44cfa2d645d4215917080a7014c267481182fe265a404c1d90c1a5b6a403c6130393069c0e447f7a70a0f9a3e4c8b3261a59723c6c025005207aca6246c18f521b02366d3d503b6116c4618859276d1b26042817d1f991b060c186c08d8f199c48446c18cd21f22331d48b094d173e0ee96548a2f19a461d45039002310a276c66b291d12fe04097328887020446c4425900a31021e0c1d92a210d9639f976a830f175c9c3416d9036129a0b2c6630d09022e39f8550810f0e6ca1b40338882110c96740058e164bb2000c033000a0b4c0008f8702ca4254163908d057e061c2e7400182ca001416982c7057e05b400090c91f2a4394026977b220643f43e2808721f60564045904507820efc86c84a902ce1de41d986c906ca1b1c1bf436587be42a414883648783439415f804d2ef6440c0ac808b208a0ecc87e87c524463cbc0e681bf0f962ae2045c04d2ef60f2c28b40878eca43f2000c16d000a0b4c16382bf0dbe015429b82452ef60efc0438f8d218a434c81e90c30d921de400090cb0eca4332000c055057e1b7c122839324f6099c298928d28c6))))) (q (q (q (ReplayFast.packedGroup 6 0x26424bac99700f225d44e98bcf13c1274e4ba80790902280a4bac9b313a619bc5e9897513fe1684a054bd393662f4c4e9866f0fce27b435986ad0d4a1d143938737222639941b0910e92eb26cca9589b313a61a94359866f0e4e1f9c3568745179227b400b8025003e048407987370962401c88991011f36041428e897497a7265c4ef49d3936649b44ff407980f2274a4cbc07913a6265c5e7c9ff0d661ab43d787492dcd2f360ec820692d71eac4b5923e97932f2403c8997091a274a5e4c07913a611fc4ef4b2b82ee4e4a517c17d1e3927f63388da6838b05f40e24859834a0764a6045778cca07642bb81052aca582c42c49e78352361a03cc07913ce27fa4f9c66524ad279e03c8ae10d6e1a94962879b2f11278e0d29248939f06b49c549c18c56365a4dcca2f1d7a395a4dac1dd2cb1262e040898b0c5227524c5c4b1096601d404084ff13a925be0ed866527ca034c22e92548efb25fc04089e48e6b1e5c2e540e9820a1f642bc80e887e707741f943a5937241dc1cd83a520ad177e811902707be40522edc3f50aa73764a2944ada8d652621a7c3af21a905960b289fa80f301e44d941658cca262203cc07926fa19bc4f5862500f25c4c9be864902ca19ec6d089ed0cea141c1a78e41138226240ed808f10be2644a2789cc869f4b144f84165804a007c0d6945b041a05440914079924a27c41a780170052009400f898f13da01e44ef81651312189424389c1136a141c33a81db011e259c50189cd0e6e1eac3f4434f80f227b40b289df12fe154c33d84ad04020d3a256c0250052080421481eb03ba16c44e08e2f0cbe12b44bc4553924a0804a95834f138225fc2a985da869f189433d834e8bb7262c4f98a3913cd154e28381dd0cea02cc42f8863011e240497389e2895b06942ed434f8f5e12140dd4165a88a27aa074c86712da218c48087370bbe154a03cc0e912fe01e44d9867b1b42273203cc9ed01d205944c889b312fe273c0d486250cf6077421484ad12de26244f58457247e5584337924d25fe217c43189790f1a27942b29381106e04141ac834f0faa535421c843728b2051439d873506f202e406880790ef9273e4e7937d2e26167c4cb89890c8e279491f946710c61ccc61849cf83522624a46897893831f64501416581d225fc0b289978ff6280a4c8c01f004a005c014898e82cb06b474440e98d6e1aec35286b30d5a0594074899c8ad30dcc83940e9837a249407489f10c4a26d44cb40e98d06068c0d380e90f5e1fec4e04165837a26440b28925131213cc4f841658166297449481a513da27ec309816513d6262422b84f30cca3ffc4f896ed02ee5da44e341658ad205924e0c9fd139e06dc4e04997939a26242018996924b12c400b8029145e249472b4b2983b24d249d949c18f6603a24dfc61f0f2e17424dec66d1c6926ee3108bc8937341dc70f839907464542074c67b0c4a03a24dbd67d2f3d26d63d98681036e03a24d9c6b70d761a9435986ad133926c60ec9559293126be22e954c935b11cc1fa49ab844244da4d4c2fd1d1d2696237872c93473f843e38ff89327264c3e087c32396453416b8fdc9327264c4d187c722a20b5c7f049a3a2ce0b5c7fc4993a3ce1f1c8e7496380a20f2c11e49618dba5b5247ac2eb1715239e3818f409043014412047f5890e1fd464c481788b64dbc0c193a48feb1fe40b08c908e035e447cb4161890e05843f98c9882c30584380866f249a49b463947018e021fd49628c888feb4cac6454701890e1c040b08c99090616ac62e87ab192a1f6433b926d28162cc432f8c7518f6164c0ed8c830e6e141c96147bb923214920b0c48702c232623ccc58f0d1d058638087d90f32058424187f318ba1eac51b8c950b1249b43128b310cde31ec25c842501aa1eec5568907121a06b499d896311ea07540bb87e90a4601d43a88fcc8f772ab40d68c9524da4cec337817723ee31ea3ccd2c519151c0623f8c668d9b04bc78645e5833e003c7d3456f91ea1482212c1db0c2e12e406a817d12c10f960c9938e83c319d41f24161890e32640f0816119210f962b384d90b56199c25c88171226179447888e7120210920b0c67702c2120c4c692c52a5654a462e8c83191631d463d81a70f5616ac306866709b212e440b925d2ede2cc20b0c16115590f8e9df93ac82c305840f0c7f9090e32620b0c48703c2324c0f081610e0107864df8161035a120c24386810c4e57bc2b74161937e05844e0976082c31b342db81ad08fe120c24389bf0f3230dc316933b271607840ea934d01361c143dd87f51bca0584a08811907c60f945e743e387c62f341f2ce7f29fa1f2a1f1c5ab06e620848bf8eb923de2f4c5ea8b0917be0f941f1860909b2549c9ea47f58052067a3ddc1ad03aa1c1462989ab18922f446f2941107f647248c182751c711e6623f8c67090631744df84870f32325c3fc89bd0ade323a3cccc510d9a0ef459846cd8d9a121c3cc8c8d0f7618b43fa8c888f771e644da89b708fe318c2418c5903c206b4a3281d1022237945eb934d1042313a3ccc1e1035a4cc423f84830d0216bcad5862128ca07440ea95dd0326062c9a680910f32270492189a51352264c4d188212df20dcc1fd815b20891b3636687bb258a54ac63747bb8d9a06b49c58c708d9b06b499886cd137226ec9218c868d9b) (ReplayFast.packedGroup 6 0x179c10b90270012227c04383d71dc61b7437786bd04ae1c2c0e98e57062e2a82043ce29204e002444f83930bea179c1e68087036a1bbc12b81d303fd095e1498a1a83ff0e4c44f83cd036a07fc1ee82c504ae098c20e81bf1bf1107609782c50172367c6bf8779006e059c1bf88a5114e213c451882b0fa6225444392bb06b60aac0be841d0d261e22131c28b0512365212bcaa108e6129455441ff858a0a8c06685f50bce098c03381d30be6179c439822d0f9e2a8460d840b183d06d609782c5017216bc7088f0b006e1de40da82ab110a22244a7882b01ba144caf48eef0d9e16f43c541b58e063f5c78240879c52409c004889f11ce0f341b882c50172084c6e68df31bee00dc0b386ef03fe0f7404388a3110e203c0da82ab04ae1bfc7d6489f842e0dc416280b90546084c06686550ca216c42da831f03fe0f7444f83cd11ce032c6e68df31bee00dc0b386ef010e228c407823329ed203e6e685f50bce098450d805903a635f44078289037e25ea473ce3f058a3d5cae5489f842e16cc2d883d71dc61b7437786bd0e16220e76e87671dbd07fe44181ff1c7d220e6f98f5710e500260048877863a3862004ce2906e217cc2fa83f7204e0e4c7f0827107be227c6139057114650dc0048167049a383c43b888311cd415e43d8887208a1a547a04c27913e0f7c16282a3067203341c98c27079a0c5c60d4c2787be384c784816711ce2214450869d06fe1a5c822489f87be085c1b882c5072616cc2d886d9184e415c38586bd0dc6411443b889f11063d0434c837f02ce381c1e68e12a0af3b8c1e68f0a984f1e041eb830b0f0217cc2f387cf184e1f14b804fe1858a39cc7f087671ced411613883df049d409e3ae8e36a0471d9c76750158ca65852803c2751cb5098e10c86550ca216c42da86ef03fe098c06594509fc339e47ebc30b07e93eb62d985b104321bbc13086bd046a0f6436a8e5e9f4f1bbc35e4e81807209f41114c339ce63a041e68e449547033432184b70ca215142d785bd154630cc0df851d1d9d3ae60668643096e19442a285af1b323ae46bf4b2d858a0fd2413c5bd1c3a02e42d781f1165a5bcc41388811f4d2cb658a834316593e9e71f8225864208923d0c5b30b5e17cc2f386dd079a1e827afc6dd0f431f443d0438f8b6616d421e838e9eb70f7c6664f57845a0fd27a5c27107be2fa27a3c5af0be2179c27f85010a6257a2786c5bd19813bd62d785b52ced3ba637282509d7316f428e8c3298c713ac6314e8d86220fd2745c70b0e913a2629a953a862b0c541fa4e7f80965c0a72ec0430b6216d405e96509c93397472f82d11c91397617182c91d15395e70381bf1b2117a62f385e89ca70b0c7f44537857e0b741638fbd0a6e3df271cce391ca63edc1688fce9ca70b9c16991969c733f4c8ce82cf23ad36e6b2b8db9058a469a71ad657239938be71782d705be0b148984e2f9c463eb41608fc49c470b1c16c8fa09c3f322c2f18bbe9c3714747744df18daa4faa6ecc69f0d421d1a28dc51b1dd93726b8087c71dad047e00f8025023d0e96227843d0749369e304937e9a6f1fec6b9485d90ba5172650cca10b06160452c4ca194aa162c69b45cf8102173a64bc5fd0fde15724a4cc950bc7160c84a444f9292113c2f1905907624202649cd19097234a2644cc89198d323e00d8021023d32264008cb4889f25242f183a9075a417a226c44f0899321e14a8eae990b0fbcb704a3386b20d245194c819fae3f4263bd7832e6d265e4cb91e50ec647a2639d63d02065a6a638c4b91fdd274e1a889d292a300fc4a84c6f8cd25caa631c0352df5312e01a95ba844f136462540418082089a046c6670119243e30b890e98c31834bb74c5f8f725cba5e7c2c7179d316617a94dc988f1834b4246bf8d9e1afa59bc665166d06e60dc8c4698af386c03c471b861a388a064c0c90e3531563389292989f397403c4c4d8cce500a006c4af001923e61a888f898971824a874c498c4a56e2623c0991be1310e3389652987f4c1c8c6406faa0e0994037929e987b1ec48ad4c318d3e1aac3d88c25923e1e8a256c66509592d060219486957b2af40be8b4097bf17845ebc31b07e92f5638186d391c64a0a113c6d3294a089a5e9c4930fea126a5e7c31f017606d25e4d14d0f824542265c67109952d262d08e470b492b865708b4924960a2c1448f4a96932b847a39173051a4612570cae1169209cc13a8f5e96932b847ab827b23952b86138827904ee3d6a46cc8d915c25bc41388279227923665a488d904fa0a148bc4b49a2364464145912095c309a41378c2493db1a84a3649e1ab4a265c3ab875d2219265e86787512199264686787632199027e315809f039d0d3e1d1834e92eb2d245638ca1033605ec230907880f7037403d92d2907718b4a2d4187833e00ac0d792428303116c1b981dd03520ff4b7683c10c62061a068c66901a206040fb407992ea01e440089de80f3265c4ba87bd0d6e1a9403c92c50f3501e64c48079132227b441d8e5312f211f492689cd13d606a4a46483b8962395c4f8898900f227b44ba899108fa19d42d5860b13ca13644e687a9035220ec430923e921f15cc48749d381a6050a4cbcae112e9174e3d481a7122514861e283c70ba5023ea3988fd11e219ac283867509725dac04781ed0a4125d64ba89919792)) (q (ReplayFast.packedGroup 6 0xa9e0f6810f001238742f985f52ba255dc17a822d054e0d6c44181f116120c8c6f58519078e0fdc155435b9c1a1d9c70742ab96162c241ef83231bc10a9e73b824f8ece39e20f6c271051639da087c10f03da0f4c00484471c3908ae7398dfd044b127c107c1f108cd07b619c80091c3a086c08783db027a033418d82630dde236414d86e3057e00e41c985b52ba249a41ee81ed1d0221a443888751056083c12892bb1ce607c46fe420f9bce37ac24f842283db39546fd8dd31c8a07c41918b08821f043c1338271051209f47228eaf1b09043e09e847303da0ce414d810f0fa60f620f9c0190e9907b62528bf6821f002470e813d08e211cc17c82bf00720ce41c983c3021e0a6c46c81f30be617d41fb8e1d2ba23a04434887110ea20ac10780b7025e03740f682251cde3ba475d42258a2616bc1ef8e790a3a39d43a686db00224a8a107c5f30bea0fdc6f08dd707be07b62528be8821f002470e83c3027a11c4ae8847305f20afc01c83930dde1d3400c80b504c2099413381f3021e37bc3b38dea821f3a04438882b1c3a1c5c10d85b10b661af436d812f01ba146c0f6810f04563ada0f6ce0f0a3a3822087ce8110e220ac95d812f01ba21bc45c8869109e20bc10783dd1c3a1c5c22987330b5e07b40b3892106fe1a6c3bd88130872018c02f88c11186240498693e9040a043c1a487470842123c0be8bac83e7397c3b38e5a827b002470e804901b710fcabb40498012387419c83d32aee0e0c2a3804905ae0b6c72a4049853623645e5400986b610740048049077e00e409e80db063a1f4c3b88e7681b70efc06d87711cb5036e1df82c501720ce41c985b30b6a3a0413e886910e221d4440882b054e0aac21486950e0e1c241c883dd049e26b406d87d305362fda06dc4530b520d6406d81f303da10dc461891b0fa635d2024c049027b1dc47064049827a03341ad8049083a087411282a3067216cc2d885af078e2cb4116823b062e1c2c35e86ef099a07c428c8f031cee09c458a85bd1dd614bcaf445198bce17cc3e7828b162e1f146e444cd8bce17cc3e785af1dce133476e8ed90f8a0a2cacd44cd8b5e57a4297888286b71dc4765413d858a0a8c2664049883a0b141518339019a0d6c1df8049062900e601c80371bf5012620e835b077e0e4c34980371c660b1405c85af0be2179c09e87731cb63b2c740887110560374289851900923baa3aec28b1ca10d6e1ad86939c161dcc706435b858a0a8c19c80cd06b61e2a28dc5190a350d6e20e82c5054617cc2f3835b1db63bcc0f884cd078e3b1c3e78ef905161f14590822d162d133619c80cd1d190d6e20e822506b607c4266435b86b613363b98edc86b702e401b813d058a036c415889b019a0fd410e870b05460ce42d985b1062208ec35e86ef0ee63b2c73b849f04e20c741ad441d80121dc475d4049acfe133402485008457144c28e8ebf0daa56d2112c009083a08941df8e24844b0024349841d058a02e415185af078e2cb41168499045638147698ed7006e07c411288891056037c28988272bd23b12115c22b083a1264596822d0eba384473e81f1063a09c4584475d84561d7473b82c50932127c19080b9044a1d74442869d072616cc2da86e704e2093c1ee83910852259470644998f123b7220ec22b00120b141518339019a0e4c24c841d1d19126616280b91d8239bc727822504d2126220ec2c501720e4c2d985b5083a398c7288e450642089413886e7110a1a7412783dd087a0e4220ec2c5007221ac4348e81083a088a435c2c5017216cc2da8875110208947698e7d04fa0c747a082a70d2a10a4943824e845700241158693058a02e41c9886b10ee22541e18f0b1dae221c7334895858a02e47718ec31caa221e11292d11d0121de1e383bf1dcd21ae004822b0d261dc443583bf1db921ae00487810d260f6c3e9c5b30b6a10f4ab847898eba3b8a349c7891d8108ae004822b093e3814758849f1da607c401b849f08a60b1405c82a3067203342d78321044a222441596f301be04e42898693078e57a46c78ed71d8a0a4c413469386222c72115c009101e08ac21486930fa61e263ae8eba8d2716cc2da886a845707c401b8453058a02e415183930caa194c233878912ca232446388cd08a20e0c190831f10da22044158df3055a5bcc5c08693027208ac6cd82931cc521aeab88ec08fa716cc2da957080130a8c32a865306e20024229842b08a21e243e9880f8ec238423e9c0090856195406684530ca60a8c1b884510f123814a6683d7058a02e419c87d30dc61bbc7068dfd05160c741ef97088fa7098c3c5c31707e91e2622982c501720a8c19c80cd072607c458f8311045a2c343c4834306825bcc43584668f130b1405c82a712ca22241a98a228d2f0a04765441d84d239c2004c0091c51021e3e8879a8013002410f837107b20e4c1628e8110d221d444080b9010e086411282a30672033471f86ef062a098e2d985b12955021e43b80b9058a0aac34a90451c3100261c98e29001237ec0b380871c8a0c741ef905711460dfc34c86971e824a5c8224087801238a41b8808703ff398c3ae8e5a810f0b141518339019a021c0338315036b1c743858fac810f396c1458dfb067217d42f38d8503a60a840df95cb15260c7c6e940099c520dc416282a3067203342d985b10bea) (q (ReplayFast.packedGroup 6 0x4e2a1bfc58b29790ac63ef8cad167e076c0388cb50c8e12142438c5117320ac422983bf147e517452e892907de32eca1d837e87df0aec662937d18762aea1dfcca70c8e0efc65d83d9198a4b149be8cc10a2e2aea1ecc1a90787183c2c284ac877f191c938837fac6a0d6a178c7ff198d0ac63f687df0fba0ac451f82f109550d6eb838cc685e31f7c6568c510faa121c5cc945d10be4e04a4a83f514ba24a443088b1090a329c323835d17ce4e74663926d2c6a331465d82bb8cca2512158cc51195a12ac1b083f5056e117415291b10eb246b2155c805198901c6038849d191201c44028cc50c8e49b2037d2fb00dd0a9e31287d0821f043c8c4427d881e438a131c6ed09c908ae31092dc841f4cf491f40718456083c0388b8f0fbe076424e87eb0922200464a93fb155a1f44207817b0c0a5442038c7ed00e1093e5e2915b152101c63ef849d08ea02dc11590e3094a01c43ed87dd0fd6098c062827d21ee42dc19590a705223214127427da3b2465c1959175190a47041cd8399072e476c83591391d7a535c1188c2484c71f7c24884750fb61f7413191d9203e0cb4197919722ea086cb7482b707de096401291c10d7a0e5c118913884c71f7c24884750fba43dc802832d065e42dc85382b705d60fbc127d093072e435a038c22b041e1f7c05b849d08ea01c41318b8480e312743ef87d50ca619fc0ec827d049e2f7420687eb09220a9c25388d111a6297445d885301664c9c0eb93b7155a068c1b88c8b07ee188497d80711b2d0a9e0ec824f06aa2f72127c34904fa2194153840d081e093c5f693fb153d0a9e3ea8663094e1fb446891ff11760cb421c427d8fbe2fcc131c40d21c5095e1888251aa320fd2127c40d2c4e3052126d0710bae308211dc80519d108ae3ef80b7093a11d4247822b199a0fe4871422b900a083c0ed87df0fb6123c1c580b7093a11d432390d706e633a49368ceb082233ac9be92c5159a25d4b4e895e84470cbc1959021018a4682107c64710022dec936880516f107fe7ac827b23a9043e143911c816f1154b1740598b1e1424a1893f080930dcc8f640398a36386c77b4009816e08ac19c80cd021e2f5c08780490012128c24c40098092203c1c98059016e00e411581ff044621bc4658049001210a4107849880130e4c0048e1d0092016411580b7007207fc111871110e220ac93982bd016a08ec09796f3093108ee02487611be5043e11580091c3a043c3b58049276108e627b942283ff02dc02481fe845702dc02482d703fd087e030887c83a70b7c76f413d827a3bea06ece0f1e1216f477640b7816e012406e93b0827b3c243e28ece81bb002406dcc591c3901660048e1d01ba036c0868058821f0be41fa4059821e016206ec05904e20b7c76782bf00b209cc134827104ce3944ac78d8e80b3016413380091c3a16cc6fe80dd043e04f415f82db05be49ec7398c331cf239d415d87110db239bc44e8e70827b016409e8e7900921d5c73e413d81ba002470e810d85ea0fd206ec13d00b3016406e875d1cb5037613e869680b3037412b810d0012387406e81b504ce08ac02c8d911b32367c17882df24f63ae46c94059821a08ac0048e1d01ba06d402c82670bea179c1448ec305e249ec76b81d31d9e3b1416f8aa284570f346c882891d8504360048e1d01ba01641338049021a07c410d942d0456366c93b8b31064e35f2115c5b10b6a011c72c41b5843616cc2d887110db21af206ec0dd021b0a241468eca81bb03746ca828b1b1d037634f826700123874023824105ea036e05b8efb05163b3a05bc0491dfd0166706828b1c09012602480591c09012602c80091c3a01243a795d108e23b0c02481f10946036c0048e1d04360ce43a780cd2ba211c418d805900720afc21480dd016e043c1c98467021a2322087c269200d02de1c980b71c8a088c43788cb0946119a06ec6ef04c60f6a05bc2672b9604f2024c0dd08a607c405b810f01b6002470e8339019a06d418d8048836b086c1ed82630dde04f672282811ced043e16d80db007201641c98de3257620a4086c86d2b92394205bc0590e66036c01c82db021a09a41c9822310e220ac4348875105e02dc6f1410d85b6374c95d88290d3a396c085c2751dd1037602c80091c3a04f408740b7816e04bc191806104a24aec06e824d02160434374923f0a0e15aca19854c827b3b0c17c876b1d9d043e09e80db8012387402c8ecb1c0a036c76182db03e2043c17a9022821f036c38b821b0b6616c43a79577163a378c223832307ae39c436e8fa681b70bc406d40598012387438b85f30bea043c10f8059057e0b6c16f874f2aee0ae421f8447003202d47038edf1bce3b7475a81b5006e0a2c10a81671ce60fdc19180611dd20f7c4d3887c80b3043c0048e1d00b2089617883f480b3043c0048e1d0e2e086c2d985b100b21bbc35e823504761b74439936d2aed016608780091c3a1c5c10d85b30b62016435e8235047607b45e54059821e002470e8393054e10a402c8e731bfa39dc11581f1006e233441592bb1bae1d3c17a824e80b30a9c371810f07ea07b40048e1d04360e4c2d885b505ea08b411c82b100560164112806505560d6c0f88e2c8557179c2fa81d30be629dc22383f716160f7c70181bf1b190896214835b110608940f888c90d3a094c1ee84470555) (ReplayFast.packedGroup 6 0x41ba464cdd123292306832906105b2414245fc69f285122e623783f4914b162c315489d913a3cbc852489d913a43a41359098913b09bc13c9090912b2ab462e8b8f1916289c5984889a1c63cb414790f290d3434caee47098c12020c37d93d283a301fc2038d2e82e705cc242848706c20d742df81d110d118ae0d28613095907462df88950e1205cc2408485090e0d740e88c1116321ffc3159305181a181c452462b97e22f6c5c1843b17f507460b9848706ba2c645c2835d112a16fc3158889182207440d181cd00ea5264431883717ba162ca5c48898b7e0d746088709032605dc44a8173090a121c1ae858b0ffe22243c08b9117062c5c5f58c0b0c0e2ae2444c58b1e023032437c1d1035649a22dfc86f06ba05cc2438b8516320d745ee889502e6121424385e3258a2a7c5f68c0d18024d0c205866f0b7d21be44a8173090e0d749be866f111105ce460817309060d745c2835d183205cc23e835d17e60d7444a81dd17ba1fcc08194b501d22274437940b0aca30044a58b18913b19bc347926d0b1e30120b9c8bf118222e41b0835d067228943f981730b7e19bc58c8b850bc630022dfd37d28761a3c936856517062a745fd8c2b17d505ce3f9873908fe16fc9be868d28761a3c93680b10bde2a745fd8beb01023cdc43888732ea63ca410681732be916fe39c92c50cbe19bc44e886f17da30046068bf328161eac3ec85930fd22ff44b38609097249749ef85be918322fc1ae95d8917f0d7460c48b986ba2f723a8d04b209a1d4482448a596322fb442e8b8490d321a45c2489f8e963764a63489d98022c64603889b8e76154244ac35d06c22892443c6f717f921f60d495fc8e13221c23e84a906ba2f9c1cfc39f0e1221f4b8b801320f51c261cf972907921a8caf2870891132e1458c8c010bc62f72443c4a906ba090c5f343b5a58a067a121c39f04861c2496c83b48487090c1cfc39f1112435c44383a9075a423cb7e90e091130e5c1cd8395073243e484996fd20850e7e87190d5193e0e7c1d090412dfa43b2443d0d521ae0eac81f487dae2e53f41da411b8236240a43bc7391e6521d6b7e87ca90e31aac95943b5876a438c84983af20850ed64389091076a4102438c3a9075640e2384d3630e120edc1d690908e1343b41d4909c8487090cb8b927d00261c22121c0512bbe1a8c121486f8fe63052436c6432bb917462e88be690d7248c607486998222a7c5128bed1632184c42ec58b1571210e4918c10905f026c0e6482b8cae1fb42b148298ce2187c9a74827987e48fa2e8cb1917e62e146088bed1092083c54f87d91c823062268c4d10ba11ff60508363053d1dfe1c596ff0efe4f022f2c7fd0bc9204e050862728ca0d8ca3481ab05420144962819f079612aa0cac17d032a4dca407c0a5267d1fdeaba81cc8fd720c441b8a5d125e210c10147d59c5e44fc8ce82cb1fa51f4e85583f68da71b2c36987068f170764ab647898c0217b40ad81d48ebb2c2c20d8b4a8e2b17cc38a935c8eaf49648fb4709878e53f2383c6cb007612ea374c6d906022e2c297850125111b6e34f8dc28d37052caa4469780023e6485f82cb21351a5633885cc8ce73244331c80518d9184655585e3141117763b5875321a1176697687290db253e22d6c44f2bbe53e222ac3fb06e61152272c00f2869115612487f68877217415d442383b64c24a2e410f821e3d22158c18302f62b7208ac11527dd093eba48d2a8457161495e422382fe2d720ebc7ff16f101c620b817f0f0641f2024c0490faa0ac43ef8b5503ae2a1c3f687db00e22d8c242838b169a2cc42438b0703ba0dcc1fe93d910be21849c088b108760f9c19591f083af01243ef8b5500e22d8c1588487160e12145a694151c822dea024c22b090e0ac403887df19f2116c23a8049045606b43f687db0fba1f54329867f091e0e2c669837323ea1fac0eb8c6d044622fc8be88b100de0f9c31683ff1a6108ae1158071056201241278d2d0c8e4df2127c7df0faa191c242937d1c821152115c04904561fac0de87ff049d08ae02487ed0562108c3ed87df0cae1f54323848509ca3904115454b8b0a2ae2115c22b08b61072115c1d90b5a4edc0bb822b1ad6341c8f08ce289cb0764332885110a629744958bcd293248ec07e85d918ba1a1408485652c99108e0ec86650ce601243f682b100e21f6c3ef86570faa191c67c845b041e334c9fd8d310c224e44694822b02ee16b4a2a8fff10a215942ee8a5d12322f342a580fd0ac23492024c2b100e21f7c2728049084619943318cf917621a4e22d96ec8cc7108c02484e50562184c332817b0fbe121433183c1185e0ff4a974663974e18164248b9e8847012415884e502f61f7c33186050846342a302c48500921394158864724da4b14346819b0f3e1814349841707fa33aa349c17b07825d0483e4663856213940bd80710fbe11d467c8d2d08b6410c962819a8a9b05ec30c84170781012627282b100e21f7c243847519f2116c24787df19f21f6c1c58cd32d86012228dc4870a33123c66944e5856201c457184e5090e2a42272c7df15b21f54242820f159913363ff8afa894b161434244a38ffe33aa22acd0b178635bc22a8ce889331ffc6b544678ffe2f1222ac45b23c1108e5e18181090a33a2210c487178510763ff8d0c87df004c05643bf8362)))) (q (q (ReplayFast.packedGroup 6 0x1e0460d4a219c82288260dc1d90cd207e4b36931697f70d246484bf182b615025ebc4571a152886b8e8a20978349b43378ab595222ab450585e315e128865108805156a42b45e14ba39a0a33f4bb58d00956b2014247848d1a162ad4674411982324d92552c805178528864028af893e311846624635a936047401545d38cea1864a12857309b2211447d86350ba526ae0839776932b115c683446388c60fd244dc34b1135216624c885891ef15aca9148599a5220046b5482fabfe50cc42c47eb8c3202049cc449989322dda27dd4e102061faa24cc4fb0d062fec24c47e787f60cec4d544fb893211fc63b8d53105e1f9c5df8d6719c607640d484fb281615942408d6d08fe2efca9585971a8228846ae9521191522360819458905f20bc6ca488b835e075243ec71f07e920be24084988fcf11f424c45bf831e20ba24ccd0718ee354c4458a6b0b0603542df8499035a21f43f387d90ff236546b3926d27f620ec3248ce300ea058410687ab0e720d2c07e8aa49117222c3f385bf09321fe46ca89f113de359c3128de52815222e24c887d890e35b224ccc771aa6126427dce1f14d5126668384990fb216fc63b8d5309f654ac43e940b27f6165c6ae8d4119c61cdc97387ab26ed21f63f38d9489f71fe46b342e981b2117438f82a5067e0ba4445888d117623dca2b9494893331dc24c8a6b1c3e354a24cc5bf174631dc6a98499178232345f88d692a56350c2be8d952e264fec2cb8ce5183654dc6af44998b7e2e8c63b8d5309325c4c2428597177e322c671887d1ab912662df8ba318ee354c2428d67177e160424c89f113de322c671862d157206a430795fd1a82357405184db0b2a044c27d45bf96ee16fc23f8bd68a4b03543358507132a1492419d5571065306ea9987370e7231f25ebcaf718ee354c60d8a6b01aa160c5eb4dbd8b261a425ebcbbf1916040c5eb95d29b730fd439680f7184f1c7c9b84c1b9836309ca958d40984f306c2df8c771aa612046ca940b0aca165c6ae8c270e6e51cc4828867266a2efa613cbc1191a309ca1987a4983f0364b1045bf983636f457b8d07090e307c6b68c771aa6120c67193831982370c53580d51b72392c2df835d03a209246454dc38906338c2438d6d131a54ac6ae8d410a92322a6decc1b15ee341c5df8c771aa6370c6e48bbf034a54aca058d410b2e36f46ae4dc3977e069463b8d531b86372653585e31915370e6b58c771aa654ac6a0857d0dee370c6ae85972209370e5df8dbd936a322a6dcc72d01ee58841fa4db3a842295a5d1c1d903b62e8a60dcc1b17f72fec6b34c27991a21646af4c1b96ee341c57b8d671836121c5f84c1b9ace306c63b8d53184e29744948daf8b024f926d3c34b0fe9367ea7994949afb0724a64895c9aeb076cb414c7798ee35d48658d669aeb2bdc6ba94451afa2efc2438d949afb35d4a948a6b0cde1a3c2c79445249a35f46a04d9ba49a35026cbc7cb0f5a1e8a6cacd6b0fe635b26becd7d1ab9361608284d90ae652426bec4f11ad535d663b8d669a5f05ec2814c9f88124ed2644d3a9028d3216b77946698ef2ce45bb4c3f8d024abc6d097609867029c0e64b39967212647208bf0985722ec9b74c2799c6513c5df49af83b626ba610c1a72065307e3ec8d6c983712145f84b3996725b2c24c8bf115ee199460d8487177d306e4ad85852c6a35023d2c1090f49303e36e87ce981b11846604c0b8aea5592602c56300f103be077966e97f712045f8c7f91ad9039607293d096735b2c3fc8d6d0902341a27dcb3909f513c62b984f097d3034c7bd4bdb8b12040cb488bd7a4625062443c88718292f365e68bd722aa0b9c7d54bd785c60b947f34bcd9fea458c1709216979728846b2873b1931288639c8a20975b1c7cab741cf8c4e06b40e74b8393a2261c22b89dc968332d4158cb3f08ae32b2111c2b104462a0254dcbf71ee2306254bca9b081e0fe454b4a9b97d20ff454d48cda24e17741cc88cc864f46c419390168197191432480ca965b12cc25a855d00f12c861fa8b1f9dfa2c7c59082c305ba44c2590d13f05a2449258fcefd2a3a0b8c9ed4aa995520fd2574c37315d12c763338da695a72b4c5684b15802a009c0cc94cc9617217c4299766961319d4b00457b8af612b256ed19f15ba3fb416291b295bb0b6c1618fc895572aac74d8db3059e3a0a555caab1d0e0b6c6d74aab858a0b0c6de4aa99c722aa455582c51ca52aae55491af05b63f12554c2dd05be0b1c7de40f98042004c07c48cd918223344a7c94f20a50c8e191916c92cb0ecc84e48c998ee0fd20c0c17b030117764b288c885ef433c00082f70bb92a8e00d800f033d05c60c1866902e24e8a464c8c9226d2a8611e8963105d2a762be84b90a452a4e0008a9d1526433a54ec001217d2a4e160909a94ef010c5a0960e8fab38bc3ea40c7856a5c14063820c9447011ca8987ca94130b7c8c949a7934e0b14169906e934f3dfc1638f8292f736e471a4975a1764d3a3eac7d512ea0b94b9c49759f460b347db49659baa44a4163914e929f2304163905c92971f640ee9543016524be3c09368874724bc4a59069074646fa4a5c3af072e419a497d13720ea414a491c021002603c248dc011228d246616f8e94919b0a8c16088cc92071b74a5648e7897215ec76448cd91920ebc83088cb859a) (ReplayFast.packedGroup 6 0x5c822b4c7b126ba1f84a0f416d891a36b2037c7fb00de4b140ba856900de35b44c6848d091e54ac96288b51aa6338c57b84030f5e49b432387f10e664b144ca8d411aba322ca39834902d901be6d6856902ea01ba22bcc7b19ba0924600406f8f5e123459b88a90b5e187c982848f100a08ec24e847518361a04685845715f206b461b806f108e429a22bc403192233141a4817b08ad22ae4028d5491531274b658d66909b157c03c456982ea51146d69445174a4c147208805093a1234247823b08ea306c57c8d0b109a4d4cb7f856902f633122b4c569198921360bb976d0f0233144a688a9115622b4426824c983720145eb4ba5a88a2e9226ec59b09b92f6694d8728974b2ce46b34b2b8cd23752103c0d5294105d63fd8175040e35ca55ec57f21512a560c18a218e6e5daa4e7c0a128b524be33a947c88c7118c1ea489383b2076c5d2484b8db25c323abc0d50ead18d61728f9280d306b4340949b0c6a01a40154847ac4a30423abc75703e9115e22b93c91b3920d63c09440906728cc61b8bd88b83367c4d7455180320992277cc89135d12fe4199586892b06a44d84461835e02440ea417582ea13bc24a820708c212749fd849288c3081c23087fb08ae076c3128aff14e612fc4af892f19dd130e0e1813b2ecd118610387fb1a2101a663e806884c7078c01541c58e4615042a184c3285505d60e284ef092a081c3fd817480b319bc02c42478b06182404186fb0972561c9e384f482eb18e431285b702ea332c0c18461048e2f1c0ec93b710a22974a5a8c98848f332c2308e9301fa098c6ad8ee50e962f2c2f2904c82eb18e43128175178e07642a887b303620e0c1fb82471932178ca5a8d5b10c64e6cb668ee5179515465e3862519de48fc43189011932178c2e08d5a82eb05d45018a0106b2189474981ad2642326407e945b031e01d431a8d650e962f2c2bc85512c7644246ad88310b3223ecbbb8d4a8c731fec5394463a75e0f4a0e2c20708c613bc24a82070ff6189457f8cef14e607140d3840306b221144258dd111f620dc25b8c990b82356c51080d50b0649040a3810700ea58446b245c19932144c772924d1aca2f2c6a194bf1a9512fe0e2884710a6069c0be862503ea03546ad8ee5249a359425f8d4a8a1f19bc18c85450a86166494444f383062af224ac2070b6e143c27984ef2ac212540d8928f26664fe42e0938b02ee01d454a863908ae306a31ccd0117e618e467e4495906a127424a48358ff60804ab088928fa71bec61445c18cf626340d6862d0f6630fc9999725139e16d40b787d289e71fec27786250a1e081c3348d1115fe13cc3068bc70b8226346b2868b1ab612e42b58d4b0e962f2c41a4893893a33bc5e38d5b19322634a078c37069235945e580fd183251fc124890511260cda287c20709de1894595850f0362558494781d526664e2c03a81770ff6356c60c86391a952a565db8b850c722eca287c2071656118e24487fb15fe2f1c6e98ccb0706145c404933508c6106442f8c1924ba2a542874dd383b218342308dd29bab4c548fb4b2b89de1894103868b1baa2cac864952b0ff616dc6ad8d651a96089c25c817728d2306420090df21c937563fd8cee965754ac3fd8a219ab62bfc5108d4a838b18340e24a21834e100c9a248358b3e4422277c2071b59098e06a961f2481081e41a84ef1bc2123c3dc848b0362288433482631bc637546868bc51b0a076c31392ff1dca1594b68820710be218c429883726962cac0a24de3906a13bc0d887b91bc2378c131c6270cfe4e2c9be90c903aa190c32380910c06098c3f84de3944229c231cc6fb205113be41a8de10c4e28842778de319d61f7c2468e0b178a29c40ec923f0352218431c8d859292355a31cc6790b5649347728d471ac6182426c93191b0913be5108ceb1bf620d46f08627144213bc70d8a711a1a2f141ac81db247e06a442f886314ba214c9c0890111a246342538d57249a4bfc7728d470aca358c30484d92ab656841f08639086d386e41a8a21035a4df4324866f041a03f46868a711aae076c8c693a9248113be6f0883514425584864937d2e2654ac32485651c2219a45e28d571ac6351c91f85070c1212e426c885f09de2182708c627035a08340a8945a9bf737845108ceb106a12343138a211c1629c45e281d9247e217c4318853120246346ab92ff1bf63252705c835091a55848648a21178a355c6b181d9035257f464a4dfb8b1e16646b187a51a8d37de8538329216d37ce30496489bc7115c68647238e4a1c8a6f0ca211baf20146b7495989b2159c4ac4dd586920d6451a4571821213642b89490906b288441a8afa9ba7425c9a393b6906b28846ea8dd3091620d26eac48f106913be47888eb09de1d8c28f4835944220d457d47a58ae21e9254ac781188d20d654a8a2110692a56510848d1529374e5e284f31a1920d65e2883519d52a56675840319d62a546864dd18cd24dcc98d8c609b9b0ae4008824085f30be44984dc9a08643bc2de90f89b87407c9aa91969b2b5c7c1fa45258ada1492590c1072e9d0c4e1898b20862b1f5418a4d699256214c6ce4d5f8306089a6a1c5650af24bfc6a84ce58c5a1ebc33f81ad26fa190c9de8602991b4d6ca3345a382ee07c42d192e28ecb3b6c76e87651dbd31f632a820c98ef19241064c1bab62)) (q (ReplayFast.packedGroup 6 0x3d8c78881311e351a6e035869a9acf02e46b34e5b9cb6485a6fbcdf7200939a684990a704de43ca733c397075e41ca722ce452421398e73191551e7e0a3c8a44e639cc60a0c1428f649cc747ec1438f5c95ef48648d6832d2059250e12f825d0d3e003c120401d9286097412f82b32dce1a7c00e410f95ee043a172d02f1eee0b948054e5f8fe25b9cb774c85ad9e321272dd155059a46b257bcaf704de09ec79f4e5998e62e3a729d00b059a405a728cf4f1ece0cb478d4af7a2aa3d9413691888bb72bdc85343198632176a727d21122a60b947f24e45a3560b348a94e3f96f638e63f98b7c9c6b1fec5714e239632388c5984e3396f238be4028b629c4709245a647418e822672455c8ab1a3d387e28e8d6698bf317c9eb8dd0958f2b1c7e74e1b826a407a708c78f2601382e96287a29a6f200469b4281850209a413a91548503447414091889bf71bac3e84de3847a09046f0c7950f95375e15f82b69bab2014ba44c3198621f2a6e9c17f2085317e62693fb1ba1151e00c82b8864f0c9c529432398be151a18ec323202e0c748074323863e0c8a09fcf1b063e3d3a09bc13f1ec604dc78d4dd185361bbcb864c4d989a0a826dec0471cd1302602680550a89207e40f8434811330944d5402f805e0222554c5eb0bda1bd4a594a6f801236ea099cb7b18122de2097c1331e2204bc78d4317862e2aa209cca6f14e104ce09981391eed30963e594670f5e1f6c612427184e23d726d9c2892301200e7738ed90b7a381a193ca71100629b2146c28d1eca0a248fd428d851a0a2c7ae4321864e0c8418f90309b5b475414291c685b30b6490b427f84fe3cfc146915484ff0a0413f8f64808313ac020413f827e04cc8154d9f81720b4c06f47178e2e366e17694ca9abb01946ae4a558b1629526b6c6d906022e2a6b3c03b2e7612ea070c03b05be1474383927f01c135760a880ac94ab160452a4d4d82b6169a52ac58514a9078630481e09a7b010cacf41f383e6501a1b7c2bf06dd1c663118dbc856306b415840c58e3203125bacf391a7a15f46a64a5f8afa297a599cb330e762dd26a9cb6f09722da26a0c62926d133963d789811b652efe5d984b9177d338e1fa871f16d9322e43e8d54929f034c06c8a6291973dec7ca85bd1f392306036866b1a3d0b064a788c10582232a644c627262531fe28582b885af0b5c8494635a1ea18d48494c779fb631ae8a482e523f9318602192de989b010ca2445418a8214fc32c8bd8987f03647e94c33857e11e2614c71f15e1306ea7a8afa94a301b406980d914a130368ac8feb059646c2602c72d0e3e23425fdd3092831235e97388d703f1131e2d784c691ef1cdc47b4bd7ab523e4a5c9c40b17252eee39c873718d52e960bb817d26a612625c6c17d0ead2d76539898d2a56359451c8d4a8bab1754595d35f20e12c861a293249477035451d4af7a1ee0cac85b415f8a121644aa2815e846308c41fa4ac79eb204b480f4ab3a52a2acca3943e784920f9a552cac309722b12519c6690cd6354a4f8cdd900b1014ea118053039d21fe0be8b2a8423084443f49efa6fa5c4c3248e10939f0c0c1fa42b198ee4df205bc0b7056126e616f8e22935736b463f47078a3a1c1a4cac3c72a3525363348c6091ab12645ae427d8c4209f2469c9cf29392346289909e916b1aacb9148a98c1a5d5a157c2bf055d21963048c4c811f159c04748338daa5e3a417c5952ea91cfe37c88868d9b3c64b9f81330d99131e91c84c6854f4bf41e785ca80db20040364175a7ea26e2036c2a702ea01b442c4735ada22e340838bba854f4b141534147810215cc0a3415f81ca057a268c85f11fa5132265c73f1355129e4a296c0886712cc25a8c04863747fc8d2832d20490a9e0368dd682c70d24316838b2dfe058c9a686a301464d4c268406f8cda4df2036c06d258a01ba036c06f00da06ee3d982a680db05d40368e410e6901b6037862500da05d421987350376129c60684cb15ee05ec66041bb83b2189433d87af03760c6c4ca89ef15ee1f7cb738c8b1da21e443ca94a31aba15c441788b486370c6c24e84908637189425387af1da2338c3ca831a894f197c346431b83b248fc42f8a5d10a623440fd80cd15ee100c253833906b229ac3458d5314ae59a41fa8471063657a474244cba61630bc563443380da05d45df43498c5a1e5c0c992f10f9d01be402806e84fb0644265406f84fa01bc03689f1154a07646628bfb10ca4fec11d427d9b5a01b40378805093a27c41a4847515f209f46624349978607644f88cc5091608ec648834910c901be45493051b5901b6036817500de4b14672873480df01b4995806e868f22ec9ea406f82ea01bc036843314d62bdc64583471066341c0ed89950806069c25388d311aa214c9af918d26ea22d66cd8d529067338c24787358ff635b2219c7fb091a4b146b6418d8c3e1e5c0c6424d8e7e2c820b6c7970f9501b60b688a91b5a2014036848f19d101b65eb87af0c3e16bc340849d049a06b4301930308ea20cc6858c91198a0dcc1fc96d711a2234c45688bb10a60f9c9b7843304924e941958329182205dc61991ff00da4092126c8b517ae01bc5198d0b15f2076c20181a7094e234446988d5115a214c9af918d049a4dd46aa8cc50e6a351245ac06f14d922a60ba88a8908f16bc62a86710fc2) (q (ReplayFast.packedGroup 6 0x1e0451b8a6b1b8e15940a9813f09d6312c52c96c714790986097836904c2210a0a9c15323a909861808e6284b71d64606415f8db20c34397414b825e1c6c13f40cb803a3bdc4d58c5b026e339409740218a6a169a00ecef700ba008400e80cb02aa0c1c38d83670e9a0cb407dce632bb5032e77b8021003a1c6c02e8e7b019603ec190867317ba12146d640fb9dee008400e871b00ba086438586ef0e92286c130801b003e057c13f814b1085007618e802100ba3bdc00e80fb065a0d9c33982ef0602096c777831b050a2bda196d0150cfe0d84242886904be191c32d869f17b103ee07d89aa84b7096c8ac40fb81f63b4212dd00b065a44aa07dc01d06c20c74010805d1dee3dc404486d12bb61ca418d86a925ee0984728800f05060a3c120915481131c447bf401d863a0084255867306422dd4742805d01f63bdc4258433043232147b885d92c6a0074777808927f6096c73195a307a52dd625589aa90971c4417a86d91b990c7602e8ef700420c743a68ef700ba0d9c1808c870ebf398c777474d8dde1c2c7578746863b01740108ef70e160c74377874914365aa218ec74d063a095a191c75f0eb2484a010c021064605645ba432380420d7c1fa836300ba0a4477b83230f6e1c447bf8e848f6f30343ac82ca864700841af83f500ba0a4477b870b0dde1d243a3832305961edc2c8876f1bd11ede010835f0e5a3bda0a9d02d063e46b2010c1530866032c02e82191dee12ac74286730f5e519c7b885d906425b9c3868c3d18b203ec15e87cb184a0f4c00880210f2e06622eccf711919054e065805d1dee1bbc38581531d0a3dc4ada87490b2214240ffd3bd0abd054e377870b043212143a494070036007c033815f10961c9a065c05d1dee315c7ac82190e161bbc6ec88710d790196065938880bb01942ec8e8500ba1edc6318b7502a615640ff4c638f6e17647428ef700ba1f2c00282ef1bee19ca62dca53100a29b23a0ce830e861d025bad0f10ede43ca194c32918c52a6e0a492048bb33bdc2558a9b060e017438580050f96019439486d9251612042428e812b3a17641ad4a9b89562a6c5ba83691dee0c047434b759dee12ac1ae805d0e161ca403283f50db212047668f1095373bdc02e84ab06c21c2c3948a9b06c639a47b8884295370d8438592aa909b145c24c41eb924607aa18ec70b0db21c9a0ffd6350b49052e385814a80cb26ac03284aa82973dc4393406580ca3bdc02e870b1bb226ac1ae872880cb3bdc02e870b1da20c7478c814b00ca02bc3d887468297052c0ff95da8f6f43cc3b890c68bb7176c3ba876f23a9176e8e98771241d12d669a8b74863b3bdc78c814b18b20c720a5cef700ba1c2c2ed95c3096a053c0a587b7056e0d8478883f48f6f2a6c1b38301021d176e77b805d0e1626ac25a83610e961d1c27093650db512d677b805d0e1626ac15b8e8706d10ade36c83010e5106ce0d98c5a853712cc25a884c80bb01747ac41358e22086c3db96e724e5017602e8ef70bb61c44177813509020ada09acef70bb60174177813480bb3bdc2ed8c591f020a6c7c0805d2bb53e062ed8ef705de1c447688f7f9ee21ca27bbc01929d9386eb5a8cc48bb7176c77b8e1b1eee3e047accf591efd0c7618e86d09f2b29cc3fc8a6c815f011c0574f8186021b6433f901528ce191c32d8bd894df29bc74c4f7fa3b21d648ea4f598ec21dc490c4c9789563a12134cf811fc616f47f641ff83fe09a22aec55d192e1384a594e1b9c360a6c7ac4e1b9eb23bdc7bb8e1b06ba3dfc2edc5db1d193dfea338f710e1a1ca27bbc5db0da11d7e3b7875f2431339629a8ce49ee31b543e54f599cd2176c5ee42cba2aa3f9c16591ac9e235e5c7c9428183363c4202ec28100ba45d270dc5db0ce5370e0368e328aa3154472f4bd797ae431a190c3211b850a3614691d5238e0a3c7ac4dad8e0a09fa143cdad227109fe13f91391eb20a1c8ea413f827e3d6209bc1371c363d6209dc13b1e5904d66428e84826304d4098474d8dde1d3497c4f63a7f63ba22a3c69f0d42151c13040af815e1f427aece6302e53d3e9fd8c3d04c92b1e00792a0825f04bc5634cc381820bcca72457b8c1e15ea55bccc308162ada70dce1b23a53d26971860122b53d063d789aa9e7f46acacb8fe49e730bfca724db38c5a3a1209dcf93025a401209ac1351fca04b48154135827604d47bb481b857e0daa18ec31d103509ce02394fc80bb017489c4271857e03c2134d1751b663d220ffc1ff04e609c202ec26b04d2471a017c05d005d3cbe3d7848106c25cb2794cb8b1e371b743e54f199cd2576a788cdc909313c2e7968f93027643c2376c0c90e964be43a786ec847b08fc11e86a12a013bfe30f862925113bf632392a49df3191ca1c4ef7a1e61d8c87a4ef384462ac211dc23b19a53bbe5fb880518211546378855105691d3637788730e9a0982774c7d10c5202c2771c4850e091d3600c848b0e9924ee240893a9da75acc57c4ed19da25ab46b74ed18fe61ffc6b84e579cae3b0a760d2170ea6486275cc7590ec64872434c48510d13abe24288728e271c4c3a34e9ba34a47f416691489d2729c43ff8a6c9d1b32543ff8c908ddb1bb42af4e879cd205ca742cdd51ade20046964e8393ba20144fb4ca18b123282740d59d071539f628495c49cdf456416691b08263) (ReplayFast.packedGroup 6 0x51c57d82f5028e282a17ad2c5028e0fcc1e9849905ea151c0cd848502931e7c55d94f10292060c83e454787a60bd424383f3093219a40a3924d08da11cc5758af515222b641fa8573135e502442842f5828e05863f98afe828f0fcc1e98453028e121c0b082f5143a4b1442642f5a58a0fcc1e9849902fa05840a38487249a351c6b1890f1789058696283d307e6051c0b08499090e493422985ab0c3229a452d8a1f0cea13640ec908b0262069485987bf2e6105860b08499249a0bd40cd879f00e232fa17ac66908da11cc69f858905e9058624c817d090e4934229816108e6066c3cf8485209e1e0c2a3416182c20fd22a7c0710a8f2e64af3813082c3034c0fa885510ae23ac41b85790fd6274c0828bb2828f05840a38d628a8307640d2831a828f4b140b08a7107e60f4c24c8161249a051c2a0847f1a1a35cc6639383090633aa2a0c17d08a615020a3c49902fa114c23983f501a607d442b88371a8e0d440a345418a82244442d90b303ea076444980d308de2e1a2a0c17d188e5d144878d4682c30fcc0b084f18fe6359217ac3f51a7e34141a8808105e905860b0953089df145c50f416187a613bc0b092c5093107063f98bc682c315cc04084d908a605f40e0885511fe42cc0fa863b03b6034c2a7810702c222e42788ba889df493421944d38f8604c2219c7f31a9507060be861911d64d7c48593c503821f1462343f3950e2dec1e983f31c7e285c5b9848709e22c1a1f9d24d16cd0f4e337879907a649341f992c510b22b8c2198a5302fa349468c890f176110ce5ab8a8114222d845ad84f116090fce1e98ae307a634c41af83d3249a294c6928d190b121fac476881d284a14621e9c06d10022dea1afcd371a6634dc3f98d3086230fcc9188310865b134c2a043279a0a341c39b8ba286471f6421c432181aa33ca18ec60d02fa070a18dc60d216605f46f643118af24c3a183ca5313ba277c31388d317ee1be41ab848f19a631b41b687051e890bd606984ee857b19b4bae42b7949201b45074295949e01b45094149abce0522146c19b00e104de0be813720950a1e38f8bad244a12e45fe427f95f6145c5e242619a6634a468c8d251442347a12dcf6b037e42120f9ccaf07fa333a0afd7871f31054e65a96c315c5052e313948482932aec1ff8acc827f3274565413794563e6209acae3176204c60d281d90cd205f49a49372825f05f4abc937281f703642b5922b02b23fea065c6a90d561f92057cd51249a34fa02ec1db19f10106313945a80431c4417785470e51007602e801d004201040a7829506da017400e80210082053c14a812e8083032c057875f01963a144d587af0cfe02bc0108ef704ce1f447b885e714ae144c07d94670c8e196c5ec82bf06be0c1c62d8f0b0a5e424c8798f2d008243ba07dcef701963a1402e8021003a1f2cae0800506be0c1c7858c5a819702bc02e801d01962e0424280fa819702bc02e801d004201ac77b835d01963b44972848504c9032e39683f52b861f2c9de80050f6e5a5434d40af80ba00740108ef7052249dc35482b68043017400e8ef70042032c93b92f70d3e1ab425580af2b963a144d58729026204d418840afa4ee1bc403580af1d0904c60a48d3d27f6052469e8c3d2cc9032e01080cb051a3bba065c05d003a00845c08485051a576a010c021192d0316742808989023b42010c05d003a01ac77b802105263d3c06584ab135602243d7963528ce5b9c62680c504ad032e010801d02a2176a010c2a11dee017400e80cb095601ac4d58c5b0042099424795e117ad032e0658b7480433dc435480211861032e3d78ef71ee2295c02e801d1eb21c2cae0940d0e5100861168728803b017400e802101960a541b6802100ba032c14a801d025f3b8c0978ed08197008400e805d0196286c38286ef0de604c409b968f0bfe0c8480a96e901522704abf413780ba00840658a1b0de21c1400e8f628263017401080cb14361bbc382801d1dee1214097864f182604e4190834310960a1a097ca1b0de2019c7a78ee88197325c77b805d003a008404480671e9e12ac4d586730f5e519cb1a83212dce1c347bb82bc81130a4c38586ef1ba21d1c2458089090a3a12044cdd127f64f5c62f8f77057a095a010c0890042007477b836d06d20c047ae40899eb2008400e8ef70112032c7498369060e0982065ce930296210a044c02100ba1bbc4398ef70e16007406592b506d90086044802100ba04bc1488ef71d1a3b44742835d090a12041fa872d0aa204da044c05d025e4ef477b8f71004210cc00e821901121764b1a94670d5220ac39485a506ba0c1c0988c5a8113008402e812f05223bdc36889ab06ba0fd43968089026f2bdc12d85350645008602e812f003a3bdc38586ef1d161d1c09b8e8506ba1cb4284858d027e0084ae284852be504fe09b801d02763a4a09bcef70e1604bc00e8f710e520d74183813b18b504be7ac8ef7025e007438580cb1d2604dc29a815f0541032e25580ca825f007402e8ef7025e04fc0a98327027228dc2428481064207cc2a84153827e04bc00e8ef702a628dc1908c8503e70bd41504153825e00747ca413f825e007462d812f003a3a4c77b8f7100ba1bbc385812f04ce00747ca87290e9256d424087af090a144c284858d03e61f44a038dd10f96308c30f8eff2b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f40a9847301ee11b4221926d0cbe0fd43968c27061d0e2656c82e915590c3e1fa81471a0231ec3ec85c0825f07f40a992c5061e502c2c987eb033604bc22184830932051c5228a3f14c6282c0c19383149a11bc4d280f707ea584c4a78f82861f054c23983f503fa051c236812f0886502c2b28a4d14c60ba43fa412f83fa054c96283892816164c3f5819b0886120c24c8147025e03541818acd15ea2aec39b81831e662b6423789a501ee0fd46148f82860705f4a9e80f7061e0c0c244d04b0ed640f2097c14708a633745788cbd034e4e0c1fe8d010b4e04ba1c4c15303fa502c2c9844324da120c32f814708da11cc07b872d07ea309c6a88cdd07123402221ca1703fa189433d815324da190c22181ad0a8e502c5a482b10aae180c3d6932102ee20ec03a847f0912120c3bf87f50f6e4b1424c856516ce2d3459f8b550f963f341a583732d721d8c7c54443950e054c96284890a8e1edc241849916ce2d342218b3e8a8f07f40a9854708de1224962940b0b261fac2418499150e2d545a688cf167d151e0a9848908fe11e219ec33d1f1912260a3815308e603dc1fa872d19c62db4201cf9901ae285a1e9c71f16490e2639b87d9135e1eac4cf885082a70bd403681531a650c8642881a92ec50af62cf971282a7051c17a88c100da07f422982bd02a6347c65a832107124fec9be9713219219b42cf89ac871301b471a817b121e34a4398859f0b2e01b42ed8d191a4a076446b432180da347c31c806d04c3176c0dbc5e318d9054e17a82bd00da051c65a8153131a54ac9628d29030609820a9c2f500da0af40a38d1f08f607f431c80d502a65c4c15881ad26fa19b4ba98d29036e014c6498c6d06961ce48ef83031fe106de036859316460e245dd85e506da55247c28fd503060d5c5f04153828e01b468f80d508ea114c71a81b7091201b468c808102a506de71a814700da347c06a8453036e0c8469487310aca164c06a806d19a6349465a87a50e6e05ec47d81f527d2175442a432189e21f2c0fa878110aa242c62341b79c6a051c0368d1f08a61ecc0db83211a524ef4937432181aa189427881f510aa242c2a3415380da32d40a9931e857b051c17a806d03fa100c19082bd07a6244c864952b1a3e26b65d88d2900da16ac33b8d1919a6349430487ab0352552a489c2f508060c841e9814708a624243a681d900da294c4138cd287a721a40fe43219c6a07f417a806d07a60bd41908453121f145c2ed432185ea051c190898d2a564b1471a806d1a5201b40be8260921301b468f43219c6a051c0fe82f5121201b43c08797064234a2484c7cb03f923b65fb840719a522f603681471a3d0c86623891110b605f4036845312be07d40ed8a51185a11c419082b6880706ec0fe43f9880629ec1fc8a7c9133141c26c8567122623bc28f47e596e62d9cb2387370fc921a61469320909b52243e546398c72294a363c7810d8d100e201840f16691efe3ec8b54851b0f3c3e541fd9132213471f81fd258a1264a95828d0f7e21a457d90c91ae6351c6638a951ac521a63df8899028e38fc42681fd258a28cc24c952b051a11b423985ab1ae62bec6a38d0d07ea432425c81db0fb203644348d628f7f22644268e3f03fa4b1424c952b051a05f445e81bd033635cc6a387bf0b2e15f482348bd913238fc42681fd258a1264a95828d08a611b423983f51a8e210c0ed8d0c9133051c1468d5683fb0a340fe8a7091270fd4415c1db1055213671f806d051a34c2379c17b165113c62db806d02fa3bca146ce3f028e1bcc426952b258a126451987f3051a5c4c864856509e2182c6ad8d4b0a0e12e426c86f7293e4c8c665871f13590a363f981471c7e1bcc42692c5093254ac6ad8d4b15fe224c3cf828d1995224e229846d08e634441fa81db108521ce45e949490d3159c49788ef24a521360fe95309097066c3cf8070908712e4415c17d129a4964a3747bf95f61efc6b547e589b23a8a3dfccc702fe358c5108d4683fb4b140fe44258c4e051c15881ad226a07520fec7bf06be051c2298b7b146612642128d731aae5c4c06a87e5198e060c40e8bc508fe120c6868ceb03b607f49ea481d81aa13b40ec94a11ac6164c6a347e5828e1f946ab442586be1efc5bd8499028e28cc2298425093228cc57d8d57198e05f430680d503ea21549af890b20e2311c9e78ceb096e20742419744903b05f43ab8d4709da1504b0c8d62884b16ac1af814708da11cc57d8d731aae34341fa8d750fb2076c21288511a8e24bc38c8d628fd70ac40d685e522851efe1af849908a638e43df80d50fd61fcc665817103b2076c5e3847f1a211fee0ed81708fd70d7c71c87bf028e1f962398c0507e91f363f98cca8f7f051c3f98d5a8f6f051c5b647a581aa214447781f52c1a4d42379cd370de51d7e0368cf88997132ca1988988e9b01b45d84749ae3a1a6a317c10503b2034c31789d28de71fcc699463789b2185433c81a90f5218dc92d4147a196051a378c06d15c51bbe269908a828f54a40a3469b96f601b4698464f90022d8a2ffcb7300da34922edcbb100da2c1a0b0c16115f517663d29433295d051e337926d028d0f061fe83c08b4f034c45c45a586961cec484458d80da285a2a8c06d16cd151e3e68c4687e738d457243d382da34a217acb630ff62df20a3c66f0f32) (ReplayFast.packedGroup 6 0x79c1a38303015e02c45d983650b2e2e646af8bbc86cb0c840588a1e868f0c0c19081e7015e07f40a9846d08e605b424c85ab281615941b283470711100e0ec887e87130764a0585650cd60fd406c8a5b0b2e19dc69f8cfd0e3e141c3ec87ba86cb07f4a05856502a605b424c80af08e60c0c0f380b117660d1e1fa87cb0e3e036441a43038642079c0fe8153028e114c181836503b2298c96284990a2e502c2cb856515e235449fd84d919ba38f40848c7a8643079c0fe815308a60d1c190838903b2463442a890b258a12649ef8b1c87130d1c190857f03ce035409580af016207f40a98453258a126425c8b8d07122a445cc87cb27f61e045cf94410e3e1d4c1fa8f3308de2e9a1c4c1fd02a6051c239884d0e5a03dc43e8fee86430d1c0f381fd02a6051c22992c5093208e41b2838903b22bc465e93fb06424eda1c4c1e706ca0d1c0a981fd258a126411c8147146611b42398af11a020fd49fd89af06430c8466e43658162051c5db434783ce02bc0fe81530c4a114c962849906060d1c0ec882719ae4da43c0932d27f62baa1a3c0af01622eca181c0af028e34ea146d2c503fa054c0a38473109a268211cc0b1028e114c0408541176d079e05780b103fa054c0a381e704722d9c5b6926d0cbe4b1424c940b0aca285c5438b070b2e4fec5b987e5169a338c3d581a906c2078211cc239028e07f40a980af03ce2db4936865f258a1264a058565142e165c5b987e50e6e338cbb5847302fe2cfa11cc0af16cd079e3db81e702a607f49628499015e02c40a3845316ce2a1c583964721be1f2c3c08b1d120e22ec11c846f08e61efc5aa93fb167e077421b8373169908e609580f70e5a0fd4671834683cf1edc0fe815324da197c9628499025602bc058814708a62d9c5838081034a04bc237847316aa2cfc4a5817f10220e6ca00412f81ee1cb411c40af8e3207f40f380af025e54ac058814714c6282c5348a1f03b24fec52281a92bfa28da0f3c0af2a56285a057c1e7025e02c40fe814708a61c64057828d09da178c641428d88a602c438c81e703fa051c0a9812f015e54ac5488bbd0e6e0a345cc93fb173e3ccc5d3846f09520d92057d2c51466502c2b2871909ce2edc57880af03b25d7c39b817729d21342146c28d2ebd079e33b80b103fa054c0a38b6d28164b1493687190aca126432f8b0716e616ac28381050e6e548c47e890111e2581c1fa846f0f7e2d540ee863e825f0e240a981e7258a126409781bd2a56051c201819b0605100e0a9812f03ce54ac0a384731b710e260f3812f2a5619ac0588453143e0e24b768a3e871302c40fe815308a605b4277849886cb03dc39695d507e9079ea958a1703fa054c936865f2816159438c812f0162079a11ccce308060fd20f3cb0716e6069428381050e6e59840ee88f911722d52097c7b70162054c0a38453025e5814928865f0cda03f424c817d176e05460ec8bfa825f054c3db952b016207f4312814708a6298c6a88bb71a860414317941907ea03a42378d00816307f405881e7025e054457f412f82a60d9411c812f03ce02c49628499028e2bfc5398d4b1932109402980d509720d2c2548fd086cb079c058836515fd08e609781e7016207f40a992c50932502c2b28147151220ec15893210fea054403a8239095205dc50c975306960d945b48d531f9a1d648ef436583fa054499082b1258a502c2c988690bc9079e058815303fa114c0f3812e868f035c7f741e7a4da197c962849916fa2d740be860d01aa07d442a890b27be170a097c0b1028e356a058c15303fa4b1424c940b0c4a02c4a95898d025e0d1c0f3815107122aec5758af5155a060c1b2438980f20e220a8d40b107605441584389950e261c6f241e7825e07f40a992c50932120c058952b131a079c1a3838902fa06f40cd847906c21d2c0a384430972213483687612105110e2e08c7487131efc5b38b4d16e615245984347825e02c44c6807902a607f424186252816051c1a38547130a37945414347825e054c241814703ce2db466e8cbd270634020f3c47f02a504be058898d03fa054c936952b09064b1424c865f28161594312814708a611b4239812f068e079c543838907e9079e4c6807903cd0d1ea95940b0b7e20ec1588c371ab9079e4f4811115e104be2d5860d025e079c0be83f501b20c8c25c91f710860c96486863b0add0c8e63a82e919f9079e9628ce30fc904be5b686771aa231ec66e8d3b07ea340426c82a50f56069c0ed8915118a0c8a058c15309064b1424c8443025e02c40f38325148a28fc52d818323ee11fc48383471499079e058812f0886054c0fe814708a611b423981e710d2282a192c1470162298a0f3d2c503ce1262187ca2914960ba451841e794c6079c4498a4c8163110c0a3815303fa1894962849924da120c097830f28162d24058854701aa190c33d85a708fe0ac40d68053084a1fd425485570ab2047430187b104ca170425c8ff11fa20c947d945c19976335c43b8cfc8b4f2ab45668abb0e723ccc23f8ad88a8f31ec66e8cbd0e7211fc7998d008163110c229830f025e054c24192c50932051c0de817d0336169c237854702fa06f42e080811e3a02c41ae8da72079170665b8cd5270633ea2d3c0f717d20fd22a3c0d502fa18343ab81f51976335c5958854867b034c19e430f828e)) (q (ReplayFast.packedGroup 6 0x114c13f408d816205c4a95808f0292204c864814700e202bc09b8485258a1e7c24c84870e7e0c3c1b0846f011a0784ba2408d811a479c0c193a30ec22e8c48383bd11f63384a398cd683c31e0cb4e962b19761ea40d481e08293114c0478071016202bc24292c50f3e1264243819b0a9e052209bcd57090a4b1424c952b090e0c0c4098bf9180232f466e84150d8102be0588071258a12640a3846d08e602bc10381372e2615941fa8d0d05d2325209bc3f50e3e0fd439680d9026e2bea103c0b102e254ac2298147011e01c42368473015e081c40992c521be5c4c2b2872d09320fd4191873f02b20a1a103c3f5258a1264a958487090a081c5d38a91177e20aa103d2c52a5612640f3964b03b219e438f92c50932182c2d58a332a5612e4421820715ea2b343d4889883cf145c57540af816211b40388171258a1264a95808f090e051c22981e7176a33fc69c851715de02bc86481a91a9e26d463c41e782e2079c058808f090a4324236952b090e051c6808bb71a76354466e81a9136a31ea0f3c0b100e24b1424c808f090e051c2298af10dde2eda0b8c08f016201c422981e7258a189c3488307064205c4538848709322f1440e8cc682e30c8405892c5060e023c24280710932051c519834708de05c451f8a4d077a29120b8c0b108de023c243807108a603540b88b990ff62e9a0b8c1d902e207ec65694e7194d0d1e183830f861e11e2190c1471aae0c1c04780b100e24b1424c8487028e114c5db878b19790c3e047848101610c1e05881e70c4e1a442b28071258a12640a3846d08e60c1c2c990df06420fd439680d90e3e03dc7f784b911a20c3a191c0d90e3e3fbc25c8322860f051c03880b108e603dc39681e70c4e1a442b2808f090e114c1fa83472f0a58841838bb4868f02c4239814707ea01c407b872d0642036438f8fdf064f1f1c7fa4321828e298c0588473028e0fd403884a901a603dcaa941e7a58a079a183ca611a9e18bc61a41e7811e02c42438071028e114c24c81e70336121418383210a2e0524308432183361e7cba28a91064e2f12183c3031aad079e0f3814700e202c423980f70e5a307c1fa41e7816201c424c8147011e121c2298bb70a2e2bc2058c071011e079c024806d028e114c23a848b0162123418394670e660d1c9be90c9057a5c4c33685650bb607641b2806d196a34a40c1832086cb333c68d8d132a6e31a21a3d2c50bb601b465a8ae318de34a2183c06d060e4df486482bd2e2619b42b28859068e32cc68e8d171abe348a1a3c3891a3d0c1e246848b00da04fc2ed869b118201b465a8ae30c321bca058c07103ce11d4047814712120d1c05841e783ce1d2404741e78f7a079c183434780da06dc52941e786ca01c4036834703ce432415e97130aca0e2630585b70bfe08e468c8753025d079e1a381e700e2114c0ec806d14a603548c6858310ae20dcae98c6c86cb01c40f3845300da145c57141e78f7a079c183d2c510b1079e038806d03ce2ec44f7952b131a01c40a3890900da17fc5718a391a31079e038806d176201c4047814703ce0104b89806d060d079e038806d06ca30b42388347011e123c038806d03ce2b8a1b2c08f057e11da1a3c8bd00e10c9e3de817d051a2e4c83e4303864e0c0c57843278f7a2e541468a8c864301b42ff976b1a31079e038806d19f2076c66981e714a50c0e9e58cbc851b06f42db884a83cf069c2058194815f121466d408d997632fc37b808c80e30a340f380af011e051cb8e92c5093254ac03890c9167e2db45b38b7b0f061bdc0468b7280e34b143cf849903362cfc543807116f50a36047828d2e3a2dea146ca17011e193c2428487051a2d341818b55160e55040818b30860702bc59f428d8c9e22e405782bf08f2023c24082bf015e11ea11ccd291926346469286672ccd04be25c860909b22aca057c08f2e3a1edc96280af0932199c0a3847319c604bca958b7b16ce591c305857d0dee081cb0d8b72840f165c103412f828e079c239812f0f6d081e37b857d244249d20fec75d0802101458b41e7811e5c740574153ae3a023a058c48d0bb502be327869a811f051c0fe8153011e02bca0592c50932079c11c8d5b0162165c6658d5f1ac902c6057814702a6023c0f382391ab64b1424c80b103b229cc1038cca816302c40478bc68473079c0a981fd258a1264057940b0aca023c23982390b2e0a3425c86091aca0fd406c8388851b051c0478d5a8473023c53980af02a64b1424c81e7047212e427380d5051908e60a9847308da079c0a380af258a28cc0fe8499011e02c45dc8a650472340c61c8af3135e4fec42894b719bd079e04781e7028e02bc04780b108a6356c5e38a7309da359438c8d4a83cf54ac6a540af96fa023e22981e70606054c0fe92c509320d94057840303b2502c2b2834706420c9c2cb83d307ea11bc0478cbf15ea34140c193fb0fb247dc6708c2b120d023e39b8227011e060cbb943d38972036438f852311de23cc47d890b25ce47dc0c18cbe8713439c3e54327941628fc9fd8183148a47dc48389111176216c9ea968b11722932057c1fd2816114c05781e706420c0c1a38153258a12641b281d914b6165c2b2866b028e34fc65d85070e6e060c1c483f508de0c9cb768f3315d64fec66b43898cd603641e9436582a607f496284992816) (q (ReplayFast.packedGroup 6 0x1b41fc413f955e04fa202c12b19410ea61d48e668807001461943e78c5213721edc005162903be00280ee87af001441943d580e231221e9c2931b790f3e3d68e10879b00141eb43cb800a0f6a1cfc00507a90e26002847886f3001423d436b800a11d21b2c0051be10d360028e7e868f00149114007800a001a17dc00505f5061e0c38196867b17cc2b441d187ba0742191c393073d0c86988886e848f0d5c123431b800a118a0a3c1470a1d0c3e0028aa0860f179c3e843038bf21c5217cc53713710bde1698bd485d31ec445a42a7800a530a152c0051d2d0a1e37495e884c7147436942438726090a0fec06d03f9093e3ff8d0e845710241f3408f845619941fa8e4d1da63b447ca858b27fa24ac92e808f0f9508ae002847f003a11742fb422988ba00720f3c7f919dd078608485d882a734cc0368b7c826b06b4ba58262811f1e043cb808e800b01c409a80051a1611b40a4400580e200144d58071026a054c67480051ae211cc1fa81e716f1054e038813503c22be400281531da1078603880051da201c409a8b7908e60fd40028d7103c233a40f3cc910f561f6439c887283c301c409a8b7908a61ecc2418bc30a2e4c0c24c417186f205a209ac00500e226ac00280711da205c409a800508a605b40a984990c0e1fe45be8bc719de06a47ff84ad02ee162c2c28a732756352a0b8c00500e23b4409a81ad08e60fd4002862d10761fe45008b7d140604445398a770fea12a419e4135800a01c4768847307ea11b4002845303c21fe45be8aff1a222f1c332813502e221444298a5d1256513c9fe8cef0b0a4da43148d4a83c311cc1fa846d000a114c3fc8b7d15fe3444332813502e2214c49593fd0b1616142c0857514e6352c6ad936b2d5d05c60ed8d7503f22e946ad4153836256c41e7933a826b1e043cb8da9093104c603889aa800b001408cc06d093a01c471940b1a0de47742de91ea800b001472080b0811b08a445b842680bb5b2c693400580ba1214098805d011a11b4002817115b24c1424c846d08a62fcc5aa8ccd02322e9a098c05d090a04c402e800502e201c457c808d260a1264038845319d230445bc8119178504c602e848502e2017404693050932181c0028131159a2a445438ab90b0a58d45754131811a4c1424c847308a60fd4098813502a618a49dd88150f02422c71184a9069a42820b8c48700b9054e3308153169a08ac5b3415383ba06940f38085063504d628b8b188263114c5cf8b85160e069c20381db02a50176038813500ba05c46958adf02620a1c5d7413580ba114c098974915c62d8c2ed97350a2e34a2098c48f00bb01c46968ae303c2001422988ed19a62d8c0d393051a5204d40a9848d00b904662038130800b0014242800503c204641278071175e2b7c143d7351a4e114c1434119800a0784b9a824f2d96122c9eb811919f1093e247800483c305c4038824e82332b8c03884531c660784428885314ba24ac05993e50b0a2eaa002c005011a1f2c1e6879508e61ebc3e885e707ea04642548dd0823319fca338c850c8e196c5ec8118850f145c5af4005800a09fe0388d2c800b00140469305093211b4229827f0f961e042438ad916aa422c5d3427f811a1ebc60e93050932121c3e58781050e114c6d48b0316ce09fc583428795222a1c575964b03b2081a08cc4a91525001608c97490f5e01c467c84712dce0fd421f80010f9658d43c88795079a1d046e88d1506d6001488381590d2d09fe0ee82078b0a361a08cd74902322b8c982807108a6081c3c096cb1b5238ca103d30500e2114cbb28cd32d9638cc0d381e103b60c6c428885510a62974485892b289e2534a5e84e917550466ba48ae3260a01c408c87811c66114c0ed895f2d950466982807108a64eecbb296cb1c6617ac0f08853125652f4b518d1502325a020fdca7f15a22a2c2a58abe83c3076c4f94149829234b20b8c7bd0161054e9b9934713e505260368b78815f064c05740b1816204de0388e84816311cc1fa80b102a602c42428ceb16f611b468680711ade19940468453289e06a442f8a5d1ffe214c4948177135e29c49d58d470c1e1292058c07103ae1ffc04680b1090a12a4038813728d202841e582a0826f324467495c7182102c6038842100e229b4069846d1a16076c229848519d2513c42f8853270207ec3189495192102360468b7b00e2075a046c47307ea02c404681370292054e2438bc4826f04dc332846d08a6145c24c87ff1a1a256c2c085851aae0a9c6a341498ffe04de038842100e211b46858c91054a076c6b78453034a4f9c059863110be145c42984992c7e07ec6aa80cd054e19c46a286f7136a3584b1c82f92179023623983f5011a04dc57d408d826e0234236807114e235bc686858312dd04de239808d0a26036407b87ff0a261cb40388c8b1f3102be33884c8811b11cc1fa808d015e02c603880b0815f01c4749846d015e01c4210807108da342c0ed8d6f01a6114c09b8153054e052424c41539ade351437b85891f2e14d4882413788da0d4406984a9026d0526269895e826f0bdc7c640b1899a2be2057c58b12de1072047cc47093102360388d550ffe355a038c153016201c40b892c5093254ac0478147015e04dc046814921925c4c4098565198e351c6b187d31829052604680b1011e01c49628499090e) (ReplayFast.packedGroup 6 0xaec0c183b7090a592c6378fff08b62b621dbcc6f2d650e8624c82bb0306016c0068665099a162c24094bd1ad22e9a15dc2bb0902016c24c860707420dfe006837f09990e8623e82ba86ff21740f342bb87420aec02d84990c0e0dfc42e8ccc86ff0e8415d81d900b612641bf8c5d0b16279a1d0c4850576016c24c86830da217dc1bfd45d14ba24a41bf42bb857600342668e4108cd0aee15d83b703b2016c24c860708da06941d093e527b205f442f886110a64d7c261446d89025aca1dbc2bb00b6126430383b70742162c9f243b7876e2aea1f6c3f508ee32b21dbc00505761a0c02d84990c0e12ac1db817307da05f40d2933500fe533a1f6c49900b6181cb5984850b162ae456643b783b20fd4069847715b22c2c99a43a1925a4d7c4958853125229740ec817d034a5064ba397668577140c0068b990576016a0d0cbc5152206845cf8895034e21143d4824907d90aee0028683001a12ac00e8665099a2e9c242845d0b162e7c54883f5294e05ca0d0cbc503422a4202dc05b0902126427681830576181c00684cd0a1a1fe467781a91b063ffc1d083ad076e11b2286c47d00b513b615d805b095b1204b5a446da1aa4244b3c9040885f2ab456693b5153d0aee15d805b090213b215dc05b09021a0c7ca805b09021264286847d08da18b4230974b0b7e076430386650ff233bc0d4923b095a217c2b285750b0a497421782bb005635940898d4a88db016c24c850d08fa1fe4287848108fa06a43fc86072d66326455c88092d5616142368d6527e6352a287c48119dd143602d85038902031a266c7f9178d0aee10e8217063507ee575857b15e1016e266841d099a016c15d84990a061ebc242860703f62e443c08cad1b0606a466641fb8c0e00342868c6f183a07ea286c60719362ae42c28c1d1955140e266800d174d13ce23283f4899b016c15d84850932133419084ef85e2128c0c1845b228913362668e4100b5133602d82bb099a121426ec7ff09ba0bc4251818115f513760068b97151e21245ce44cd8576016c24c84850c0e003433286830762592ca4c84ad10be15d42c28853270211d440b8abb197e32ec51385d127e628fa23acacd272e329a1d8c00d1732181454842bb80b6126430382bb083a00345d38485199a2ae42c2963519f90aee341805b0932181c23b83f51c9a3a4c0068485143e291455c858505750c860068466857758d452d4151800a16fc726946904820c8209cc3b12071016e2fb84990576199434187f90ffe031c02d81391992060c6ce885110a62974495944f297a13342c28d49077e02ccaa3405b818e1fe4303866500b65ad40c195891b3a1e0442888532b624e7c52e892b289e52f452385852716336202dc0c70ff2181c33284f32d6a116cac48d9d0f021e14428885510a62974485892b289e4f3ca5e858508ea2ca42a08151082600d402d95bd0eb511d65678d4115d9031e3fc80c685771a0c23b83f50d0639347ca40c7978e0036006848d0575003600680c70ebd10be35686b30e8e2cb208ac1ad0229003634180c708520ba40068683018e05b474242bb818e11d2006c683018e10a400682e8822309248c5400d801a1ef40638dd4801b0444063806d0d360034b1a842e801b01b40638d2908f20aec49988390b0e00343168683000a007406381ad00da10bc9dd87810cc63c041a585a28223031c3418005003a0034036811114a50e7e9448435073d13261b5801c822310a4036869b1706116c3168cb513be0442063c487018d12961c882a6818f003423f81ad0d06137409584a509920d7425480c707ea0074069845d049e20ec7948a772b0113263418ed1001a1294255800509de027404a87f5035a1374241847f0d0218b4990877f2e06553c1a584c914460c2c4c844ef801a06b434192451da1129627684dd0906003423f81ad0c5a4c843fa84e9094a4d3443a834b099212a412196b48993423486290a121860e5c1ef84c8894b00340d684dd07ca126499081770b1612920c3c00f0036061a26ec4dd09db1a0c76844e98d022e0463e95dc89bb0034990883b090606b43418f952742576c38284d390ea2272268c62d0f221eb43e744cd8ff21ffc67644c98ff232a2127c7f9049d11de2018228811f16bc34a400d811e12340068487011d0036006868305d301b41b5801d168205c622d8cf8811f01b4217847f09065acc00696b50ff233bc4248d1080ef577412f85af05d1003604786831d0a023c23b8475091a123c3d7868300da19945718cf908f6316c30981db034e276c2c593e5125624b4981885324ba4d7cb65894d02fa170cbb381710a06070c3678077001911de23b808f1ba912de0368d2888f301b468c447788f211dc04787af096e4c0cb6544b780da123c66981a702fa132468f858111ce3b2478093611a3212dc3c0880f11d9132603684c90b0a15d468c936b2d9113260be84a5a7be3c0223dc06d19a511e6047847488ef023c3784179800a597a0b8c17902e111d6036842e88e72fcc6668d7d149911c620f840b17d911b667784071831118e6328bd11842314a1b8c3710799023e2438683011d04be2b3812e83d702fc0f544438a1a31fa21bc04d1bc5109e30493b8884b16dc60d43078be60c1a17cc2df05f11086002959c882b001493443e390ca25620efc00507c505c60ef817087f3)))) (q (q (ReplayFast.packedGroup 6 0x1eac3ec87390fd225a49cd974f01fa0ac21f6c2470c4e0fb40d684870fea13a422b8422895b59d424c4457881248f21f6c0bd173e02f412384090c4e19ec9be86432bba0fb45c74247894e075c05e80571786121c76840bd894e02f40b982018a06031e6088057163102f627780bd018e432c27040c7817a13bc2538a1516962d4c0d481dd21965c4c9628b6b0aca126459795fd02062dc4b2e871910c22d944758708817b13bc313867b094e13cc865937d258a190c24c95dd094606a420482010a1a11b4a2790a510c2115c45880d5291a091c7c880c718ea12b405e92508a1b102451b83ed84921be48c2420184020fb2279c4a709e5140e03884aa89e72d5450b8b3108da2d32277c4a709de075c02b8d6e89df075c0ec8e8d041e1ea464f44dd824a164c6ae44c382e612aa253c4a708fe130a253c4a709ba120471f84e19b0a29c226ec4a7090238fc3f98474898712040e044ada46a54fc0e644a7a1960222251ccdd18ba178c522447594e632642f18d5a87872f0c02d8b06849f093c1e144739ade342ca0a8ce8840b06948199247040911b69ce81030f91119e0d38a6d29de342a231c181178510ee9bd884488471fcc67742f18b3e227ca4141c9aa6a2a120d0c26703920bc40be843b0342076c211443b83b6108c50f42f183b6108c54841c78c1a05f41788809038d10be6888c6715b21834239442390122b3457d87a9085d07265268ba7199a0764133923b10c24d7c458842308c607242eb93b488472b5c9ce8aa687df36145e243ed949a2e9c68085e318cd0fae6858d7119d233149c18af88787547c684422d950e184c11643c1803a342c22d8cc48763157c2b084e125f10dc6aa38af8868b05bc1da41c7943e2e7c5c7807f034e2574a6481c685e333bc5138bc681530d0c0818f2701524002082c1050c6d02a605495ea85775ac45e1422d969a285c5be8b311afa2a1a107c4a319d107ee1a283571459075e0eb8b7a838307045e2416da09e43e40f88f9c823f047c62b416397c62f9437d8cb882a312b402b41298a7a39ec29f40c799064e746034057818e0034233816302a2031c02b81fb02da04a41789415094504a60a881db018e015c6ab8ceb198e513c0d4845b0af6217c6a388531aea46341fa812914e107ee3ff81fb00b6064c0b180c700ae355c67581a90af6351c9d5894914e107ee0b18151018e015c0b6c4a3289e297449487ff1aae36bc57d41638ffe031c3fc84851ae5054620e80c780b600340639305090a05445d38e41076105460638e4102a2016c0639305090a015c332964b2932217c429847502c6160406384852c961ebc02b862b183a07ea0b1ccbd03022bc20a8c0c7090a1ebc02b8d01199a06a42bd8c1d19f9031e2fb805b00ae058c063822d02da1dfc0ed96b503ce116ca27820f02a2217c3ec8a7310a646346ad422d818e058c11696b503ce0604b59422d818e058c02d86830f2e4c0c23b83cf0f4e0fd4210822d2c961a0c0f396b32bb6513c2038861266e22c40bb837107d5058e06393fb00b65cd4279408f8b02356a02bc0570576107202bc2bb02c6023c02b805b0ce2003462a83c10cfe0124a33878d0e6615dc4e88d050b16528c315878f17222b621e0c2bb0bed0c860d28d2e85770aec0b1808f00ae016c332832105e2121422d84a3282a513c0d48a5d1ffe24a40bb84a685770aec72083208743423c1cc90908643023cb5a845b00b6058c02b86650d060c840b180570d065b1421d86d08577023c0b1805700b6199427984852c96526452e8929128a0e8422d82bb2dda05dcb5243a1914a2aea190d2fd02ee108c3684163801a2e9c0068467011e00345cc845b0d06007402b846d099a0ec45cf8b9106e612a45c796ff015f0d2c861408f80ae016c341832109de05b4057819325fa3a3421d808e815f1a0c7688005003a11741fa84850946513c430935f116212ac0b98e8d100e4e7457d408f8ffe351a02bc057015e016c338800d0d063a4c7ca8c550cfe012424283cf0f1a519c3998a1f12ee29140ec94a3247629a46398c0a80af1a0c057808f00b600340b182f100ae10747688467090a128ca0a81a90786351a0b1c08f015e1a0c1d0836100b609f472084ab2d6a114c9fd81630bee054600684cd0d06079c1b981a921aa3ffc1fd817728d2576a057c05b011e18843418b89015e064c0a88e92811f0fbc2618665011e29345058693147d023e0478ad9195a184c0bd87f91a2212141e08ccc811f016c338800d09e619fc024878d090a13742798049090a592c0ec805b0cca31543d794672932217c429808f272e36744be8aad02ee4bf41e78aeb294615c457a408f9576271462886130c565aac2c28cbf197603ac04743a187120e841f644f38cca5ad434996b287df130c02d868307de3a4c9828f9489df107498285f687df016c0b687ff0ce22bec31585750b0a358c1f78d4689db121476844c3801a2e9c19083b108db1214266432180b6003419093050999015e2e5879d00ad0fbe30e84c1105d071626085cb07ce166c3c781c4876f006c1f743a189e6007215dcd9d08b621442118a5d289e317202dc2bb0932181c02d848108fa0dfa15dc3a105760e4c02d849908da0edc3c1841d2d5a121427743b78932016c15d846d0f02181c1db862d27764da41bf446d83065bd21dbc3a10932) (ReplayFast.packedGroup 6 0x48fc5e187390fe9034605780e8819f02bc034842908de11fc1008c3101d208146628ce914da35c45e18c91247e219c4b68863273620dc42f885310c2040c0ec87ab035227e44fa89fb13ee0d7415f834b0e72178cb4c83370fd23554151824b0c621f5c0678499079e080c3918d45062e1624b4b40cf830603440fb80cf055a2214405837502d10816074806900b6080c7ca837f0c1e5b12101d15b014e33443e586010b924b8a100ced1015f01a41ae80490902020c24394670efe080402b8cc519d229b46858c9106e602ba100ca17169a2de459f8b55160e2cc42c5837302060d2c80e938d2385020e2408083090e08042398bc28403015c1004083967e020c6624201969a2dec59f8b07282a2d520fdcb7918de2be20e8c35d1c9506ee1c596ff25c106be53d8b3508162cf20d0cd970fa105ce25984b109f1026604c9514828b0254445413580e201a41ae84aa823f004c20a40bd8f962b8413988d8815313345e140838902015a03fc7b1183901a6041806902e611f41004069810601a405e847d028a047c24180710da2015c7698f9500fe2f0c25480a8823f0514041847d017a01a4241811f258a12640d0817d035e01fc0e8841f0376070409a8c94835f05f430681c7143e5114a75933514c61e04a86885e83432f040b0411f8906015c1e08c911da23e54b9a84991da601fc6858bc328ba069408f8860828b02f40418069028a01c4074414588fa12ac241833916fa2a1c50b8b55160e2cc403f87f903ba30ec1888b7916ce1c645b94135834a01fc1a1810328322184431935f106e0c742568144823f4d7c18e40bd890a020e05e80710986068408f8135017a01a404181af03f64b1424c817d148a01fc0e8841f19d65114a058565085e33740ed84be83a33cac1029040835f020c0d08135017a101c5e9824903a206bc0e341d18cf649b4312886d2149071ea988a70810701a456681a1023e04d405e806902c2282c9629445281612645e9816115b22bfc57881db0fb21eac39c87e912ce2c2457a859315d61f2c04186fb0d8d068608f8135017a01a40d081c7258a126423f8b9f034a4cd4430935f063a01fc52241c780d202f409a811f0342101c962849908fe071a0d0c161288a11fc55a411f969a01a408f4135817a01a42438481258a126409a820303a25c74675847103410816ac993a683a312645138a1f03a2092444a4203959a1204243971d14162b6457d8aad08da2a4209acb4d090204d49628499090e101c101824903a2285a101ca0d1602278c5934135890e281453f8a7d14ea29e40d481dd08da040c542820324da218c323939b28ce1ccc59040bd817a05ccb8780c6817b02f409a81e719d106be0d78bd2817b02f409a80691da6324412481d11f2902f609a80bd00d208b402d85af0c3e5acc2038e2b2bba429412486d0826b120409a820519d10836254801c840b015c5a6413580d204d457c8c910492074453641af8492074209ac0690902015c08fca87142e388c0e840bd9da2121c034808903ae015c05e8bc315f2119c6b740bd80ae2e6c5648a4119ce0764102406980d205cc2818069017a11bc06340bd898601a605e93fb00d202f493686430cf618b4aee8e41023e126c2698c88823f02f4034820d1c8249b4321867b00e212ac31695dd0c92191ca059445057e11fc08f8135035e139c38c975f02ee1f2c40c83c908a20bb4177824318ba2e3c51b849518f5090e1218bb7173e2ef450f80d50492041c7ba42438e96128c23a8c730492177c80990111eea1cf413141af84865d7a09ac07128f204d426e81ae848701c4736862d0f960f2422882b3048618043e842438c5a0754b5e8045076e4d041da420d817a01a493686430cf618b4aee940b26560834121849b1912010415880451aba1c642f287cb07a22272121ce410179083623f8481142e2d345838b7d166206a43d581030e725d3c448939b261a25a431e8202835f5d2c736862d039a517c0ea818f278206bc01583c92bf104d6647947909ba0ed40e64069817a4fec03440e984122de203bc485041101a605e807700d211bc02b8d0b03b633a40028cc51a16114c3168c91049211543ec8d710efe22ca034c077017a03a41218349093203a46748a6d06ae090c1238d710f5619dc33485ab06925d2c4fd89f70c5a3244124873905762f0c23f81ad264220ec2748d0b031e13440ed87d907221fa44b3896924ba245c9cd8505049a2c841998d6101fa0a8c0348135041a133c2fe87b12e3619242af8d4d1a8a0e7c39186092d420bfc18d42bb911e48fa123d74b19d218b424093bb090e20546858791178632441c8945d0492040c43190a721464e6c198424399d233141fd82431ae20f043d5847f05763242121c481078103a602b805b09020d2419196b480ef2de45a680bd0c5a2cc4074800508de2cfc5aa83fb06e61dfcb7b8eb300ed03a65a680e904131fe45be40e9942e02f42c58481090e2d5458381dd0352090c6c38b3f0692126205ec0e902e602f42428503182503a605e84a7048e189c1048483090a38fc6868d73178a325453883ef28ba3b940748d62841302f4123814b00ea120c24283ed0fe608245e343ed890a38fa104ca7319321be42f18d5b04125902123ced1090a02f6123807109860fb467584a7017a091c1f68bc5090e1fd46868d7314e2)) (q (ReplayFast.packedGroup 6 0x3de00b80f7022e001400a807100d209447478ebd2ef6004400980470fee0574240829a82bb005c07b806904a23af4bbd80111d1e001400a80130fee011c48181df022e24d4254958500d20fd410c97050d9a0574505429bab0a3b4a128c0710f9608760448150843325ec10e8399043108768e28fd9058a468a10cc9a720c903de07b81df80d20fd42018481036300140388e1a830f1c7c66e40f782a2120403483f501ee08842548151022e01c423e86d102da0cec645913e81ef054421f807102a205ccaed84a9022e001400a806907ea1f5407b8187003311f400c41878952045c03483f50faa01c4074800526b20b040bd8ed282e712040a8416da1220fec0f34165883a342a0a8c0690711045e034872c81e30114b434015802a009e4ee806d130d008e10d82170a4e094200ac9c5022e05440348217004e00540118219043a0a640b280f10ffa055c0cb905b0eea0e8a0b2c21700d20fd435a821b0d4e1ca43ea4117822e054403483f50d721ad410b86af0d4e266c3f38640822f045c03489cb08fa0e220a8c4a9022f271408b806907ea00742328986822f271435c82170d4e087470594f881eb005c10d94e280f3138c08b92da803301a41b194690142006414f8079054103ce170912e804b0094055ccb5005301b459f4025804a2f9c0148cc701563314ab092c52a560f54a0590c9197a126465d81cd0aca32fc37d968c8157054459f40298f7a0d6c0128be70052329c2048b3f00d20fd403882ae805301dc1df81b10052331465d914300ea558496283d502ee32f424c92ad198d0096034836328d2028414f89c5003200a40128079ad761a7c132402980ee052c662402581420d8c1504019802e00640c3401f8842077cb6f8240802f05944ff802902ca01e425880170d660094352801f1366186c3988ee50b2e164c4de872713d625e44f280f301561df437b8f6880530c444ef8069005226cc35986a502e500a6014897905de277c03483f50d6e0594352879b0d661cbc4f580f501ae39947fe402985de277c03489b300e21adc0b286a50f3601e400b80290b2e4324a9c898905360664337941d02d90bbe4ef806907ea26cc0388079002e1acc35282ef0b2e54e414d8b2d0cde50743a7872f2f150bbe4bc89df00d20fd40b289ff13661acc3528729189e39944f580f501ae070e3e18fde82e71ca462741659366059403c859728150596177897f05e205cc0b2898902ee12c4036817d02f627644df89c282e725c4036897282cb0bc417780790cfa005c2d884b3003e0c6c03a80ab0c5205cc2b2859313f605943098685125a4d7c0e181a3034e180c3d9898300da272218dc2f10d661adc35d86ad0d4a2624036898b133a0bc417780790962005c01489252c2206644ea8f1f0b12275c2c78f2085e31a9403486b30e520bc435280690d66009415c801701e20914002978b07e90bc63598069004a0ae4352872900d2005c01280f10d2e0fd2177c2ef06360c74034862d00f21acc35280711dca140c39782f11e520c7ea2f915a863b0c6c03483f505de01e433e8da1002e1adc0148025003e26244fd8979139a016c00680d30692263c7c8838d138e06a47c7846507323ffa18dc9df062301b44c442f18d66009415c831885df005c012862d01e601e477289b285db14d497f42bb99ee33c425c8cf2856712041c4420b8cde1e6208ac20b0229098e2ba8632849b0b44804424b84963dcc173900c84970b8c1708f78848f091c17182e11f31091e7c382e7213504e609c904084030b0c7be85bd1f7d07ee16d82cf20c216f48cc41f5a16a40ec0df8f2483a33e847dd82851f8501de03b847d00ad07167c68f9305aa3e1a0ddc58b09f506062f08e01163d03462f092f3163d01f69fa897480f75e5cac08f1080d301a409582bf0402114c038800508de06040e880d11ae22f0c5bc89f713f633144fa89f91a1607640dd8ed30fb25bb40fd8ed102f64cd40d2866b166e126442f886112960714429938126be0ddc6a281f50872185c05c81c300fa01ea0ddc181040201c476893fb0375074624181ba838b03b433881c483770604100846f000a01c40688d7116f233146748d0b1e661ce436840d183020804237807101a10606242848704020014237807103762f0c5bc8cc519d2342c0c08af919223904100807108de342c0028cc519d22de45e1818115f20dcc229806906c235bc1ff9541115e074418f8f3128d106ee100846f000a01c402b81d716aa2c1c5a68b3f03ba091c5438ae907fa06ec454861f0931091e10080711c82075a121cab7194508b60ec9447266908262be86fb0d91023e31587f9011d081626083e6840749c432282f08403377c03441d180d20d84ae380c682d3101452a8a5f14b104d61ce83a907560e5482a40cfa9f656ba057c6cb1c3d020e37d8d4680d301a40e88135010602bc100816916f233145368d0b15f2033c9eb8d450406120c5e142038166491c19040cf819e3b420b4c0cf015e05a2100c083019e4fec768416980ae0822067c485010502be23e808380d20d7405780832e1e033c068c05701d1033e1f58b78810702bc24080830f5e121c60e80cf00ae33146748d0b08c62be2067ca17169a2de459f8b55150e2cc45838b670c260ff408185ce815f02bc06780d100ae33146748d0b1ae24f5479988c3261a) (q (ReplayFast.packedGroup 6 0x1663de80211da100963ac8f64804301a401095290e590086a95850300b21d2c1b1807100d20fd404180250b3a19bc3aa8bcb004248b417182d1014100860108886814345948dc927b019204a2012c083004a140c02c874b00d20fd45e580a122261c7c3f98d568107020ca95850300b21d2c1b1806907ea502ca22815b1796444c38f8d3b1802021479b40838a0601643a58025003201a41fa8af517962bfc3f98afb288a1cb46148082814335946ad8bcb0e3e03ea041c0fb15e101669628059249a080a02cc597281600942818363258a126400c806907ea016439680a1018a352c37b808318061be40418d5a818b305c57e8d5904123522050c0690a06165c96280590e5a502c1b183f50fe630540108d471aae020e2be871f245100960128597281638fa012c5030e9654a4041952b004a00640348ce30e5a38fca05815b16621ce47b78a87010a2d9a02cd2631bb24ae402c40838a060d8c58c4025aa564b1424c801915121834281836316360ce403483f516d2021437d952916de354c333857d0e3e13d447488eb11e2251c28f87770a0a1ccc599859729761a42010c6f901050066010836300d20fd400c84030955006601080a106c60a6425580050031008601080c5258a126458c952b258a558486f80690e5a01c4255971302b20092062c0c50042576a062c02100d203143968481018e54ac962937d0a06126486f97132192191c0ad878902b21fc40e680250e6605dc5888b0f2ed62c4a062c4812ac20084063409b80d20acc255403d887e10f44664025aac254ac1b1802100d20fd46008bfd0e3e0364638402180d20fd4133816d05b200f4012862d27f211840ea945f039a09740d58221021e052c11e80c5002e01a41fa810f05c209b4072809b0041031600b823d00d20fd401e80250c5a11840e693f904ce09740ea81ab28be088416c810f029609b407280c5059e09ac38892ed278109b6353965a84d73cec88b8277225108f603483f5007a00943168461039a4fe4133825d03aa06aca2f822105b2043c396814b84d608f4025814b05ce453c89182771e8509ae171826d1ec209ac7a6426d850609b48c3423d802e09bc13d8277229e0c14168823d225109ee00b912305ce0b44062823d222d09be00b8f4305ce0b440628f3b047b086c9fb4221981e20820a5c0c505c63c541418fde818b3c3c7cf82771f49009601e82d902da099c062802505f6053c0a581650c4e577444e416580d20fd400e8ed103ae120422e8164829f179c2fa81d4804b053c034872d2ac200920a7c14f004b0b64012414f818a0b640b6806907ea5c4c0ac8246818b0b64133806907ea031402685bf2ad608f4bc540c580d2099c01e82d902da0fd412086a10db21b74a2f814b1286053c0ac9713018a07460eb847702c9052e0a584ec829f053c0e8822124123f7417391fa84431d8c13d8f6083a346143b19186829f07441478277029d07460e882791e4507467b68f6505ce0b447898d9b1ea1053e8c4918f05ce0b447da8d9b22dd049e0939163059246da093c2e305a244ba012c06907ea00740eb84650049026e142826f1f6100861338fe71f563f74164826b03a200847da40658536393a01ec16d02b6055416c826700d20fd4b89803d00ca091cbc580690112125a032c26702da01a46b692e51436227201ec16d02b65c4c0a7809b0146055416c806907ea3ca41108f71007a1caca258c450e1e158425a8de8807b05b416c80a30136056cb8982210c5a053c0aa80690f961f4430092f1086a01941f28671024e00f2032c62d0fa217e42f98f710136028c03286450659019600b87cb014618b43e892f1086a3dc429f872903421ad4388974b00c908860348f29029e056c0aa83f50aa600740648f2f07620a6c25a82210a8619c416a429b85360b8c1738fa885b312a40b642d5a8ea1f2a110c15517e106c60d8915505b247520d8c1b105aa0b8c8f141b1a2c60b7489e416d8956099c034830f00e20fd4019838908fa120421f81b10bba08840b683fb19d10606034818107e90c2e22f8b62860b0b8c1738fa485832a5c1fd840d08262b02062d3c10189097e6458b7900d201b469640bd817a0b0430f801704be1b5405e8005002a1e3c182870b1bf61af2182c03300e226ac01996cf06d5097e188803306f20c2c1d2836a827304e412f83af12c9097e87683bb21210946128834f0741094681f9041072e40e209cc139209d02f6128831100660de4185830506d60014038848b074a5ae43cf86ab2e1a097c05e8eee862300cc00280710622066c6d9803300e20c744d5803300e21ebc742431d806601c43e88e8486373d0448f43118582187c01982f980e23d043e842c1806604da128c071006626aa10ece9d27c637fa01ec5af25161b54aaa85c505f22f62019c4a90622054410e80692516001412896b90c3e03dc338807d06ca3dc439487110e1a1c2c1608071088200cc36885cd07d200f454d82a12bb50c46128806925160014b5c821d1ee21ca438884a90c3e001403480f70ce201f446442f98bf21f42178d3012782066a10ec07104390bbe17f82911be90b0600b92e50e521ad43858c8c853f44cc1708fc68537457c1708ff2848f091c31a40f781ee01a41c483f5087e00020aec15d05360e6417c9060853728247dc415d934e0b1c16983991f95) (ReplayFast.packedGroup 6 0x562c3e38c6a864f0c9c7dd82d11fbd0c9e19d82d1064d0cee3e38fc285cb486c8fd87c1240109eebc0977f140e30a47f4426b81920cec974826a838b077c172827b038a077c0ba8c59069e0d2c1d480b100521264658427b886a09ec5f381df086e2aec59f845d055e32b4203847d194d10de0ef8888886b09ec00c826e81e703cc7e142e583be0b94181978a85cb077c03d424b84960b9220fc3a30d4648da12ad1f728262a72108c21104a90f0e1c985ac876f0f0c2ed41058ae60412157c2af00d1028e051964e86171194185413588a604d21d0c3b700d102461d0806880f3024403c441b890200821edc3db0029104e1348068835717e40d5440f8e6a299c50e81091469100e036849d0d36106c58c43b1818a144404143af9c3a0df61be82c305a23a921bece99058e3b7a1bdc49f06e2104c20f869a86e3127c5fb436b88f22d9a199c12b1cb231cc32542d780e600aa166d23906f105be038844f29f2066c0b7955084fb01c44db42199d36086489482e3234d086616482d1229d08167248e1d1dbe0b3472a41c5840a071416d82d6840b071486382e12119002e440884f06f60df4005869905590576180800502ba08144b096bf0d620dfc0ef8333081e0862102c27d000a0d3c180820486cf3afc1cc8e0e84fb05741d7800506fe0da418089950f3e569c127840306e20d9c13e848108fa0daa1b8c01103be09a410c436b83be01c41b5415d849e103c36e871d075e0c040ef800506fe057415c834f00e201dc4ca96d313fa0ec2102c9fd04090dae1b58370882335e46bd865c875f00141bf83af12f6103e21f8402879336dc48c8ece875f0c04002834f000a0f24bc083af13fa5ae21e4c0052b4e0cca102c0f7049d03ae102843501d605b21cbc06d0822103c542436b87fa193218dc4a9049d05ee034836b091610da094c00502f604a49fd82f9a0f60f24262417b823201c40348d2d00d22b8c17c81df02f619942298069185e2ec217cc06916c508be70b8e2b072e389a094c0bd00d20be414d86dd045e0c6c31681452ebe2784034836b0c5a001400a80fb22b606842e3812886370c6c09887af123e077c08c822309110c6e00280710636066a17cc069088a115430f82f888ab077c002819b04a1111631693e1086d01ae035954e888709440ef44399cfa099206fc03b00d24a9c2de88e5105a037c0368b391a4d10de0388069135510d63c785ca817b02f40ef442f939e00140008d9b0d420cf44e781df0002094422283748847011c60782448317062c015441d84925d3220ac07116f1077e0ef8415000a32d20a8c15106d510560368005167d104e3788a80881b11ac0368468880b1b6497743ff8db20fd21fdc6cb258d0afe22e8d0a84030afc100401f857e007a1fac2bf257109b615f826c87df0afcabe407d857e01f2068c2bf01a1039e07383f480d301a41fa417982f20fd21f6c2bf18c10fae15f92e487d30afc95843e7857e1bb21f2c2bf1e510f5e15f8f3c87ab0afc56343c1857e397a1dfc2bf1bb50eee15f8df483d70afc0f543b7857e110a1d8c2bf19150ebe15f928a87530afc56a43a3857e5aea1d0c2bf086d0e7e15f942e873b0afc5154175857e05d20a3c14707e9080e10183f4871b0afc5ec41cb857e072a07cc2bf01f103be07783f487170afc36d4389857e55ea1bfc2bf12050de615f94e486ef0afc4914375857e38021b9c2bf12c50da615f977a86cf0afc1eb4361857e4baa1aec2bf28950d6e15f8b8a869f0afc9fa434b857e560a19ec2bf29590cee15f96ee866f0afcb8240c9857e032219ac2bf2a250cce15f92ec86630afca82432d857e24c2191c2bf2a49038e07183f486430afc24b431d857e55da188c2bf0e410c3e15f9486861b0afc76a4309857e5572181c2bf2ad50c0615f8ebc85ff0afc9ac42fd857e4b52179c2bf24650bae15f927a85b30afc93c42d5857e24d215cc2bf25310ad618683f485670c041fa422f845e0fd2122c2bf04890a6e17e83f485330c241fa428f85e60fd2142c2ff07e90a0e17583f4847f0afc11f4241857e090213dc2bf06cd09be15f836884d70afc15a4269857e0ae212ec72507e9093e15f8378845b493444f94d281db03b41fa41f9878e0f140fc4229891a26aa0f1c1e3005508060aa92b08387070c7fe4133837e3dea08ac06907ea0074127845d026502c608a80b105b60b747f78ffd0b7a3e0a0fdcdc911960b3c85c903b0b7a43020fccadd03f2474413482c520c616f48d440b181620b9c64041f983f608046404115a3a209a416f907f241a16f490f40cd819a00846b840cd822a08a4010825d1ade1ce4066863112d611f467440cd8032008457c933510c64e6c03483f5067e07e42298465198a09ac11680cd059e0cd407e81091ac21644284969f0762376495c978a84d705dc0be826a83f34cd442f885303b2145c0fc96ed09322e943cb8cc484d75da424c41158042045412ec02101d108a601080e900422f0c010847f022b01a41fa83890452342a00bc0170229039e00b80e6847b005cab14221802e1572104c0171551080e00b8722831b005c0c641ab802e0cf20b6c017108d052e00b87f68253005c181410f802e234a075c01701d5038e00b80e281f7005c95b40e5802e528a063c01726b5031600b87e08143005c9324083802e1af2015c0170055))))) (q (q (q (ReplayFast.packedGroup 6 0x14743b18eea81bf3bc46e587070d96147400482f7043a0a0c70e40b18162067440180dd01be0b9c6e5419d8b5e2dda058c5af05be037c24c80b081bf200c06e82e701b7368c2de8dbe816316bc25b40298b5e17cc2f380db033a3bd4163804700520cd4198842301be077c05840df87920a6414a8da30766372a014c0db0052089470e80bd0f4201c477a80de805316cc2d785f30bce3d7c06d8ef500d20b1c02380030b5e17cc2f382c52b9a029c05287cf005221644018351167e32bc2788a3b1b4500a6014839706a23b0a16fce131b9607c477342c59dea0b1406d819d05be1d9c71d40b1816221621a8c3511c260eac76b4351875a0ee47024329ac6e235216fc5af1bfe3a646d8821d1d5a0ee40f88b3a858f179c2f884fe85330f2470783b31e110a5638e82df079237fc1d98eac8463368c6e583a71b6906762f885e7033a13fa057cda51c7638c47168df9017207c4057419d8be2179c186829709f201a40ad836c81bf369471d8e310a3a037a06dc5f10bce39fc06d8285061a13fa06dc0030be2179c06d806907de13fc052977e81b717c42f384ff2a12000c2f885e709f2055cbbf8299033a08c49f585af0be6179c16280db0f9e0a549e683592a0506762f885e709f2055c001977f053257dc06d9509053257dc16282950b5e17cc2f387d10339036e2d78dff1d32087406d42c58b5e3b747068f031dd60ee478642958ece3c220ced4812799036e75683b91981000e10b85af0b6a17c42f382370b36000c06d8295009a54241bf83ef09fe137c18680a7005606740608e1d058a126412042c581ba0b1c10e429581b6000c32885f10c86179c2a28331008e13fa06dc0030ca217c432185e7000a0a542a284ff1ada03bc06d4295846e14d414a8005000616642cd84e70be2179c27f82c519860eba162c005072617cc2f395ed052e0dbc3e8801d058a0b4470e893b1da10b167768f09027a25447074295800a000c11b859b0b5e16d42f885e700a2066414a82c50a6a0ebc27f80a704dd0b1614a8e1d0006001432885f10c86179c2a280ef1ada13fa14ac5b500a216bc0cc8003046e166c32885f10c86179c6618545194a0862144c0ef1c3904b62f985f507ee372c6db8db11b6a36ac6e083df0f8a0d4452140ef81de36ec1618db081df0b3c1628e98806b1f3c7424003806a3bd43288643000615142d785b3006a5ae40868e1d046e166428980df8b5e36947188e431bf202e406f40358ca2190c00185450566043403482370b32166c27385f10bea179c07780351d0a4cec09684fe806b16bc2da85f303320f449e08e84806301b40068d2c8007144c27382170b6a17d40738031012e4984034828f1c3a0a6414282b50b5e16d42f885f30bea179cab483c51eae0a240018e9f1db2364c01a8ec480071b2c00142899d4a3b3c6cc8edf006b0a241b840038e060fec49e893f1102237c25d8003006a0ab46c8842b1b1900c61478e1d056a01a411b859b0a26139c2d785b52cc604b471d8e311bf2360436580310976238c4a083fa825b38c428982170b5e16d402381991c6e37e4362803f0976236c440812d052a0ad466182851cba38ec70e8e21179e373a14ace310a26194432185451b4a02f40868e2d1c3a07c46b3412d8ca2190c1208545025a001419842378be2179c27c41198b5e08dc02a80510466046424c93eb08ad04661198051009a053c08c422380522ac208cc5af1b4a38a46fc81191c5a07c41d58b3e8233077c08c8222825b16bc2f885e71b4a38b417382cf05b638ec70e8e210db20a1c47a95c31b02373c0968d811c6217c42f38e3709fe13ac14a42418b5e5dfc2898241009a330c237830f1c3a135436c95091b9e38c40028e2d058638846b682ef1c6e36041948e188483093c2338365048238b2233c46708df330c0008e3a8273179c3218e890d1204e400e8e1505920d9673d8e1c8273077c1b2834d02710b965bd8b4d08162a1a0fcc00503f2095a170c2e506960b845e487c30f8e459a14fc29f181911b6bc38f9b0eb21c0214fc29f059e0b247d7446b9c3a0b3c6d244698fde5a9a0b1c4692cc64fb41e584fd02c511a61c994f9259a113a233ce3b1c2a0b8c71644638b1e498c39889f080f701ec0344333866631cc50f44618002561222fd78b00d1115e7188df90b7a390a079c0f3242d115676782791cf111362038186883743ac87182e71f210ea687590af04ee3cd216bc5f50be216d416b438ba3f2481c171914a849b406c72982e304990cee722833b05a20b8c896433ba36a0b248af43239e760b447a1424d849a406a182cff3059e46d2165c9b700d109061648e1484331b64028824081e703cc7e182e7236d03ce16882cf1fe9008e0798023067601a4165806900e224ec08b821885970084bbf427d84fa01a2079c33b00d201c408b830518ed020e16580f3059e1152011c06900e2008c034977f00d201c420d97810301008e0118bdf04ae0e2c19187110752020a21bd1bb243a0b248b443759ff648741709168867701a4038844d00421204bc0833b06ea10da226c0692f02113222ac2c91f55113603480712efe0cea064c0c9089a09aa21bc7c7024f049c72d434b86963fe43e18fdc86971f044d1433b86960cea21ac2e5064e0b9c16791bc87531b544c9434b979a1f1c182c3051fbe0b848a7433b979a) (ReplayFast.packedGroup 6 0xc0148393000a00e41e2806300d23d5c057812d02ae038474e8e991d22053428e8db1051e3874228842b19f22fcc20684010016231a0a6cd1f00da2db2070c4e7000600a41c9800500720f140318f57015e04b40ab806901c20a3c70e814d02ab2fdc0368b18829b01a4145816702aa053475d4167893e38b2070c4e702ce01b424f8ed91b761474b1980e082cf347c5fb828b1dd614746e0415780d23b0c74a8ec51d62053470e828f1b6e147468f8c0100da0d4c070414d80d2195432982a30856114467c8bf3081a0d0415488c6825b02bc031812d1c3a043475280291d9e001476f849f1eae01a45fb828b1df504b60148039078a04b41ee80af00c600141c98157029a38a20abce991d2210ac00588c7081905363298655005200e41e28005054611440318f57029a38b20aac1551db90536034849f029a3aec0aac28b17ed053624f806902a904b6057802900c601a401c83c5000a1954329814d1c3a114409682b51dbe3a947678ebf093e05562158cf8829b02bc01480631eae01a401c83c5000a043476f8ea51d9e3afc24f814d1e9639e20a6c5f10bce1c1427f412d800600a401c83d1078a018c7ab80af025a0a8c6ca85f10bce13fcadb8956825b001403485f30bce1f3c0a681fd02aa04b474c415583da2fda0a6c6530caa0a8c2288ec31d2a3b2c7588e71085609d45f9412d8ca6195400282a308a23a44bb8842b08f62d0a08dc06d199d042e75b8e7508563d6a080cdb7016a3b1207fc1fd0d3602ee5fb840919a502be2f885e709f213fc0ad802900c63d5c034836c81430f7c3e28cea80c717c42f380a109fe35b405085e70be200a401c83d109fe0a5c2f987cf000a000c057806305ce0b4c76c8ee71d863b7470e851d0f8a4a145ff82791ce5018e01480a100c6001476f80bb00be4a1470e40bb805200e476783c51d7e39e41ef85f30bea0fdc1e885f10bce13fc3e7813d1df60a5c22a8bea815f00a401c80050142018c1e280030be617d46dd8db51b6e371402f8e1d250a0fdc6d583df030d0286031803900520014050821900ce36ec052cdc505ba36c2050c5f30bce00a401c83d10f9e17c427f800500c603bc70e83c5000608d40528293025a019c0a681b480cf019c0e98e9880cf0b6c1738ea480c7000c2f885e709fe13e40ab977e807317c42f3803909fd017e16882cf1b8900e6033802900720f1c00283930caa194c02f8d6d1d2a37fc74e8e991d2200fc0318f57021a0ad470e84511b62024e21581f101c5018e0148039078e019c02f8d6d1d22001474c86dd0006085c32a85f10be617d41df82931cd60fdcbb8835d1d521bd40da80a11c3a10ac1958c5280bf019c01c86dd0052001402f835b1d323a941d782e7033a36c202fc067005200e41e386dd000a0e4c00184e700d23d5c049805f1c3a0a0c0ce8e951bfe3a747488ea51b6207c401b851d0e0e2c445ac88e1083221040c2405f89ce00a400280390dba019c7ab8093078e0e4c10b86550ca616a410982a308a202bcac68e5d1d2a37fc6bb8e9d1d223a946ee8167007e12bc21586cb01765c4444288a111be202c4908381097a12ec031805f07c21dec2dd85b90a2a24740f780e2815f001427380ae81c701a45a78b0d083210040c2800b107902d6365851d05ee1c1a049ce99050a23d40578e1c80cf00a401c83c7000a0e4c10b86550ca616d419c82c701c638742288155043a0df47ab8093067208741be80691106019c7068e051c0610ac07f4067842e397403380b502363aea05ac0690be217cc2fa85e7085602d46f580ff070902d6215806929fe2214450869d124202d407f810b1ce102d676583df1ced019e03482171cba011c2da85f100ce0f4c01581bd02023bac7658ebb1bd612bc01f849f085602d452441018202046e3b38ebe820301a42f885f30bea179c21582b701fe3b141c284af007e02d207fc49f05162fba05ac167016a01a410994ff110a228441f880b1242061407f810107ba01b45d08cf516fe046a10ec2171cba084c15a871b05860a4c7038ed91dba3ad46f38e73007e12bc0b380bb043e042a0aac6530caa00a401c83c7000a038c2288e1d00120ce40018db51b6e037c18b80ef0856127c08b8f57052a2fba071c2c70052002401c86dd000617c42f9819d01c637140da810d077e0a4c0a6c35d0de9038e3b38dc0807305340718039033a38747568029000a3b9c16182b51e121d9c781414d8072000c2f885e7050a13fc0aa977e81c700e40ce8029000a000c27380e3043a37fc74e86bf007e239441282c5075e5dfc38d812b046e099c052814d1b12225c6ee42c580d237fc1c985af1a5220044a840e38072067470e8029000a0b1476c82c308ae038a14cd48105320d5c5fb42c5805200147168039033a387416182b501c603742de87671c190a66512835514a506760018ee081c700a47ab819c8127024c071419d80d216bc25b832881b716bc24c84b716ed00e62f385f109fe00a401c8d6d0532067410e80db0012372a14cc029007235b40018117000a16bc16f80db096d0a560048db70516370206fc00514dd036e10e800901b500e60148005000616bc058806901be01b416f8d291a3e036c2d7806d1a52002410e80d50072056c52942259b8a3b7c0f88e0e81bf16bc5bb8029000a02c427380dd01be036c00180dd16da)) (q (ReplayFast.packedGroup 6 0x368c6da803f08560aec03680e2810b194432185af00064a2401c85450caa194c80180a105060a6c70e8451010a36fc6db8dbb1b4636d4208842b037e2b4a042c0390ca2190c2d7800325121514050829b00aa1e0432a86530506114470e90030be617d41fb80a3010a38246c981bf1d8902161418e1d00d216bc00192890a3a02d40428f57014a0fe40f940858b5e029c5888b59168e02142008d8e814f01b4519817d199e4c745fa40a38c8601a480186510b5e000c94485450146088c7ab80a70a3a2a0c0368ada814f3b6475b8d931cea3b142158277153102967628d8f1d9613ac08040a38dba0e4c9f540a1a00617cc2fa83f70b5e000c94480a103be028c7628db71b1e3814765851d09d605fc57340a381460ff405380a51b69029e1cc83df1bf902962d7800325123adc6c68ebb0a3a13ac57340a38b5e000c94480a3014a05fc1cc8aa51d6d02962d78003251238247068d7f0a3a13ac66a40a38b5e000c9448dbf1b4605fc55240a1a00617cc2fa83f70caa194c328864300ce01cc04c83df0142395c1738da3037e1042050c5af00064a2453e8ac5154a03646df40999b6e0b9c76140739d6a0b9c6da40679ce60b9c6d54039842e1954329804d050a00e403380a300e610bc22892850182021e1b082d680e700e403380a3200616bc00192890be617d47768ecf1c1e3afc06e8efb1b321b7427581bf05de0fdc0438e7880cf0a1402682170caa194c2da85f10bea0d342288067250a0304350802b06b60d840394039850a028470e8099069a0c0401c82d1069a38b201cc5f30bce1f3c0508e1d1d7e04f401c8ede8133028470e8285009a16bc00192890146400c0528eed1d9e383c75f80dd1df636641b484eb037e02642158ad0814b0a1421782d10131028e14295ed079a0c32050c285009a085c94280c1124e0cdc350835b05ad02662d78003251217cc2fa8ec310063b6475a8edd0dba57b417790031b22395c1fb8e7309d6021e1ef8ac280cf19543298d9b08a1018e18182b280ab190c32a85af00064a2432986510a8a02c403482831c3a114402a405f88562d4202ac5af00064a2402f806d1a3e34a467c8c9300a9017e2d7800325122ddcb238b5500ab200c2158eb6806b017c76f82d31b7500266e582e71e11000e00185af001200141a7806900e21b7c2d985f30bce1e8c01a400bac8a5d0c5294009801216bc00186df0b6617cc2f38086801316bc00195e90be217cc2f3800b00121f3c02a806300d2019c050850080cf002c00485f30bce1f3c02a864300c601a42d780032bd2085c32885b509ee150c72e828501ce06e404b85f30bce1f3c8f9876506f6100c0574063800616bcaf486df0be2179c1a782eb078a0e0c04c80631c3a0ebc1ad8f470a02017c2cc820d0991018e001834f0b5e57a432886431986150c2cc806300ce029406f406382ca206a02ac009001616bc00185f10bce0a1c031834f00aa0e0c19640638b5e000caf480690bce17cc3e7924d1d0901562d78e1d075e1354077400980165adc1e280030b5e17c42f985f50bce1f3c00482eb28c2015476580631d2a0a1c3b18ece80c73b0c2d782dd00c6135476740998be2179c2cd95fa80ab000c2d795e905ca216402a869b00b649346b74055800616bcaf4962d0052016c02a817d249a2be202ace130f8a3832014ccd308162b8a004c5f30bce1f3c00596b700d23d5c34d8009080602ea004c5af000657a42f3800b2d6e0f142f880091d2a0a1c07040098b5e0ce40048db709aa14c48f9400b8b5e000caf4800b013214bc0148ecb0ee63b1a014c5f10bce000c2d795e9013214bc01480550a0217cc3e7806901fe01a47ab80a7027d01562d780032bd200a404c82170b66080c034800b00aa16d42f885f30bea0fdc12c880d079a0a64051819881330264070cecf0ec63b2a04cc5af000657a401480690ca217cc32185e70132150c3e780a18b323a1204cc653005201a40058655051e38742288099093e33e42158e24813316bc00195e90a62002c0508ede8053002c19c80030b5e57a404c806700520b746dd853101431db476d409980060d3c1e682eb00aa16bcaf485b50be2179c2978501014e0662031cec305b636da014c00305d60ce402a85af2bd2085c2da85e7075e019c0318dc48017000c2d785f10be617d42f3802900160bac96b8099050e0a447678ebf027a0fdc0708e788133000c014800b05d6099c1a7839309ce16bc7568e951d223a943bc84d501de38740da86e31d421f1436186fd25521e1a005c6550ca601a404c8ead1d2a3a647488ea5075a043470e8451085632b467c840d1eae231c5f98401001502662d786530caa17c42f985e7050e0a0c76f8ebf1c3a11443e7813d007310ac68640298b5e000caf486510be6179c38e80291d863a5404c80690071026600186df05ce0d6c7a38db6805316bc00195e90dbe17c42f985f50bce00a417592d701320d6c1488f470a020fdc2cc80a105ce0072050cdcb1b6a37040508daa81c30f7c675409980060bac38e80550b5e57a410b85b50bce0ebc0338db100c714c40608099005500a638e802900d2018c057cead0be6179c3e78ea10f8a34c2031c0690b5e000caf486510be6179c01c402980d21c7400185af2bd219442f985e7005200e61428283028e00d2014c4a11d31000e27386550ca6) (q (ReplayFast.packedGroup 6 0x3543358df323ee12e4192408581aa1834067408381aa2af43b5825480f70a7c3ac808280e7176c03981b71a3d01ce0ec835f0c4a01b49268ee51a3217fc2658c6c80cf035439b85250ed62662031d24d27ba163c398947680c30d541ab8a5280ab14d4bc0403f8cae191c40f8ef8806f10dc01b82d105c644ca01dc32305c60b247a94039809a0de41b09598806f39bc21b40018002057a017c4eb126e24e446e882312a6035c017401f806e007c2f68e47022d00de2408039006e007c2fe85f30bda121c034971d00e219fc0c0803b05b20cdc135893b063a158c337824b0046103a01dc06900e20c64723977e8073007c2f68e470902007c2f68069006e5dfc3dc87b50bfa121cb8e8071258a12ac34686912bd211a4322803b052e13fca2f85a10ac651e419b8c8f033200e201dc0692efe01c402a4037803e17b43dc87b500d25c740388503258a0d8c34584810d22045c01b815b007600fc02ac3212f1500fe03884210786071201dd5910f36375c36e8318803f007c01d9529022e01c4350805500d200fc36e89b6807f00eca9481170a0654acb8e8363090a4b1400c801f0d461204034803f28f61b8407c839d094a0fba01fc01f007601c4a9481170d42015422f403b803e1a8402a803f04fa00fc038801f0d420154034803b2f1500e60348071007100ee034803b21965dfa01dc01f0a064b1424286a3090200ec034405fa06a40b416890188077000cb8e867f2efe3ce41bb866f072248e401d804880ab12046eb8068807f1204034832d003e1b5408b9631249a432c36c86d700d25c74038803f04ae466c1ea83770a6a31340b1403f803e1b6436a81172c6219bc8658481090e5c7401f811700d219fc1bb852d027207acb31865d054a012201fc01f0db201c403d401f80d2007c01f826d00e2085c10d806907ae0c6201fc019258a0f6a00fc071003e12aa01dd595054d007e0348055003e19bc01d803f00be0bbc104868c807f1fb400f803b00d2000c337803f00aa01c433f952900d20b3422f405fa49a1fc477c92c5251100ee01f806900aa01c401d831880ab4bbc1fa87dd0fe100ee00f866f007e121c03480712a521a3c2c78535024a0ccc126401f803e045c038803f0595007e01d801e807f1204034831d078100ee03483bb06c65dfa00fc03f0c361204034971d00761fc424287db0f36012400f8291041100ee240803a807f1204034868d0d22191c3f88037007701c4034831d022e5e2a01cc1cd08c209ec503832715f500de0ac977e806b1e3c072400980da176c6368d1f0bc6294a001c0db000600246b6800500c61b6415981190489000e00482b3007200ec00185e70be61f441ff81170bce0bb432985f3006d000e01c803b00121b6417782b30caa17cc2fa800305aa0fdc12091570921000e01a85af00064a2422b403b8c8600e400482b30bce1a3400e8ecd08d500e600480391ada00d480186430bce1a3400e8da51bf2360471481f1037e2a1a01cc0091ada00d415986d90b5e000c94482170caa194c026950905de0d8416b80c108a20f1c22b40378fe2045201ac00900a235b42d785b5029e0662004c5af0b6a002401a80090b5e000c94486510c8600ec01c83c7100600dc2a280b100d200fc6df8e091d8a07c4940403f86d6591c25c8908806f00ec2d780032512002401c83c7100600dc10b804d050a0b4470e9285018200fc1ad8086807f03049428285009a085c35082fd04020b5a01cc03b006e16bc0019289007e0a1401c833d10061a841688d9b1c3900fe2d78003251200ec01f8961001100fe058880300d20d44055403b801200141c74037801216bc0019289006e258406e403986fe0a1201bc5af0b6a00d602883c5033d002601b8ecf1d7e00240ef829b06ce0e6c1808f08801300dc75f8ecf0b5e000c9448eed0ca2190c01c85450be617d476f80351c3a4a141fb8e7907be00241129673168900269428e7900aa3b3c1ef8283042a16bc00192891dda12bc18080090d9e1de401d84291e0e229c451887b0ab600fc37f82fd1bdd01563728efa807f39e4030825308aa3bea01dc77907be0c7419b8f051bde1b9c197806104221bfc6eb40359dbe3afc76785af00064a2477686510c86151432a8653054600d4215845100d2128415d40378ca2190c2d78003251200e42a286550ca600dc14892851c3a00ec2288035007e02e402a87031db23adc762842b072a0ab4948840c80ab01a428e814c807f16bc0019289007d00ee0ef829b06e626a41698230806f16bc2da803700a200ec002819e8077194432185af00064a2401c85450caa194c02a82831c3a114401d803f9b7e36ec6da842b2c1100ee32986550506114470e85f30bea0fdc32886430b5e000c944854500763b640858ec4807700ec28e803e80ab17cc2fa83f70ca2190c2d78003251200e42a2806700e602641ef805505ce3b6428e8cdc80ab16bc00192891b7e337425c8cd6807f01a44848d9f105a21e41fd40378ca2190c2d78003251200e42a286550ca602141a3829700aa1b7413983bf11ea0e4c70e8451007e36fc76c8e091d6e3b1401b8092807f01a42f985f507ee00fc28e805f1d863ad473980a107be046a02fc5f30bea0fdc0518e051d6207c402f40a3814201b40f88ccf1bfa0f7c70140a196222d642008b46807f01a42d78db71b76) (ReplayFast.packedGroup 6 0x1b43328ae32dda176a019c48d02a100562548005049e0a6a002c015007a01e4034800503be04c43d782f1074a054200ac03d00d201c4742801b007a01a4002801503be04c433f80490f5e519c0a8843d0882122c246812904a200cc0cd84e52a2e38a42e283cf0f26171c0728eaa807b0544127803d00360c6c04a403d8636001402a824f007a012c966819b05fe5bac039809580e2026c768407383be08bc1e7861f000a0054b5e816c807b093c18d803c80ab015418d8073062900ce0ef80330581019e036827e80ab10fc0a8404780ce0bd201bc17116c5008e1558cb48027484c171916080231b54028400f801e189496280370341003e007801f015d003e034800f08ca004400990cb00462dea009c011001e4b1401b819b02de534409a401180d2003c23292c5006e007c00a83a3048a08fc19e80110026011c24c8055029607240bf81f5059e3dea007d2c5006e007c0108069002a01c42818095013a0e8c122823f06b6003c0088013093201540a58dd314163c2c09d97530246498c236409da58a1e7c038809d022e19bc347852f21964b14140409d80e201a41238095812a01a401b833d00e253e4227804b06890256962879e80c7045c29a866f0d1d015602a803700d2091400889ed0825015600f803700d20914008802100e20c440e58269245e01543e5806280ab19bc04a40518e224bba01bc069006e05d402a805100e20ed4255816b061a066c31381d480ab007c02a8071006e1b7436c806902ea1a7c01080ad09325dfc04e406380d25dfc24c80b10f06018a058c0692efe0c246639787038502b600f8055006e1b7436c8069069e05d4350869f27ba432c3a2922f093202b4057c7cd198d02b6212817f0ea1027604e8cc72f0e0d2a04ec0630f0610d497c922e80c75e14b6e8b7a80ab3c6c01bc037022e1b54865816f006e045c33786d50d1e01a402a944500e20b8466340378d42007c0348021015a5dfc34f809d00c61d140388037024e366c0d8403780d21dc43ac89971b3600da056c69f0159027634f806900e21b8404e801f004201a4038804f2efe0344935853106761dbc09340ad80d201c404ecbcd00e20c6400f806925f2021e3ac876306e9011679f830505ce0b447e04043819a1b4200dc01b006705440bd847d049d006e3e5800505f2390400d80190261006e18f8445049e0544240808701ee00cc0a880050f9609cc03884430086011400d971b154625542e396a0808b00143e5808702a2011413980ad00fe11f44ab8071113a576a021c7cb000a0054021837707aa03ecab487930b8e06ac8ad40958a163022043c0872ebd00f603481df02a202f401e4087810e12a43e5815100e2093c0574087a2b61eb400287b30bf217cc61e801502a20c7c04e809501f61f2cb8696bf0dba171c1d88086815f08a409440ab93fa20a43cb92ca814f0f14b3c40a5abd2493494440a380d202840fc8498814319c429040998486016c0d74087810e18840a2402f8d8a00ba049c7d919f1022e00182cc810f06440c5407980d204da015c11309b6165400a80f1032e01e401540859a5a162c6968b63001a176c0ec81a90c56361c57183491a51020e006862b0bb501be65a8b632e3a1a6c03787311a521e7c9e68183010617fc042845b19f2021c5298579210e246c551848d0bb60484730408796c632d4042845b19f25c7434d806f0e6234a40438d1f2ac2123457193cb0bb5021e5b18cb52e3a1a6c03787311a524e8c48388fb010617fc0c193cd0f3e15ac1f1908706d60af40cd4085ae3a1a6c03787311a52020c2ff8b63196a060c9e6879f00e24854840819b0af2294cab0856b1a3d01beb8e869b00922d8c038867b00de020c2cb858f0b2634a45298d1f1a3219b430d808501aa1bdc2638fe680df32d42ff806f1a525c7434d8b632746241c0c18565010e176c045940914a5022e2ce859f1a3e089c68c4087891a33e41de851880df5c7434d806f010a32d4571841700e2438a042ccb516c6116c67c806f15c612342a685da8107020c3de835e8107182c65a878316c6020cac48cf8810732d45b1971d0d36020c694828d15c6189c2468ee521920022041cb63091a580c398858f001101f6338807c80e700cc127402f89d61b9401786fc80cf26ac030c06d00c2294ca95806d06be18940308a530d16347c9628d291a3212e403390c90b2e26341f986890e9a2534322890714ba506407e81fe80cf01b49628d2906be18940308a530d16347c3348153097215f42ff92e709b21cdc47f8ea311d61d8c213406180da4b14694835f0c4a01841f9817d00ce34640418d1f1dca17fc2d28c6c80cf054c03692c51a5201841f9817d06be493468f8583045a17fc3e58781010a1dac0458c6c80c3054c1af806d258a34a4030812b0c4a009c033807326fa4c84b8982b128b619bc0228b49021e0474056407380da01ca033c06d258a34a4030835f249a4df468f86470c920984312807126420ac4a2d974b27f65c6c02280f50f96578c249406180da32d40438d19249a347c06a8583030619a409592c506be18946998067035a0ac41168b2301fa17fc5fb88f700c2241441c814100ea516a033d37d0c8a01b4699924d1a3e03542c1812b0e9a076403381f70bfe215c994924f106e2fdc07e80610285021e0c1806d010e432c68f40878b12)))) (q (q (ReplayFast.packedGroup 6 0x400c8ed30022003c08b847d06c64a141f295db01c211341d44011801e045c001801500d1003e0028007000600f400e800f0cae19641d0809c801f028c00280030002016400e847d08fe003c07484cd0ff2079c1ec805b1886352a007c00500860002001c0050006001c000809106c60252003c005003a1204000809500d2001c00d804905e60564b354007800a007423e8001012a0d8c00c811700b2576c0748ed30da202ec066840703cd0016000801f004100060028007000201dc000800700d2003cbbf8048801f19bc33d80690192179c3464007800201a408b8007000a003c86580130e2200440288269079658c4aca401380d2007c00080130e1601ea009c3eb0e8e01ea003c007000b00140014007822e000429a853b00d2003c865941b0e620a941bb9662800b001408b8001003a00bc0348f7107ea01441f5826d018a00b429c853b0f960c1c009802506ee0f5405589ed000e11f491c826507d20a72016c07b00d1004e002801d00d20fac1368f71018a01441fa811700020c1c8ad85f900f614ec1c4923907d23d22002c001000a02bc05c80c100d200bc1f482a0800b007423f803900260014019821b0aca0ce400e848100d23e5436880e908ca034c70d802d018214cc1ea818d076e0764446402d80d200040244013803a120403480011f2a00e400280b10a5214cc019801301d2119470d80071bc200b432d80c5035630f403f930307da3b4c02d803b01023512016c0690002038c058801d2472197413881e528f20132002c00100d20014016876f01b500b600e848100d20f9cb444005805e099c3de80690002019406c87170182037c24e83e924d60e7c016804f22ba0014ad9915f04b60232002c753000900e60008069008a1aa4b5e807f130200e40b48d9b01b10116034977f008901360008069016e3e5436881030151011600e8481000201a405892f9010e034201cc629130205a4032402f812a09bc03440259ee24bba009c21b07ae02c2001c08900390006034800104de0252000c0950026003c11a800100c619ec1488003009a028c10b806919860c3c1bc977f017e19bc03c868d01161d2c2f585ed0bde1bd401c80c500ad004e14b8001014601a400e8cc306f25dfc0f48013013a0094338853b014e073404d4025803a11f4034800119860de40f48013013a0ae4061977f052e022c2f485fb0bf20bec71581d50fa201f404c841f0179004e000801d00d2330c14b80a30fc6101404d81bd0049000601780130002028c0348f951da203a43e580d301760c04099402f812a000414b80a3004b3b4418f8ed28027000405180691da2004c3e58ed306025d7a009c0010026025414b80a300d23b443e583010f2e126451780e88003025414b8003014601a433d800f0466000433790cb249a511402f80c90e9605840e38045010200bc01280b4808b10cc6a3402f97963d541678f168003025496280a505220a5c1338069022e0004022802f0eb21d8c3e3920a808b01cc050910c8003045c051806900020f9c0224001812a028c9628871001e19ec00180690aaa032c000831d25f211fc2238dfb117e1bac153860302ee068c0e081c71c7e5e244d88d568003045c00080688197045c33d80690d0e032400040a3803e120400e40a18ea60b9c7fb402f8ec61d647b792271ff600bc8c8407380e603ba022c0450ed21dbc06e405f8cde3b942c785090c3651c202bc01d0cde007c33d8069071a032c389926306662f2c02f8763206d00f600e80f3007a1234768403d803a004c1c180f3041e03cc0eb801d0026028401983c500d200f416782e703e2111c832403d8146015c332805b003a004c1c38383014200f407983c700d2033c5e281d901ae0d8c74681bb14e1035e03482eb10d626ec2038afa819f0f1c1a54057803a004c1c180f3078e01a45bc8d6f00ae006453680d30695028e05080e100d100f6034803d019d0286009801d0142045c1c1838700d200f4224844b01e2039c29580a28143045c0798013078e0f1400e806905f6000c62c8449089614ac06b80a110b103ce00983c70f95004e0348033003a120407484651c350016002801280f7001403d4087800a021a078c0050511017e002805e81df00147604045800a0112073c0051555038e002820481c3001420d40df800a0e2a06ec00501e5036e002812681b3001419d40d7800a07ea012c00500490196002806481a300145e640cf800a0c5a05ec0052e2d02ee00282ae817300145ef40b7800a093205ac0051ecd02c60028318815f001418940ad800a45d204ec00508a1026e7688ed307ca1f2c1808460812b00142554077800a0b2a02bcce915f2102c6b7401d800a007403b805716a901de002801d00d2117422c8b7900ee2d3459f81d101d2121c98287af160e2ddc60e81dd0352081c5b34079a49a118a039c0051d71015e0348057057d00de5a080b7006d01c6ad6962280cf26ac7418e8502921ebca338e2f00960ba402a87970f221e54b6580e50c0e17fc131867280ab0524717804b13563a143d780550c564f04378405582923a144d585852eca0daa025ce2f001a1d32024c005048d00f6223973d1bad00ce002801c803700144db4015af160016038801b1356006c0388ed100d20054002815d0f95006e0b980330036019c20a401b9c5e04dc00d81df08a6) (ReplayFast.packedGroup 5 0x92405640018002011a025c0010125002600080088093000414c40458002294a013c001004d010e0008152807f0004484403d800211ea01dc001096d00e60008238806f00042ff40358002176a019c001170500c60008036805f00046c5402d80020db2015c00119a500a60008d2c804b000469440238002347a010c00118d9006e000869a8017000400d8b630002006c6368011000600840058a532e3a34c437b806f004e19fc24792c519a6216401185ff0416347c55e8c9315c6189c0d6937d2e260ac40298643021e01ac08880068047000439d8107025e174c68f90cb15c50086000971d1a622634a9492c50bfe347c63688590e7604ba00dc801003500560008014803f0004571401d800233e200dc06d00262dec036971d16f1004e3418002802315440008d18801f0004014400d80020182003c00102a9000e0008e8500061f2c3ca800c8007000400380330616000a003c00100aa0044003825d001b000400e8d2d000226ac3d78013001a5b9c3ef8673047600740028e83009619940ec923f14ba24a400d94bd00e2003a00dc001002608ec006801d000a012c1ec836b0c5226ac3d796e70f023a0c00885650b1615d462d96c90e86006c7538439004605ac015400d800200740028149001a1242009c001003a00144d58e830916019c0a480c727f601fc009858508f1001e00089ab003a00140108c5b003e08ec245848f0292162c33293fb000d007e0008c5b003a0214000801d000a26ac3d78033006e08a4696858b22b6007a010c001003a00143c0801101da0084011879702f2017401685650b22166c012806700263be49fd94752512047a012c0011dde00944d5402d8002004407687810042008c0bc8eef003a1e5c02e89ab1d063bf400d8067004b08a4339848b0476000400e8005004a2f0c690923f0212218c9cd841c804b0004025860703525aac2ff40238002007400289ab002200cc00180370452122c69685db04760f6491f836b10be4bf492e975b00b90086000801101da00740028781135619fc7418177007e019c114848b047634b42ed83d9247e0dac42f80eb24ba4afc02e4011800222ac008801d0b0234b200ac0310009004600e80110029007e0008d2d15c618ac5d8401d8002370a00dc7950f220394a338657044100660008c92800f00040038cf912b62ec200ac0050027000437880830291004600089ab1c823a12007c5ff006a5b2a003c001100a2b8a002c00116c5000e0118001801e001400e847f0146000400c80690da203a4769833f000e000c04784cc8007003c08b8005000601a412f8c3f1aa9001e002801d000e000c03480a31da2)) (q (ReplayFast.packedGroup 4 0x241c2458a5d01660072004c007001600040368005008a0044b8e801b001200ac3d48035000201b4ab0801f034a185496280250b56082ca21843b006d0026003800b006a00040368005008a558400f81a50022122c00e820b006e26d40104007800a54ac0224005800201b400a802b000a00d4095971d0036001c00881050012082c01b4015802a001e0028035000201b401085e3000d00560028035000201b4010801117b6007c245801d0bc6078401190b1006d001e9268022800b0004036851b001604ac000806d07ba001c24690cb000a005c00a4007891a0004036801f034e0f74b8e801b001e002c00e81db249a008c0ca88590cda581401b889b004100161ee800b0c46000403681ad2ea2001c02484e9005a011c01040018006001440080010035005e1588031035a5d440038005249a00fc0c9803b0cd216ac0c78189003a076c01380fd002e08f40228c41004200dc06a83430ada010403a802f0282006c418971d125e012c021402f808a15b4283867500420d0c07e86230cf601d404b814101ea20c445688fb125e10b4b0b843104563ee426b8e1d07e200aa00ac06d002a06b401f8033039e499c04f804d226a00f40368015035a5d440038623005e03546d295f11f120924010404d8366078a000d71d000101162c68044808f) (q (ReplayFast.packedGroup 1 0xc962800100da001c0088009004615f400580352e3a006c30a8005008a009400c800f003e432401b80390ea604ba007c06d004a06f486c894d001e) (ReplayFast.packedGroup 0 0x201b40098029001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33978 : (runProg 6 (evenMask 217) (s33978,get4 s33978 0) p33978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h80 h87 h92 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u56 Z3282 56) 64),(R (R Z7056 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z724,(R (R Z4730 u62 62) u126 126),(R Z7739 u92 92),Z724⟩,⟨Z1418,(R (R Z5395 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u107 Z2240 107),Z6188,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z159,Z3517,Z7263,Z159⟩,⟨Z1002,(R Z4911 u78 78),Z1002,Z1002⟩,⟨(R u95 Z1602 95),(R Z5569 u87 87),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6394,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z307,Z3684,(R (R Z7380 u16 16) u80 80),Z307⟩,⟨Z1134,(R (R Z5059 u78 78) u87 87),Z1134,Z1134⟩,⟨(R Z1888 u116 116),(R (R Z5730 u62 62) u126 126),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u49 Z2682 49),(R Z6680 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z477,(R Z4126 u78 78),(R Z7522 u92 92),Z477⟩,⟨Z1279,Z5201,Z1279,Z1279⟩,⟨(R u56 Z2063 56),(R (R Z5966 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2946,Z6908,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z7119,(R u65 Z28 65)⟩,⟨Z894,(R Z4785 u87 87),(R Z7818 u116 116),Z894⟩,⟨Z1434,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1434,Z1434⟩,⟨(R u107 Z2272 107),(R (R Z6246 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z184,Z3557,(R (R Z7308 u16 16) u80 80),Z184⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z4952 u87 87),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u64 Z1638 64),Z5592,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2507 113),(R Z6474 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z348,Z3737,(R Z7406 u116 116),Z348⟩,⟨Z1152,(R Z5099 u78 78),Z1152,Z1152⟩,⟨Z1965,Z5769,Z1965,Z1965⟩,⟨(R Z2759 u62 62),Z6758,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4364 u62 62) u126 126),Z7579,(R Z511 u78 78)⟩,⟨Z1314,Z5258,Z1314,Z1314⟩,⟨(R Z2098 u120 120),Z6032,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2996,Z6933,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R (R (R Z7178 u16 16) u80 80) u92 92),(R u1 Z45 1)⟩,⟨Z932,Z4844,Z932,Z932⟩,⟨(R u95 Z1495 95),(R (R Z5501 u62 62) u126 126),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u109 Z2313 109),(R (R Z6284 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R (R Z7330 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1096,Z4992,Z1096,Z1096⟩,⟨Z1768,(R (R Z5641 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z6522,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z376,Z3816,(R Z7434 u92 92),Z376⟩,⟨Z1206,(R Z5126 u78 78),Z1206,Z1206⟩,⟨Z1992,(R (R Z5805 u62 62) u126 126),Z1992,Z1992⟩,⟨Z2827,(R Z6788 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4416 u62 62) u87 87) u126 126),Z7634,(R Z586 u16 16)⟩,⟨Z1339,Z5302,Z1339,Z1339⟩,⟨Z2177,(R Z6082 u116 116),Z2177,Z2177⟩,⟨(R u64 Z3063 64),Z6965,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,Z7215,(R u1 Z100 1)⟩,⟨(R Z985 u87 87),Z4880,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1531,(R Z5535 u87 87),Z1531,Z1531⟩,⟨(R u45 Z2330 45),Z6336,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z273,Z3637,(R (R Z7351 u16 16) u80 80),Z273⟩,⟨Z1112,Z5018,Z1112,Z1112⟩,⟨(R u107 Z1827 107),(R (R Z5691 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2574 u116 116),Z6588,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R Z404 u80 80),Z3875,Z7476,(R Z404 u80 80)⟩,⟨Z1241,(R Z5154 u78 78),Z1241,Z1241⟩,⟨Z2046,(R (R Z5845 u62 62) u126 126),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6844 u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4588,(R Z7673 u116 116),(R u109 Z657 109)⟩,⟨Z1364,Z5342,Z1364,Z1364⟩,⟨(R u43 Z2223 43),Z6126,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3150 109),(R Z6999 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,Z7069,(R u1 Z9 1)⟩,⟨(R (R Z749 u16 16) u31 31),Z4748,(R (R Z7759 u92 92) u116 116),(R (R Z749 u16 16) u31 31)⟩,⟨Z1422,Z5402,Z1422,Z1422⟩,⟨(R u43 Z2244 43),Z6206,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z164,Z3524,(R (R Z7293 u16 16) u80 80),Z164⟩,⟨Z1006,(R Z4920 u78 78),Z1006,Z1006⟩,⟨(R u95 Z1610 95),(R Z5574 u87 87),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R Z2482 u128 128),(R Z6432 u116 116),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z320,Z3708,(R (R Z7385 u16 16) u80 80),Z320⟩,⟨Z1138,(R (R Z5074 u78 78) u87 87),Z1138,Z1138⟩,⟨(R u109 Z1918 109),Z5744,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),Z6694,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z488,(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z7534 u116 116),Z488⟩,⟨Z1301,(R (R Z5220 u62 62) u126 126),Z1301,Z1301⟩,⟨(R u56 Z2068 56),Z5982,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2970,(R (R Z6918 u16 16) u80 80),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,Z7138,(R u65 Z32 65)⟩,⟨Z907,Z4804,(R Z7833 u116 116),Z907⟩,⟨Z1466,(R (R Z5452 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2276 107),(R (R (R Z6254 u16 16) u80 80) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z188,Z3563,(R (R Z7313 u16 16) u80 80),Z188⟩,⟨Z1064,(R Z4969 u87 87),Z1064,Z1064⟩,⟨(R u95 Z1653 95),Z5597,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2511 113),Z6482,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3758,(R Z7413 u92 92),(R Z352 u87 87)⟩,⟨Z1160,(R (R Z5106 u78 78) u87 87),Z1160,Z1160⟩,⟨Z1973,(R (R Z5777 u62 62) u126 126),Z1973,Z1973⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6768 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4378 u87 87),Z7598,(R u43 Z531 43)⟩,⟨Z1318,Z5267,Z1318,Z1318⟩,⟨Z2102,Z6044,Z2102,Z2102⟩,⟨(R u43 Z3009 43),Z6940,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R (R (R Z7183 u16 16) u80 80) u116 116),(R u65 Z65 65)⟩,⟨Z941,Z4849,Z941,Z941⟩,⟨(R u95 Z1504 95),(R Z5510 u87 87),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2317 109),Z6298,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3601,(R (R Z7336 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1100,Z4997,Z1100,Z1100⟩,⟨Z1774,Z5651,Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R Z6548 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,Z3830,(R Z7444 u92 92),Z380⟩,⟨(R u56 Z1210 56),(R Z5132 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1996,Z5815,Z1996,Z1996⟩,⟨(R (R Z2836 u87 87) u120 120),Z6797,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4476,(R Z7646 u92 92),(R Z590 u16 16)⟩,⟨Z1343,Z5324,Z1343,Z1343⟩,⟨Z2201,Z6092,Z2201,Z2201⟩,⟨Z3076,Z6969,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R Z7228 u92 92),(R u65 Z118 65)⟩,⟨Z990,(R (R Z4887 u62 62) u126 126),Z990,Z990⟩,⟨(R Z1541 u62 62),(R Z5543 u87 87),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z285,Z3653,(R (R (R (R Z7357 u16 16) u80 80) u92 92) u116 116),Z285⟩,⟨Z1119,Z5026,Z1119,Z1119⟩,⟨Z1850,(R (R Z5700 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z6630,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z429,Z3884,Z7483,Z429⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5164 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2051,Z5856,Z2051,Z2051⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6864 u116 116),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4642 u62 62) u126 126),Z7682,(R u109 Z664 109)⟩,⟨(R Z1382 u31 31),Z5353,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2227 107),Z6136,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3237 u31 31),Z7005,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,Z7088,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4758 u78 78),Z7783,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1426,(R (R Z5410 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u43 Z2248 43),Z6222,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z172,Z3542,(R (R (R Z7297 u16 16) u80 80) u92 92),Z172⟩,⟨Z1016,(R (R Z4935 u62 62) u126 126),Z1016,Z1016⟩,⟨(R u95 (R Z1619 u87 87) 95),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6450,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z328,Z3715,(R (R (R Z7390 u16 16) u80 80) u116 116),Z328⟩,⟨Z1142,(R Z5080 u78 78),Z1142,Z1142⟩,⟨(R u109 Z1936 109),(R (R Z5752 u62 62) u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),Z6722,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z500,(R (R Z4248 u62 62) u126 126),Z7561,Z500⟩,⟨Z1306,(R Z5234 u87 87),Z1306,Z1306⟩,⟨Z2079,Z5994,Z2079,Z2079⟩,⟨Z2976,(R (R (R Z6922 u16 16) u80 80) u92 92),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,Z7142,(R u1 Z37 1)⟩,⟨Z922,(R Z4817 u87 87),(R Z7846 u116 116),Z922⟩,⟨Z1475,(R (R Z5479 u62 62) u126 126),Z1475,Z1475⟩,⟨(R u45 Z2300 45),(R (R Z6266 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z192,Z3575,(R (R Z7320 u16 16) u80 80),Z192⟩,⟨Z1076,Z4981,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5611,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6494 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3763,Z7419,Z357⟩,⟨(R Z1169 u31 31),(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1982,(R (R Z5786 u62 62) u126 126),Z1982,Z1982⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6773 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4394 u87 87),Z7602,(R u107 Z548 107)⟩,⟨Z1322,(R (R Z5275 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6054,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3033 107),(R Z6949 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,Z7189,(R u65 Z69 65)⟩,⟨Z959,Z4860,Z959,Z959⟩,⟨Z1517,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2322 109),(R Z6310 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z258,Z3614,(R (R Z7340 u16 16) u80 80),Z258⟩,⟨Z1104,Z5003,Z1104,Z1104⟩,⟨Z1780,Z5669,Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R Z6556 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z386,Z3847,(R Z7451 u92 92),Z386⟩,⟨(R u56 Z1217 56),(R Z5140 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2020,(R (R Z5821 u62 62) u126 126),Z2020,Z2020⟩,⟨(R u56 Z2841 56),(R Z6813 u116 116),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4546 u62 62) u126 126),Z7653,(R (R Z614 u80 80) u92 92)⟩,⟨Z1353,(R Z5329 u87 87),Z1353,Z1353⟩,⟨Z2205,(R (R Z6108 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R (R Z3103 u92 92) u116 116) u128 128),Z6975,(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7238 u92 92),(R u65 Z130 65)⟩,⟨Z994,(R (R Z4901 u62 62) u126 126),Z994,Z994⟩,⟨Z1550,(R Z5554 u87 87),Z1550,Z1550⟩,⟨(R u109 Z2360 109),(R Z6362 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3672,(R (R Z7364 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1126,(R (R Z5034 u62 62) u126 126),Z1126,Z1126⟩,⟨Z1859,Z5708,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6646,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u78 78),Z7501,(R u65 Z446 65)⟩,⟨Z1254,(R Z5175 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2055 56),(R (R Z5868 u62 62) u126 126),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z6885 u16 16) u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z688,(R (R Z4688 u62 62) u126 126),(R Z7694 u92 92),Z688⟩,⟨(R u95 Z1398 95),Z5370,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u107 Z2232 107),Z6156,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3258 u128 128),Z7019,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R Z7102 u116 116),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4767 u78 78),(R Z7788 u116 116),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1430,(R (R Z5417 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u43 Z2252 43),(R (R Z6238 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z177,Z3547,(R (R (R Z7302 u16 16) u80 80) u116 116),Z177⟩,⟨(R Z1036 u92 92),Z4941,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u49 Z2499 49),Z6458,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z335,Z3721,Z7399,Z335⟩,⟨Z1146,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1146,Z1146⟩,⟨Z1956,(R (R Z5759 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4302,Z7571,(R Z507 u78 78)⟩,⟨Z1310,(R (R Z5245 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2086,Z6014,Z2086,Z2086⟩,⟨Z2992,(R (R Z6928 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3399,(R (R Z7173 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z926,(R Z4825 u87 87),Z926,Z926⟩,⟨(R Z1490 u31 31),Z5487,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2309 45),(R (R (R Z6276 u16 16) u80 80) u116 116),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3585,(R (R Z7325 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),Z4988,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1742,Z5622,Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z6511,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z365,Z3799,Z7425,Z365⟩,⟨Z1201,(R Z5120 u78 78),Z1201,Z1201⟩,⟨Z1988,Z5793,Z1988,Z1988⟩,⟨(R u56 Z2796 56),Z6779,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4402 u87 87),(R Z7624 u116 116),(R u107 Z558 107)⟩,⟨Z1326,Z5291,Z1326,Z1326⟩,⟨Z2170,(R Z6064 u92 92),Z2170,Z2170⟩,⟨(R u107 Z3044 107),Z6960,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z7193,Z88⟩,⟨Z971,Z4871,Z971,Z971⟩,⟨Z1524,(R Z5526 u87 87),Z1524,Z1524⟩,⟨(R u109 Z2326 109),Z6328,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3620,(R (R Z7346 u16 16) u80 80),Z267⟩,⟨Z1108,(R (R Z5010 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u43 Z1789 43),Z5679,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6574,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z395,Z3859,Z7458,Z395⟩,⟨(R u56 Z1221 56),(R Z5149 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2032,Z5836,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6820,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4568,Z7657,(R u45 Z622 45)⟩,⟨(R Z1357 u92 92),(R Z5335 u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2214 43),Z6116,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),Z6988,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z148,Z3501,(R Z7248 u92 92),Z148⟩,⟨Z998,(R (R Z4907 u78 78) u87 87),Z998,Z998⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5563 u87 87),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6386,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3679,(R (R Z7368 u16 16) u80 80),(R Z298 u78 78)⟩,⟨Z1130,(R (R Z5049 u62 62) u126 126),Z1130,Z1130⟩,⟨(R Z1884 u116 116),(R (R Z5715 u62 62) u126 126),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u56 Z2646 56),Z6666,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z466,(R (R Z4044 u62 62) u126 126),(R Z7507 u116 116),Z466⟩,⟨Z1266,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1266,Z1266⟩,⟨(R u56 Z2059 56),Z5954,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u49 Z2902 49),Z6897,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4703 u62 62) u126 126),(R Z7735 u92 92),(R Z694 u16 16)⟩,⟨Z1414,Z5382,Z1414,Z1414⟩,⟨(R u107 Z2236 107),(R (R Z6170 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7029 u116 116),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3283 64),(R (R (R Z7058 u16 16) u80 80) u92 92),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),(R (R Z4732 u62 62) u126 126),(R (R Z7749 u92 92) u116 116),(R Z746 u16 16)⟩,⟨Z1419,Z5396,Z1419,Z1419⟩,⟨(R u107 Z2241 107),Z6190,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z160,Z3519,Z7275,Z160⟩,⟨Z1003,(R Z4913 u78 78),Z1003,Z1003⟩,⟨(R u95 Z1604 95),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2435,Z6404,Z2435,Z2435⟩⟩,⟨⟨Z308,Z3686,(R (R Z7381 u16 16) u80 80),Z308⟩,⟨Z1135,(R Z5061 u78 78),Z1135,Z1135⟩,⟨(R Z1889 u116 116),Z5731,(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u49 Z2688 49),(R Z6682 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,(R Z4144 u78 78),(R Z7525 u92 92),Z478⟩,⟨Z1281,Z5205,Z1281,Z1281⟩,⟨(R u56 Z2065 56),(R (R Z5968 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2962,Z6913,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7125,(R u65 Z29 65)⟩,⟨Z904,Z4792,Z7819,Z904⟩,⟨Z1435,(R Z5430 u87 87),Z1435,Z1435⟩,⟨(R u107 Z2273 107),(R (R Z6248 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z185,Z3559,(R (R Z7309 u16 16) u80 80),Z185⟩,⟨Z1042,Z4960,Z1042,Z1042⟩,⟨(R u64 Z1640 64),Z5593,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2508 113),(R Z6476 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3738,Z7407,(R Z349 u87 87)⟩,⟨Z1154,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1154,Z1154⟩,⟨Z1966,Z5771,Z1966,Z1966⟩,⟨Z2770,(R (R Z6765 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z512,(R Z4370 u87 87),Z7584,Z512⟩,⟨Z1315,Z5262,Z1315,Z1315⟩,⟨(R Z2099 u120 120),Z6034,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2997 u126 126),Z6934,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R (R Z7179 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z933,Z4846,Z933,Z933⟩,⟨(R u95 Z1496 95),(R (R Z5506 u62 62) u126 126),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u109 Z2314 109),(R (R Z6286 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R (R Z7332 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1097,Z4993,Z1097,Z1097⟩,⟨Z1769,Z5644,Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R Z6534 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3817,Z7438,(R Z377 u16 16)⟩,⟨Z1207,(R Z5127 u78 78),Z1207,Z1207⟩,⟨Z1993,Z5806,Z1993,Z1993⟩,⟨Z2830,Z6789,Z2830,Z2830⟩⟩,⟨⟨(R Z587 u16 16),Z4432,Z7637,(R Z587 u16 16)⟩,⟨Z1340,(R (R Z5305 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2178,(R Z6084 u116 116),Z2178,Z2178⟩,⟨(R u64 Z3065 64),(R Z6966 u116 116),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z7218,(R u1 Z101 1)⟩,⟨Z986,(R (R Z4881 u62 62) u126 126),Z986,Z986⟩,⟨Z1533,(R Z5536 u87 87),Z1533,Z1533⟩,⟨(R u45 Z2331 45),Z6338,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3639,(R (R (R Z7353 u16 16) u80 80) u92 92),Z276⟩,⟨Z1113,(R (R Z5019 u62 62) u126 126),Z1113,Z1113⟩,⟨(R u107 Z1828 107),(R (R Z5696 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z6590,Z2575,Z2575⟩⟩,⟨⟨(R Z405 u80 80),Z3880,(R Z7479 u116 116),(R Z405 u80 80)⟩,⟨Z1244,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1244,Z1244⟩,⟨Z2048,(R (R Z5850 u62 62) u126 126),Z2048,Z2048⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6850,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4600,(R Z7678 u116 116),(R u109 Z659 109)⟩,⟨Z1368,Z5343,Z1368,Z1368⟩,⟨(R u43 Z2224 43),(R Z6130 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3151 109),Z7002,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,Z7073,(R u1 Z12 1)⟩,⟨(R u95 Z764 95),(R (R Z4749 u62 62) u126 126),(R Z7763 u92 92),(R u95 Z764 95)⟩,⟨Z1423,Z5405,Z1423,Z1423⟩,⟨(R u43 Z2245 43),Z6210,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z165,Z3527,(R (R Z7294 u16 16) u80 80),Z165⟩,⟨Z1007,Z4926,Z1007,Z1007⟩,⟨(R u95 Z1611 95),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R Z2483 u80 80),Z6434,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z321,Z3710,(R (R Z7386 u16 16) u80 80),Z321⟩,⟨Z1139,(R Z5076 u78 78),Z1139,Z1139⟩,⟨(R u109 Z1924 109),(R (R Z5745 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z6702,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,(R Z4188 u78 78),(R Z7547 u116 116),Z489⟩,⟨Z1302,(R Z5224 u87 87),Z1302,Z1302⟩,⟨(R u56 Z2069 56),Z5984,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2971 u62 62),(R (R Z6919 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z7139,(R u65 Z34 65)⟩,⟨Z908,(R (R Z4811 u62 62) u126 126),Z7837,Z908⟩,⟨Z1471,(R (R Z5462 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2277 107),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z189,Z3569,(R (R Z7314 u16 16) u80 80),Z189⟩,⟨Z1065,(R Z4976 u87 87),Z1065,Z1065⟩,⟨(R (R (R Z1677 u80 80) u92 92) u128 128),Z5599,(R (R (R Z1677 u80 80) u92 92) u128 128),(R (R (R Z1677 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2512 113),Z6484,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3759,Z7414,Z353⟩,⟨Z1161,(R (R Z5108 u78 78) u87 87),Z1161,Z1161⟩,⟨Z1975,Z5780,Z1975,Z1975⟩,⟨(R Z2783 u120 120),(R (R (R Z6769 u16 16) u80 80) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4380 u87 87),Z7599,(R u107 Z542 107)⟩,⟨Z1319,Z5268,Z1319,Z1319⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6046,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z6941 u116 116),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,(R (R Z7184 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z953,Z4850,Z953,Z953⟩,⟨(R u95 Z1505 95),(R Z5512 u87 87),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2319 109),Z6300,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z244,Z3602,(R (R Z7337 u16 16) u80 80),Z244⟩,⟨Z1101,Z4999,Z1101,Z1101⟩,⟨Z1775,(R (R Z5652 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R (R Z6550 u92 92) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z382,Z3842,(R Z7447 u92 92),Z382⟩,⟨(R u56 Z1211 56),(R Z5135 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2000,(R (R Z5816 u62 62) u126 126),Z2000,Z2000⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6801 u116 116),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4506 u62 62) u126 126),(R (R Z7647 u92 92) u116 116),(R Z591 u16 16)⟩,⟨Z1350,(R (R Z5325 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2202,Z6094,Z2202,Z2202⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),Z6971,(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7229,(R u65 Z126 65)⟩,⟨Z991,(R (R Z4892 u62 62) u126 126),Z991,Z991⟩,⟨(R Z1544 u62 62),(R Z5544 u87 87),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u45 Z2338 45),Z6354,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z286,Z3654,(R (R (R Z7358 u16 16) u80 80) u92 92),Z286⟩,⟨Z1122,(R (R Z5027 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1853,(R (R Z5705 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z6634 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7489,(R u65 Z434 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5169 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(R (R Z5860 u62 62) u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6870,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4644 u62 62) u126 126),Z7683,(R Z665 u78 78)⟩,⟨(R Z1383 u31 31),Z5360,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2228 107),(R Z6150 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u95 Z3250 95),Z7006,(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7091,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u78 78),Z7784,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1427,Z5411,Z1427,Z1427⟩,⟨(R u43 Z2249 43),Z6226,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z174,Z3543,(R (R Z7298 u16 16) u80 80),Z174⟩,⟨Z1018,(R Z4938 u87 87),Z1018,Z1018⟩,⟨(R u95 (R Z1620 u87 87) 95),(R Z5580 u87 87),(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,⟨(R u49 Z2491 49),Z6452,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z330,Z3716,(R (R Z7392 u16 16) u80 80),Z330⟩,⟨Z1143,(R Z5081 u78 78),Z1143,Z1143⟩,⟨Z1943,Z5753,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z6726 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z501,(R Z4258 u87 87),Z7567,Z501⟩,⟨Z1307,Z5235,Z1307,Z1307⟩,⟨Z2080,Z6002,Z2080,Z2080⟩,⟨Z2986,(R (R Z6923 u16 16) u80 80),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3393,Z7161,(R u1 Z38 1)⟩,⟨Z923,(R Z4821 u87 87),Z7849,Z923⟩,⟨(R Z1487 u31 31),Z5482,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u45 Z2301 45),(R (R Z6270 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z193,Z3578,(R (R Z7321 u16 16) u80 80),Z193⟩,⟨Z1077,Z4982,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5614,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6496 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z3764,Z7420,Z359⟩,⟨(R Z1170 u31 31),(R (R Z5114 u78 78) u87 87),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z1984,(R (R Z5788 u62 62) u126 126),Z1984,Z1984⟩,⟨Z2787,(R (R (R Z6774 u16 16) u80 80) u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),(R Z4396 u87 87),Z7603,(R u107 Z551 107)⟩,⟨Z1323,(R (R Z5283 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6056,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3035 107),Z6952,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,Z7190,(R u65 Z70 65)⟩,⟨Z960,(R (R Z4866 u62 62) u126 126),Z960,Z960⟩,⟨Z1519,(R Z5521 u87 87),Z1519,Z1519⟩,⟨(R u109 Z2323 109),(R Z6312 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z261,Z3615,(R (R Z7341 u16 16) u80 80),Z261⟩,⟨Z1105,Z5004,Z1105,Z1105⟩,⟨Z1781,(R (R Z5670 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R Z6558 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z389,Z3848,Z7455,Z389⟩,⟨Z1218,(R Z5145 u78 78),Z1218,Z1218⟩,⟨Z2021,(R (R Z5826 u62 62) u126 126),Z2021,Z2021⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6814,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4548 u62 62) u126 126),Z7654,(R Z615 u92 92)⟩,⟨(R Z1354 u92 92),(R Z5331 u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2206,Z6110,Z2206,Z2206⟩,⟨(R (R (R Z3104 u92 92) u116 116) u128 128),Z6978,(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z7239,Z139⟩,⟨Z995,(R (R Z4903 u62 62) u126 126),Z995,Z995⟩,⟨Z1556,(R Z5556 u87 87),Z1556,Z1556⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6366,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3674,(R (R (R Z7365 u16 16) u80 80) u116 116),(R Z295 u78 78)⟩,⟨Z1127,Z5035,Z1127,Z1127⟩,⟨Z1862,Z5709,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z6654 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4012,(R Z7502 u92 92),(R u65 Z449 65)⟩,⟨Z1255,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1255,Z1255⟩,⟨Z2056,(R (R Z5872 u62 62) u126 126),Z2056,Z2056⟩,⟨(R u56 Z2859 56),Z6886,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z689,Z4692,(R Z7695 u92 92),Z689⟩,⟨(R u95 Z1399 95),(R (R Z5371 u62 62) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2233 107),Z6158,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7023,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7103,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4768,(R Z7789 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1431,(R Z5419 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2269 107),(R (R Z6240 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z178,Z3550,(R (R Z7303 u16 16) u80 80),Z178⟩,⟨(R (R Z1037 u92 92) u116 116),Z4942,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R u95 (R Z1624 u87 87) 95),Z5587,(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R u49 Z2502 49),Z6460,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z341,Z3724,(R Z7401 u92 92),Z341⟩,⟨Z1147,(R Z5087 u78 78),Z1147,Z1147⟩,⟨Z1959,Z5761,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6739,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4306 u62 62) u126 126),(R Z7573 u116 116),(R Z508 u78 78)⟩,⟨Z1311,Z5253,Z1311,Z1311⟩,⟨Z2088,Z6018,Z2088,Z2088⟩,⟨(R Z2993 u126 126),(R (R Z6929 u16 16) u80 80),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3405,(R (R Z7175 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z927,Z4828,Z927,Z927⟩,⟨(R Z1492 u31 31),Z5491,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2310 45),(R (R Z6278 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3589,(R (R Z7326 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1093,(R (R Z4989 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1754,(R (R Z5623 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R Z6514 u116 116),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z366,Z3800,Z7428,Z366⟩,⟨Z1202,(R Z5121 u78 78),Z1202,Z1202⟩,⟨Z1989,(R (R Z5794 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u56 Z2797 56),Z6780,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z559,(R Z4404 u87 87),Z7627,Z559⟩,⟨Z1327,Z5295,Z1327,Z1327⟩,⟨Z2173,Z6066,Z2173,Z2173⟩,⟨Z3047,(R Z6961 u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,Z7196,(R u1 Z89 1)⟩,⟨Z982,(R (R Z4874 u62 62) u126 126),Z982,Z982⟩,⟨Z1525,(R Z5527 u87 87),Z1525,Z1525⟩,⟨(R u109 Z2327 109),(R Z6330 u116 116),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z268,Z3632,(R (R Z7347 u16 16) u80 80),Z268⟩,⟨Z1109,Z5013,Z1109,Z1109⟩,⟨(R u107 Z1815 107),Z5684,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6578,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z398,Z3861,Z7459,Z398⟩,⟨Z1222,(R Z5150 u78 78),Z1222,Z1222⟩,⟨Z2041,(R (R Z5837 u62 62) u126 126),Z2041,Z2041⟩,⟨(R u56 Z2846 56),(R Z6824 u116 116),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4581 u62 62) u126 126),Z7658,(R u45 Z628 45)⟩,⟨(R Z1359 u92 92),(R Z5337 u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2216 43),Z6120,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),(R Z6992 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z150,Z3503,(R Z7251 u92 92),Z150⟩,⟨Z999,(R Z4908 u78 78),Z999,Z999⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (R Z5564 u62 62) u87 87) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6388,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3680,(R (R Z7377 u16 16) u80 80),(R Z299 u78 78)⟩,⟨Z1131,(R (R Z5054 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1885,Z5717,Z1885,Z1885⟩,⟨(R u56 Z2647 56),(R Z6674 u116 116),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z471,Z4059,(R Z7512 u92 92),Z471⟩,⟨Z1275,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1275,Z1275⟩,⟨Z2060,Z5956,Z2060,Z2060⟩,⟨(R u49 Z2911 49),(R (R Z6901 u16 16) u80 80),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4704 u62 62) u126 126),(R (R Z7736 u92 92) u116 116),(R Z695 u16 16)⟩,⟨Z1415,Z5387,Z1415,Z1415⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7031,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u56 Z3284 56) 64),(R (R Z7059 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4733 u78 78),(R (R Z7754 u92 92) u116 116),(R (R Z747 u16 16) u31 31)⟩,⟨Z1420,Z5400,Z1420,Z1420⟩,⟨Z2242,(R Z6194 u92 92),Z2242,Z2242⟩⟩,⟨⟨Z161,Z3521,Z7279,Z161⟩,⟨Z1004,(R Z4918 u78 78),Z1004,Z1004⟩,⟨(R u95 Z1605 95),(R Z5571 u87 87),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R Z2457 u16 16),(R Z6412 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z309,Z3688,(R (R (R Z7383 u16 16) u80 80) u116 116),Z309⟩,⟨Z1136,(R Z5063 u78 78),Z1136,Z1136⟩,⟨Z1890,(R (R Z5736 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z6690,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z480,(R Z4158 u78 78),(R (R Z7526 u92 92) u116 116),Z480⟩,⟨Z1283,(R (R Z5206 u62 62) u126 126),Z1283,Z1283⟩,⟨(R u56 Z2066 56),Z5970,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2966,Z6914,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7128 u92 92),(R u65 Z30 65)⟩,⟨Z905,(R (R Z4797 u62 62) u126 126),(R Z7823 u116 116),Z905⟩,⟨Z1437,(R (R Z5441 u62 62) u126 126),Z1437,Z1437⟩,⟨(R u107 Z2274 107),(R (R Z6250 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z186,Z3560,(R (R (R Z7310 u16 16) u80 80) u92 92),Z186⟩,⟨Z1044,(R (R Z4964 u62 62) u126 126),Z1044,Z1044⟩,⟨(R u64 Z1643 64),Z5595,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2509 113),Z6478,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3739,Z7411,(R Z350 u87 87)⟩,⟨Z1155,(R (R Z5102 u78 78) u87 87),Z1155,Z1155⟩,⟨Z1967,(R (R Z5772 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2779,(R (R Z6766 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z519 43),(R Z4374 u87 87),(R Z7588 u92 92),(R u43 Z519 43)⟩,⟨Z1316,Z5265,Z1316,Z1316⟩,⟨(R Z2100 u120 120),(R (R Z6038 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2998 u126 126),(R Z6936 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R (R Z7181 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z934,(R (R Z4847 u62 62) u126 126),Z934,Z934⟩,⟨Z1497,Z5507,Z1497,Z1497⟩,⟨(R u109 Z2315 109),Z6294,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,(R (R (R Z7333 u16 16) u80 80) u92 92),(R u65 Z232 65)⟩,⟨Z1098,Z4994,Z1098,Z1098⟩,⟨Z1770,(R (R Z5645 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z6542 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3823,Z7440,(R Z378 u16 16)⟩,⟨(R u56 Z1208 56),(R Z5129 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1994,(R (R Z5809 u62 62) u126 126),Z1994,Z1994⟩,⟨(R Z2834 u120 120),Z6794,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4462 u62 62) u126 126),Z7639,(R Z588 u16 16)⟩,⟨Z1341,(R (R Z5310 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2197,Z6086,Z2197,Z2197⟩,⟨Z3067,Z6967,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,Z7223,(R u65 Z115 65)⟩,⟨(R Z988 u87 87),Z4882,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1536,(R Z5539 u87 87),Z1536,Z1536⟩,⟨(R u45 Z2333 45),Z6340,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,Z3641,(R (R (R Z7355 u16 16) u80 80) u92 92),Z277⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨Z1833,Z5697,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3881,(R Z7480 u116 116),Z406⟩,⟨(R Z1248 u87 87),(R Z5162 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2049,(R (R Z5852 u62 62) u126 126),Z2049,Z2049⟩,⟨(R u56 Z2852 56),(R Z6851 u116 116),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4616 u62 62) u126 126),(R Z7679 u116 116),(R u109 Z660 109)⟩,⟨Z1369,Z5349,Z1369,Z1369⟩,⟨(R u43 Z2225 43),(R Z6132 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3153 u126 126),Z7003,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,Z7078,(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R (R Z4754 u78 78) u87 87),Z7778,(R Z772 u80 80)⟩,⟨Z1424,(R (R Z5406 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u43 Z2246 43),(R Z6214 u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z166,Z3533,(R (R Z7295 u16 16) u80 80),Z166⟩,⟨Z1008,Z4929,Z1008,Z1008⟩,⟨(R u95 Z1614 95),(R Z5576 u87 87),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6436,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z323,Z3712,(R (R (R Z7388 u16 16) u80 80) u116 116),Z323⟩,⟨Z1140,(R Z5077 u78 78),Z1140,Z1140⟩,⟨(R u109 Z1925 109),(R (R Z5750 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R Z6715 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z495,Z4190,(R Z7552 u116 116),Z495⟩,⟨Z1304,(R Z5232 u87 87),Z1304,Z1304⟩,⟨Z2076,Z5986,Z2076,Z2076⟩,⟨(R Z2972 u62 62),(R (R Z6920 u16 16) u80 80),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R Z7140 u116 116),Z35⟩,⟨Z920,(R Z4814 u87 87),(R Z7843 u116 116),Z920⟩,⟨Z1472,(R (R Z5471 u62 62) u126 126),Z1472,Z1472⟩,⟨(R u107 Z2278 107),(R (R Z6258 u16 16) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z190,Z3572,(R (R (R Z7315 u16 16) u80 80) u116 116),Z190⟩,⟨Z1067,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1067,Z1067⟩,⟨Z1678,(R (R Z5606 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6486,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3760,Z7417,Z354⟩,⟨Z1164,(R (R Z5109 u78 78) u87 87),Z1164,Z1164⟩,⟨Z1979,(R (R Z5781 u62 62) u126 126),Z1979,Z1979⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6770 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4386 u87 87),(R Z7600 u116 116),(R u107 Z545 107)⟩,⟨Z1320,Z5271,Z1320,Z1320⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6048,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3028 107),Z6942,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R (R Z7185 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z957,(R (R Z4857 u62 62) u126 126),Z957,Z957⟩,⟨(R u95 Z1506 95),(R Z5514 u87 87),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2320 109),Z6304,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z247,Z3603,(R (R (R Z7338 u16 16) u80 80) u116 116),Z247⟩,⟨Z1102,(R (R Z5000 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1778,(R (R Z5661 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R (R Z6552 u92 92) u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z383,Z3843,(R (R Z7448 u92 92) u116 116),Z383⟩,⟨(R u56 Z1214 56),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2017,Z5818,Z2017,Z2017⟩,⟨(R (R Z2838 u87 87) u120 120),Z6802,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4508 u62 62) u126 126),(R Z7648 u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1351,(R Z5327 u87 87),Z1351,Z1351⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6972 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z7231,(R u65 Z127 65)⟩,⟨Z992,(R (R Z4896 u62 62) u126 126),Z992,Z992⟩,⟨Z1546,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1546,Z1546⟩,⟨(R u109 Z2356 109),Z6356,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z289,Z3660,(R (R (R Z7360 u16 16) u80 80) u92 92),Z289⟩,⟨Z1124,Z5028,Z1124,Z1124⟩,⟨Z1856,Z5706,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6638,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,Z7492,(R u65 Z437 65)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z5170 u62 62) u78 78) u126 126),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2053,(R (R Z5862 u62 62) u126 126),Z2053,Z2053⟩,⟨(R u56 Z2856 56),(R Z6874 u116 116),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z676,(R (R Z4668 u62 62) u126 126),(R Z7688 u92 92),Z676⟩,⟨(R Z1385 u31 31),(R (R Z5361 u62 62) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2229 107),(R Z6152 u116 116),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u95 Z3252 95),Z7007,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7092,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4765 u78 78),Z7785,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1428,(R (R Z5415 u62 62) u126 126),Z1428,Z1428⟩,⟨(R u43 Z2250 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z175,Z3545,(R (R Z7300 u16 16) u80 80),Z175⟩,⟨Z1021,Z4939,Z1021,Z1021⟩,⟨(R u95 Z1621 95),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u49 Z2495 49),(R Z6454 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z331,Z3718,(R (R Z7393 u16 16) u80 80),Z331⟩,⟨Z1144,(R Z5082 u78 78),Z1144,Z1144⟩,⟨Z1949,Z5754,Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z6727,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4262,(R Z7568 u92 92),Z505⟩,⟨Z1308,Z5239,Z1308,Z1308⟩,⟨Z2082,(R Z6010 u116 116),Z2082,Z2082⟩,⟨Z2987,(R (R Z6925 u16 16) u80 80),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3394,(R Z7163 u116 116),(R u1 Z39 1)⟩,⟨Z924,(R Z4823 u87 87),Z924,Z924⟩,⟨(R Z1488 u31 31),Z5485,(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 Z2306 45),(R (R Z6272 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z194,Z3581,(R (R (R Z7322 u16 16) u80 80) u92 92),Z194⟩,⟨(R Z1089 u87 87),Z4985,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5615 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z6498,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z3774,Z7423,Z360⟩,⟨(R Z1172 u31 31),(R Z5115 u78 78),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1985,Z5789,Z1985,Z1985⟩,⟨(R u56 Z2790 56),(R (R Z6775 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4398 u87 87),Z7619,(R u107 Z554 107)⟩,⟨Z1324,Z5289,Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6058,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),(R Z6954 u116 116),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,Z7191,(R u65 Z71 65)⟩,⟨Z962,Z4868,Z962,Z962⟩,⟨Z1520,(R Z5523 u87 87),Z1520,Z1520⟩,⟨(R u109 Z2324 109),Z6314,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z262,Z3616,(R (R (R Z7343 u16 16) u80 80) u92 92),Z262⟩,⟨Z1106,Z5006,Z1106,Z1106⟩,⟨Z1782,Z5672,Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6560 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z391,Z3849,(R Z7456 u116 116),Z391⟩,⟨(R u56 Z1219 56),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2028,(R (R Z5830 u62 62) u126 126),Z2028,Z2028⟩,⟨(R u56 Z2843 56),Z6815,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4556,(R Z7655 u116 116),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1355 u92 92),(R Z5333 u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2212 43),Z6112,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,Z6979,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7242,Z141⟩,⟨Z996,(R Z4904 u78 78),Z996,Z996⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R Z5557 u62 62) u87 87) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6374,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z296,Z3675,(R (R Z7366 u16 16) u80 80),Z296⟩,⟨Z1128,(R (R Z5040 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1863,Z5710,Z1863,Z1863⟩,⟨(R Z2626 u116 116),(R Z6656 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z455,Z4020,Z7503,Z455⟩,⟨Z1257,(R Z5177 u78 78),Z1257,Z1257⟩,⟨(R u56 Z2057 56),Z5899,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6887,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4701 u62 62) u126 126),Z7702,(R Z692 u16 16)⟩,⟨(R u95 Z1403 95),Z5374,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2234 107),Z6160,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3270 64),(R Z7027 u116 116),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z7107,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4781,Z7791,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1432,(R Z5426 u87 87),Z1432,Z1432⟩,⟨(R u107 Z2270 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z181,Z3553,(R (R Z7305 u16 16) u80 80),Z181⟩,⟨(R (R Z1039 u92 92) u116 116),Z4949,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1625,Z5588,Z1625,Z1625⟩,⟨(R u49 Z2505 49),Z6466,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z344,Z3733,Z7402,Z344⟩,⟨Z1149,(R (R Z5088 u78 78) u87 87),Z1149,Z1149⟩,⟨Z1962,Z5765,Z1962,Z1962⟩,⟨Z2734,(R (R Z6748 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z509,(R (R Z4308 u62 62) u126 126),Z7574,Z509⟩,⟨Z1312,Z5255,Z1312,Z1312⟩,⟨Z2090,Z6020,Z2090,Z2090⟩,⟨(R Z2994 u126 126),(R (R Z6930 u16 16) u80 80),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,(R (R Z7176 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z930,Z4829,Z930,Z930⟩,⟨(R u95 Z1493 95),(R (R Z5492 u62 62) u126 126),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u45 Z2311 45),(R (R Z6280 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R (R (R Z7327 u16 16) u80 80) u116 116),(R u65 Z221 65)⟩,⟨(R Z1094 u87 87),Z4990,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1755,(R (R Z5630 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6516 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z369,Z3810,(R Z7429 u116 116),Z369⟩,⟨Z1204,(R Z5124 u78 78),Z1204,Z1204⟩,⟨Z1990,Z5797,Z1990,Z1990⟩,⟨Z2802,Z6781,Z2802,Z2802⟩⟩,⟨⟨Z565,(R Z4412 u87 87),Z7628,Z565⟩,⟨Z1330,(R (R Z5296 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2175,Z6068,Z2175,Z2175⟩,⟨Z3052,Z6962,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7198,(R u1 Z91 1)⟩,⟨(R Z983 u87 87),Z4876,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1527,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1527,Z1527⟩,⟨(R u109 Z2328 109),(R Z6332 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z270,Z3633,(R (R (R Z7348 u16 16) u80 80) u116 116),Z270⟩,⟨Z1110,Z5015,Z1110,Z1110⟩,⟨(R u107 Z1818 107),(R (R Z5685 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z6582 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3866,Z7468,(R Z400 u80 80)⟩,⟨Z1238,(R Z5151 u78 78),Z1238,Z1238⟩,⟨Z2043,(R (R Z5841 u62 62) u126 126),Z2043,Z2043⟩,⟨(R u56 Z2847 56),(R Z6839 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4582 u62 62) u126 126),Z7669,(R u45 Z634 45)⟩,⟨Z1360,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2218 43),Z6122,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3145 109),(R (R Z6996 u92 92) u116 116),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z156,Z3505,(R Z7255 u92 92),Z156⟩,⟨Z1000,(R Z4909 u78 78),Z1000,Z1000⟩,⟨(R u95 Z1599 95),(R Z5566 u87 87),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6390,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z300,Z3682,(R (R (R Z7378 u16 16) u80 80) u116 116),Z300⟩,⟨Z1132,Z5055,Z1132,Z1132⟩,⟨(R Z1886 u116 116),(R (R Z5723 u62 62) u126 126),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2652,(R Z6676 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z472,(R (R Z4114 u62 62) u126 126),Z7513,Z472⟩,⟨Z1276,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1276,Z1276⟩,⟨(R u56 Z2061 56),Z5958,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2928 113),Z6904,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z696,Z4708,(R Z7737 u92 92),Z696⟩,⟨Z1416,(R (R Z5388 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u107 Z2238 107),Z6178,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3274 64),Z7032,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R (R Z7065 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z4743,(R Z7755 u92 92),(R (R Z748 u16 16) u31 31)⟩,⟨Z1421,(R (R Z5401 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u43 Z2243 43),Z6198,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z162,Z3522,Z7281,Z162⟩,⟨Z1005,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨(R u95 Z1608 95),(R Z5572 u87 87),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨Z2472,Z6416,Z2472,Z2472⟩⟩,⟨⟨Z310,Z3707,(R (R Z7384 u16 16) u80 80),Z310⟩,⟨Z1137,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1137,Z1137⟩,⟨(R u45 Z1892 45),(R (R Z5741 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2699 49),Z6692,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z483,(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z7527 u92 92),Z483⟩,⟨Z1286,Z5219,Z1286,Z1286⟩,⟨Z2067,Z5972,Z2067,Z2067⟩,⟨(R Z2968 u62 62),(R (R Z6917 u16 16) u80 80),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R Z7134 u92 92),(R u65 Z31 65)⟩,⟨Z906,Z4798,Z7827,Z906⟩,⟨Z1439,Z5451,Z1439,Z1439⟩,⟨(R u107 Z2275 107),(R (R Z6252 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z187,Z3561,(R (R Z7311 u16 16) u80 80),Z187⟩,⟨Z1063,(R Z4968 u87 87),Z1063,Z1063⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z5596 u62 62) u126 126),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u113 Z2510 113),Z6480,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3756,Z7412,(R Z351 u87 87)⟩,⟨Z1158,(R (R Z5104 u78 78) u87 87),Z1158,Z1158⟩,⟨Z1969,Z5774,Z1969,Z1969⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6767 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4375 u87 87),(R Z7593 u92 92),(R u43 Z522 43)⟩,⟨Z1317,(R (R Z5266 u62 62) u126 126),Z1317,Z1317⟩,⟨(R Z2101 u120 120),(R (R Z6040 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2999,Z6937,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R (R Z7182 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z936,Z4848,Z936,Z936⟩,⟨(R u95 Z1503 95),(R (R Z5508 u62 62) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2316 109),Z6296,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3598,(R (R Z7334 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1099,Z4996,Z1099,Z1099⟩,⟨Z1772,(R (R Z5650 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z6546 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3828,Z7442,(R Z379 u16 16)⟩,⟨Z1209,(R Z5130 u78 78),Z1209,Z1209⟩,⟨Z1995,(R (R Z5814 u62 62) u126 126),Z1995,Z1995⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6796 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z589,(R (R Z4464 u62 62) u126 126),(R Z7643 u92 92),Z589⟩,⟨Z1342,(R (R Z5312 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2200,Z6088,Z2200,Z2200⟩,⟨(R u64 Z3070 64),Z6968,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,Z7227,(R u65 Z117 65)⟩,⟨Z989,Z4886,Z989,Z989⟩,⟨Z1540,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1540,Z1540⟩,⟨(R u45 Z2334 45),Z6342,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z283,Z3652,(R (R (R Z7356 u16 16) u80 80) u92 92),Z283⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨Z1837,Z5699,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7481 u116 116),(R u1 Z414 1)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z5163 u62 62) u78 78) u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2050,(R (R Z5855 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u56 Z2853 56),Z6853,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4620,(R Z7680 u116 116),(R u109 Z663 109)⟩,⟨(R Z1381 u31 31),(R (R Z5350 u62 62) u126 126),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2226 107),Z6134,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,(R Z7004 u116 116),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,Z7086,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u78 78),(R Z7782 u116 116),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1425,Z5409,Z1425,Z1425⟩,⟨(R u43 Z2247 43),Z6218,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z167,Z3540,(R (R Z7296 u16 16) u80 80),Z167⟩,⟨Z1009,Z4934,Z1009,Z1009⟩,⟨(R u95 Z1617 95),(R Z5578 u87 87),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6440,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z324,Z3713,(R (R (R Z7389 u16 16) u80 80) u116 116),Z324⟩,⟨Z1141,(R Z5079 u78 78),Z1141,Z1141⟩,⟨(R u109 Z1931 109),Z5751,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z6716,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4246 u62 62) u126 126),(R Z7557 u116 116),Z499⟩,⟨Z1305,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1305,Z1305⟩,⟨Z2077,(R Z5990 u92 92),Z2077,Z2077⟩,⟨Z2975,(R (R Z6921 u16 16) u80 80),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7141,(R u1 Z36 1)⟩,⟨Z921,(R Z4815 u87 87),(R Z7844 u116 116),Z921⟩,⟨Z1473,Z5478,Z1473,Z1473⟩,⟨(R u45 Z2299 45),(R (R Z6260 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z191,Z3574,(R (R Z7316 u16 16) u80 80),Z191⟩,⟨Z1068,Z4979,Z1068,Z1068⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5609,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6488,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z356,Z3761,(R Z7418 u116 116),Z356⟩,⟨Z1167,(R (R Z5112 u78 78) u87 87),Z1167,Z1167⟩,⟨Z1981,Z5782,Z1981,Z1981⟩,⟨(R Z2785 u126 126),(R (R Z6772 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4388 u87 87),Z7601,(R u107 Z547 107)⟩,⟨Z1321,Z5272,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6052,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3031 107),Z6943,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R (R Z7186 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z958,Z4859,Z958,Z958⟩,⟨(R u95 Z1507 95),(R Z5515 u87 87),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2321 109),Z6306,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z249,Z3613,(R (R Z7339 u16 16) u80 80),Z249⟩,⟨Z1103,Z5001,Z1103,Z1103⟩,⟨Z1779,Z5664,Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R Z6554 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z385,Z3845,(R Z7449 u92 92),Z385⟩,⟨Z1215,(R Z5138 u78 78),Z1215,Z1215⟩,⟨Z2018,Z5820,Z2018,Z2018⟩,⟨(R Z2839 u87 87),Z6809,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z613 u80 80),Z4512,(R Z7650 u92 92),(R Z613 u80 80)⟩,⟨Z1352,(R Z5328 u87 87),Z1352,Z1352⟩,⟨Z2204,(R (R Z6106 u16 16) u80 80),Z2204,Z2204⟩,⟨(R (R Z3102 u92 92) u116 116),Z6973,(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,Z7234,(R u65 Z128 65)⟩,⟨Z993,Z4897,Z993,Z993⟩,⟨Z1547,(R Z5553 u87 87),Z1547,Z1547⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z292,Z3671,(R (R Z7363 u16 16) u80 80),Z292⟩,⟨Z1125,Z5033,Z1125,Z1125⟩,⟨Z1858,(R (R Z5707 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6642,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3966 u62 62) u126 126),(R Z7496 u116 116),(R u65 Z440 65)⟩,⟨(R Z1253 u120 120),(R Z5171 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2054,(R (R Z5866 u62 62) u126 126),Z2054,Z2054⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6878,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z677,(R (R Z4686 u62 62) u126 126),(R Z7691 u92 92),Z677⟩,⟨(R u95 Z1397 95),Z5363,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2230 107),Z6154,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u95 Z3255 95),Z7018,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,Z7098,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4766 u62 62) u78 78) u126 126),(R Z7787 u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1429,Z5416,Z1429,Z1429⟩,⟨(R u43 Z2251 43),(R (R Z6236 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z176,Z3546,(R (R Z7301 u16 16) u80 80),Z176⟩,⟨Z1027,Z4940,Z1027,Z1027⟩,⟨(R u95 (R Z1622 u87 87) 95),(R Z5585 u87 87),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨(R u49 Z2496 49),(R Z6456 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z333,Z3719,Z7398,Z333⟩,⟨Z1145,(R Z5085 u78 78),Z1145,Z1145⟩,⟨Z1955,Z5758,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z6728,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4294,Z7569,(R Z506 u78 78)⟩,⟨Z1309,Z5244,Z1309,Z1309⟩,⟨Z2084,(R Z6012 u116 116),Z2084,Z2084⟩,⟨Z2988,(R (R (R Z6927 u16 16) u80 80) u116 116),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,Z7167,(R u1 Z40 1)⟩,⟨Z925,(R (R (R Z4824 u62 62) u87 87) u126 126),Z925,Z925⟩,⟨(R Z1489 u31 31),(R (R Z5486 u62 62) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2308 45),(R (R (R Z6274 u16 16) u80 80) u116 116),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3582,(R (R Z7323 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1090 u87 87),Z4986,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1731,Z5617,Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z6506,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z363,Z3794,(R Z7424 u92 92),Z363⟩,⟨(R Z1173 u31 31),(R Z5119 u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1986,Z5791,Z1986,Z1986⟩,⟨(R u56 Z2795 56),(R (R Z6776 u16 16) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4400 u87 87),(R Z7623 u116 116),(R u107 Z557 107)⟩,⟨Z1325,(R (R Z5290 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2155,(R Z6062 u92 92),Z2155,Z2155⟩,⟨(R u107 Z3042 107),Z6959,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z87,Z3455,(R Z7192 u92 92),Z87⟩,⟨Z970,Z4869,Z970,Z970⟩,⟨Z1522,(R Z5525 u87 87),Z1522,Z1522⟩,⟨(R u109 Z2325 109),Z6316,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z263,Z3618,(R (R Z7344 u16 16) u80 80),Z263⟩,⟨Z1107,Z5009,Z1107,Z1107⟩,⟨Z1784,(R (R Z5678 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z6562 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z392,Z3854,Z7457,Z392⟩,⟨(R u56 Z1220 56),(R Z5148 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2029,(R (R Z5835 u62 62) u126 126),Z2029,Z2029⟩,⟨(R u56 Z2844 56),(R Z6819 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4560,Z7656,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1356 u92 92),(R Z5334 u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2213 43),Z6114,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3119 45),Z6980,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z146,Z3500,Z7246,Z146⟩,⟨Z997,(R Z4905 u78 78),Z997,Z997⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5558 u87 87),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6382 u116 116),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3677,(R (R Z7367 u16 16) u80 80),(R Z297 u78 78)⟩,⟨Z1129,(R (R Z5045 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1876,Z5711,Z1876,Z1876⟩,⟨(R u56 Z2645 56),Z6658,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z459,(R (R Z4042 u62 62) u126 126),Z7506,Z459⟩,⟨Z1260,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1260,Z1260⟩,⟨Z2058,Z5907,Z2058,Z2058⟩,⟨(R u56 Z2863 56),Z6892,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4702 u62 62) u126 126),(R Z7734 u92 92),(R Z693 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5380 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2235 107),Z6162,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3271 64),(R Z7028 u116 116),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z7109,(R u65 Z27 65)⟩,⟨Z883,(R (R Z4782 u62 62) u126 126),Z7792,Z883⟩,⟨Z1433,(R Z5428 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2271 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z182,Z3555,(R (R Z7307 u16 16) u80 80),Z182⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z4950 u62 62) u126 126),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1636,Z5589,Z1636,Z1636⟩,⟨(R u113 Z2506 113),Z6468,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3735,Z7405,(R Z347 u87 87)⟩,⟨Z1151,(R Z5091 u78 78),Z1151,Z1151⟩,⟨Z1964,(R (R Z5766 u62 62) u126 126),Z1964,Z1964⟩,⟨(R u56 Z2750 56),Z6757,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4362 u62 62) u126 126),Z7576,(R Z510 u78 78)⟩,⟨Z1313,(R (R Z5256 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2093,Z6022,Z2093,Z2093⟩,⟨(R Z2995 u126 126),Z6932,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,(R (R Z7177 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z931,(R (R Z4836 u62 62) u126 126),Z931,Z931⟩,⟨(R u95 Z1494 95),(R (R Z5497 u62 62) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2312 45),(R (R Z6282 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3593,(R (R Z7328 u16 16) u80 80),(R u65 Z225 65)⟩,⟨Z1095,Z4991,Z1095,Z1095⟩,⟨Z1756,(R (R Z5636 u62 62) u126 126),Z1756,Z1756⟩,⟨Z2522,Z6518,Z2522,Z2522⟩⟩,⟨⟨Z372,Z3813,Z7430,Z372⟩,⟨(R u56 Z1205 56),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1991,(R (R Z5800 u62 62) u126 126),Z1991,Z1991⟩,⟨Z2807,Z6784,Z2807,Z2807⟩⟩,⟨⟨Z579,(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z7633 u92 92),Z579⟩,⟨Z1338,(R (R Z5301 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2176,Z6074,Z2176,Z2176⟩,⟨Z3056,Z6964,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,Z7200,(R u1 Z99 1)⟩,⟨(R Z984 u87 87),Z4878,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1530,(R Z5533 u87 87),Z1530,Z1530⟩,⟨Z2329,Z6334,Z2329,Z2329⟩⟩,⟨⟨Z272,Z3635,(R (R Z7349 u16 16) u80 80),Z272⟩,⟨Z1111,Z5016,Z1111,Z1111⟩,⟨(R u107 Z1819 107),Z5686,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6586,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z402,Z3868,Z7475,Z402⟩,⟨Z1239,(R Z5152 u78 78),Z1239,Z1239⟩,⟨Z2044,Z5842,Z2044,Z2044⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z6843 u92 92) u116 116),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4584 u62 62) u126 126),Z7670,(R u45 Z637 45)⟩,⟨Z1362,(R Z5339 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2222 43),Z6124,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3147 109),(R Z6997 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z158,Z3506,Z7261,Z158⟩,⟨Z1001,(R Z4910 u78 78),Z1001,Z1001⟩,⟨(R u95 Z1601 95),(R Z5567 u87 87),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6392,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z305,Z3683,(R (R Z7379 u16 16) u80 80),Z305⟩,⟨Z1133,(R (R Z5056 u62 62) u126 126),Z1133,Z1133⟩,⟨(R Z1887 u116 116),Z5729,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2681,(R Z6678 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z475,(R (R Z4116 u62 62) u126 126),Z7516,Z475⟩,⟨Z1278,(R Z5194 u87 87),Z1278,Z1278⟩,⟨Z2062,Z5962,Z2062,Z2062⟩,⟨(R u113 Z2934 113),Z6905,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4724 u62 62) u126 126),(R Z7738 u92 92),(R Z697 u16 16)⟩,⟨Z1417,Z5394,Z1417,Z1417⟩,⟨(R u107 Z2239 107),Z6186,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (R Z7055 u16 16) u80 80),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33978 ok33978)
