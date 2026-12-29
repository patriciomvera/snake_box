import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s33195 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199939) (lf 3589) (lf 3589)) (node (lf 8141329) (lf 30102568976) (lf 8141329) (lf 8141329)) (node (lf 25685227179) (lf 15348108648484) (lf 25685227179) (lf 25685227179)) (node (lf 108187) (lf 9018901463585812) (lf 108187) (lf 108187))) (node (node (lf 4758337233298133510) (lf 207155) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 5372024290913567754) (lf 15414394376222) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25683648159) (lf 15349993995324) (lf 25683648159) (lf 25683648159)) (node (lf 8530729332999330) (lf 9020278000614436) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23526186631) (lf 202083) (lf 23526186631) (lf 23526186631)) (node (lf 23802500751) (lf 33868019756) (lf 23802500751) (lf 23802500751)) (node (lf 61710027) (lf 12250341467144) (lf 61710027) (lf 61710027)) (node (lf 17348774959276) (lf 8175029235770410) (lf 17348774959276) (lf 17348774959276))) (node (node (lf 4973805503337735172) (lf 47269428) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15717393957) (lf 33881651296) (lf 15717393957) (lf 15717393957)) (node (lf 32941386389) (lf 6274931663331340) (lf 32941386389) (lf 32941386389)) (node (lf 125673) (lf 13081954516028) (lf 125673) (lf 125673)))) (node (node (node (lf 83591) (lf 198933) (lf 83591) (lf 83591)) (node (lf 91811) (lf 25004373016) (lf 91811) (lf 91811)) (node (lf 8809175004832938) (lf 14522670142502) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 59095765) (lf 13076585806868) (lf 59095765) (lf 59095765))) (node (node (lf 3938827) (lf 205117) (lf 3938827) (lf 3938827)) (node (lf 8199099941) (lf 34132786206) (lf 8199099941) (lf 8199099941)) (node (lf 13578312261) (lf 16798749354088) (lf 13578312261) (lf 13578312261)) (node (lf 60132005) (lf 9018903879504934) (lf 60132005) (lf 60132005))) (node (node (lf 7259959083474566) (lf 215971) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32123997839) (lf 24474840116) (lf 32123997839) (lf 32123997839)) (node (lf 53840525) (lf 16785836384264) (lf 53840525) (lf 53840525)) (node (lf 34288279215) (lf 17615036653610) (lf 34288279215) (lf 34288279215))) (node (node (lf 14433815) (lf 66143868) (lf 14433815) (lf 14433815)) (node (lf 32930883221) (lf 14525346642952) (lf 32930883221) (lf 32930883221)) (node (lf 36375) (lf 8175712404011020) (lf 36375) (lf 36375)) (node (lf 66975419) (lf 8176268870715454) (lf 66975419) (lf 66975419)))) (node (node (node (lf 18106885) (lf 220447) (lf 18106885) (lf 18106885)) (node (lf 8034429470852228) (lf 20508) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 11122461266434076) (lf 14525087119402) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 33866329) (lf 6204153822991396) (lf 33866329) (lf 33866329))) (node (node (lf 10346576397) (lf 212301) (lf 10346576397) (lf 10346576397)) (node (lf 25413638797) (lf 14592710305832) (lf 25413638797) (lf 25413638797)) (node (lf 20746823) (lf 9017388024473608) (lf 20746823) (lf 20746823)) (node (lf 24753131261992) (lf 6697972254930982) (lf 24753131261992) (lf 24753131261992))) (node (node (lf 12853773) (lf 13420736819216) (lf 12853773) (lf 12853773)) (node (lf 20897309677584) (lf 28501911606) (lf 20897309677584) (lf 20897309677584)) (node (lf 15283559959694) (lf 9017388561344524) (lf 15283559959694) (lf 15283559959694)) (node (lf 8813030826419378) (lf 9020142172272688) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40185481) (lf 13763241588752) (lf 40185481) (lf 40185481)) (node (lf 10915272581735446) (lf 14526153000972) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8670640303869078) (lf 9023985631160332) (lf 8670640303869078) (lf 8670640303869078)) (lf 66448061))) (node (node (node (lf 37556871) (lf 207147) (lf 37556871) (lf 37556871)) (node (lf 8104935922943110) (lf 14593515615260) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062196791) (lf 15972895346736) (lf 17062196791) (lf 17062196791)) (node (lf 6381115388755739682) (lf 9019315927932964) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 14041895736452) (lf 221525) (lf 14041895736452) (lf 14041895736452)) (node (lf 14914708015) (lf 14183613110312) (lf 14914708015) (lf 14914708015)) (node (lf 5912387943877872648) (lf 6626362533106696) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772907) (lf 8389845784776742) (lf 62772907) (lf 62772907))) (node (node (lf 23660402824) (lf 99868) (lf 23660402824) (lf 23660402824)) (node (lf 25146780339) (lf 28506630216) (lf 25146780339) (lf 25146780339)) (node (lf 43603) (lf 6696456936770572) (lf 43603) (lf 43603)) (node (lf 34021419701) (lf 9023578146135088) (lf 34021419701) (lf 34021419701))) (node (node (lf 7612941) (lf 17336668016656) (lf 7612941) (lf 7612941)) (node (lf 93849) (lf 14522128550932) (lf 93849) (lf 93849)) (node (lf 111257) (lf 5992633124538388) (lf 111257) (lf 111257)) (lf 9024756340350142)))) (node (node (node (node (lf 5639) (lf 205711) (lf 5639) (lf 5639)) (node (lf 25443857) (lf 7895062595801104) (lf 25443857) (lf 25443857)) (node (lf 25416263323) (lf 15349719267364) (lf 25416263323) (lf 25416263323)) (node (lf 8811378329097370) (lf 8597101312237588) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 27017941639) (lf 220469) (lf 27017941639) (lf 27017941639)) (node (lf 31587130027) (lf 6345165384997918) (lf 31587130027) (lf 31587130027)) (node (lf 13150432353438) (lf 16383604743228) (lf 13150432353438) (lf 13150432353438)) (node (lf 27576869) (lf 16789594480676) (lf 27576869) (lf 27576869))) (node (node (lf 27829019279) (lf 209257) (lf 27829019279) (lf 27829019279)) (node (lf 32124526247) (lf 24473267246) (lf 32124526247) (lf 32124526247)) (node (lf 10354461197) (lf 6909074462504968) (lf 10354461197) (lf 10354461197)) (node (lf 12885122300288046) (lf 8175716430542890) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 24333593235) (lf 48842298) (lf 24333593235) (lf 24333593235)) (node (lf 15719492117) (lf 15343269451784) (lf 15719492117) (lf 15719492117)) (node (lf 8600134121530516) (lf 12113439383564) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 119513) (lf 13494271379516) (lf 119513) (lf 119513)))) (node (node (node (lf 99979) (lf 211225) (lf 99979) (lf 99979)) (node (lf 5262036981152760836) (lf 28494047256) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8809174868251802) (lf 15349719791654) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 66435797) (lf 15962810130452) (lf 66435797) (lf 66435797))) (node (node (lf 40704651) (lf 203071) (lf 40704651) (lf 40704651)) (node (lf 6588484109) (lf 45111336) (lf 6588484109) (lf 6588484109)) (node (lf 28642218693) (lf 5005819820644360) (lf 28642218693) (lf 28642218693)) (node (lf 29150759) (lf 6908253855309862) (lf 29150759) (lf 29150759))) (node (node (lf 4464141) (lf 212349) (lf 4464141) (lf 4464141)) (node (lf 8385998717799566) (lf 27427641396) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14919441935) (lf 9023985094289416) (lf 14919441935) (lf 14919441935)) (node (lf 122545) (lf 6908392636441648) (lf 122545) (lf 122545))) (node (node (lf 48050839) (lf 14595423774792) (lf 48050839) (lf 48050839)) (node (lf 47532693) (lf 15971274248200) (lf 47532693) (lf 47532693)) (node (lf 111303) (lf 13075512065036) (lf 111303) (lf 111303)) (node (lf 129661) (lf 16793889448004) (lf 129661) (lf 129661)))) (node (node (node (lf 51712645) (lf 204069) (lf 51712645) (lf 51712645)) (node (lf 5299825684777029154) (lf 11980286482460) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25416264365) (lf 28364546090) (lf 25416264365) (lf 25416264365)) (node (lf 30257297624) (lf 11704343745572) (lf 30257297624) (lf 30257297624))) (node (node (lf 4830535840238408708) (lf 210255) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 45435533) (lf 48788520) (lf 45435533) (lf 45435533)) (node (lf 60661447) (lf 6625950216243208) (lf 60661447) (lf 60661447)) (node (lf 119525) (lf 8386822127777830) (lf 119525) (lf 119525))) (node (node (lf 21242377) (lf 13425300239376) (lf 21242377) (lf 21242377)) (node (lf 46489261) (lf 8952248134058038) (lf 46489261) (lf 46489261)) (node (lf 10892384841) (lf 6274107029604364) (lf 10892384841) (lf 10892384841)) (node (lf 13096641922902068) (lf 9020279611227184) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14863981684872) (lf 6062589015505936) (lf 14863981684872) (lf 14863981684872)) (node (lf 48064151) (lf 14521858541582) (lf 48064151) (lf 48064151)) (node (lf 25473609) (lf 6626088460504078) (lf 25473609) (lf 25473609)) (lf 130687))) (node (node (node (lf 39657095) (lf 216367) (lf 39657095) (lf 39657095)) (node (lf 6587436553) (lf 55617564) (lf 6587436553) (lf 6587436553)) (node (lf 8470158879) (lf 17620552187952) (lf 8470158879) (lf 8470158879)) (node (lf 117443) (lf 8597240898675748) (lf 117443) (lf 117443))) (node (node (lf 10615529999) (lf 210267) (lf 10615529999) (lf 10615529999)) (node (lf 14910510631) (lf 6345167264046124) (lf 14910510631) (lf 14910510631)) (node (lf 31329718981) (lf 8174474916549640) (lf 31329718981) (lf 31329718981)) (node (lf 120525) (lf 9023576803957798) (lf 120525) (lf 120525))) (node (node (lf 40708755) (lf 33874049052) (lf 40708755) (lf 40708755)) (node (lf 32662972051) (lf 27702369356) (lf 32662972051) (lf 32662972051)) (node (lf 108179) (lf 8596413043723276) (lf 108179) (lf 108179)) (node (lf 130807) (lf 8386823738390578) (lf 130807) (lf 130807))) (node (node (lf 5119330265992800268) (lf 23391656976) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8471737907) (lf 12939147638804) (lf 8471737907) (lf 8471737907)) (node (lf 38427) (lf 6696320571557908) (lf 38427) (lf 38427)) (lf 8989227831901374)))) (node (node (node (node (lf 4650039322884967428) (lf 220075) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25440785) (lf 10878088920088) (lf 25440785) (lf 25440785)) (node (lf 25684698795) (lf 28362973220) (lf 25684698795) (lf 25684698795)) (node (lf 32817757) (lf 12251952079892) (lf 32817757) (lf 32817757))) (node (node (lf 27017945737) (lf 219447) (lf 27017945737) (lf 27017945737)) (node (lf 8245948290520738) (lf 24469072926) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17480430476446) (lf 17622165946428) (lf 17480430476446) (lf 17480430476446)) (node (lf 119525) (lf 9023988852385828) (lf 119525) (lf 119525))) (node (node (lf 23529856647) (lf 205711) (lf 23529856647) (lf 23529856647)) (node (lf 25681548967) (lf 27694505006) (lf 25681548967) (lf 25681548967)) (node (lf 11686719445829644) (lf 9020136803563528) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 66969319) (lf 8175853869497386) (lf 66969319) (lf 66969319))) (node (node (lf 12389946041476) (lf 53560908) (lf 12389946041476) (lf 12389946041476)) (node (lf 10844766129637396) (lf 15346490689544) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 45639) (lf 6626912825795596) (lf 45639) (lf 45639)) (node (lf 32831035) (lf 15968178839612) (lf 32831035) (lf 32831035)))) (node (node (node (lf 68101) (lf 212253) (lf 68101) (lf 68101)) (node (lf 5263726381305709572) (lf 7472851201331224) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16793237045) (lf 15971282112550) (lf 16793237045) (lf 16793237045)) (node (lf 48719) (lf 5992772710976548) (lf 48719) (lf 48719))) (node (node (lf 53288587) (lf 202053) (lf 53288587) (lf 53288587)) (node (lf 23801976461) (lf 45636648) (lf 23801976461) (lf 23801976461)) (node (lf 30791801541) (lf 6694669693491208) (lf 30791801541) (lf 30791801541)) (node (lf 62770887) (lf 9019316196368422) (lf 62770887) (lf 62770887))) (node (node (lf 6581132809) (lf 219517) (lf 6581132809) (lf 6581132809)) (node (lf 90673) (lf 33870116916) (lf 90673) (lf 90673)) (node (lf 6020685853485732934) (lf 6272595201104908) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34422247600) (lf 8597242509288496) (lf 34422247600) (lf 34422247600))) (node (node (lf 48053911) (lf 17347424090208) (lf 48053911) (lf 48053911)) (node (lf 32930876053) (lf 14519710525452) (lf 32930876053) (lf 32930876053)) (node (lf 126675) (lf 8598474628040716) (lf 126675) (lf 126675)) (node (lf 13378874296023100) (lf 17624163474512) (lf 13378874296023100) (lf 13378874296023100)))) (node (node (node (lf 43330181) (lf 200999) (lf 43330181) (lf 43330181)) (node (lf 24607805063) (lf 14591636559900) (lf 24607805063) (lf 24607805063)) (node (lf 25416001708) (lf 17620550615082) (lf 25416001708) (lf 25416001708)) (node (lf 52837) (lf 6274934884556836) (lf 52837) (lf 52837))) (node (node (lf 27560057483) (lf 218447) (lf 27560057483) (lf 27560057483)) (node (lf 6589011495) (lf 55617576) (lf 6589011495) (lf 6589011495)) (node (lf 102985) (lf 9018487536109576) (lf 102985) (lf 102985)) (node (lf 120427) (lf 13079001725990) (lf 120427) (lf 120427))) (node (node (lf 23794622093) (lf 13424765463576) (lf 23794622093) (lf 23794622093)) (node (lf 91699) (lf 28502960186) (lf 91699) (lf 91699)) (node (lf 10892382737) (lf 11288805656588) (lf 10892382737) (lf 10892382737)) (node (lf 64349877) (lf 9020691928090672) (lf 64349877) (lf 64349877))) (node (node (lf 15482395) (lf 8947707548285968) (lf 15482395) (lf 15482395)) (node (lf 64847543) (lf 14525079779342) (lf 64847543) (lf 64847543)) (node (lf 56994505) (lf 6697144399978510) (lf 56994505) (lf 56994505)) (lf 6886012574026480702))) (node (node (node (lf 52252295) (lf 201009) (lf 52252295) (lf 52252295)) (node (lf 14105727525) (lf 14045636759580) (lf 14105727525) (lf 14105727525)) (node (lf 11192967450090526) (lf 12943177316402) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 118467) (lf 12941294336036) (lf 118467) (lf 118467))) (node (node (lf 4865508142411944966) (lf 207763) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8468057615) (lf 6556823253969964) (lf 8468057615) (lf 8468057615)) (node (lf 15969948371080) (lf 6626774849970184) (lf 15969948371080) (lf 15969948371080)) (node (lf 129765) (lf 6697148158074922) (lf 129765) (lf 129765))) (node (node (lf 7400970914441363) (lf 83496) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8527149196461202) (lf 34144844876) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15725791765) (lf 6626363069977612) (lf 15725791765) (lf 15725791765)) (node (lf 64874167) (lf 8176267260102706) (lf 64874167) (lf 64874167))) (node (node (lf 5155429569463331854) (lf 24196966416) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202774043) (lf 15971277393940) (lf 8202774043) (lf 8202774043)) (node (lf 113363) (lf 8596276678510612) (lf 113363) (lf 113363)) (lf 67501821)))) (node (node (node (node (lf 83589) (lf 203021) (lf 83589) (lf 83589)) (node (lf 26147) (lf 23125317656) (lf 26147) (lf 26147)) (node (lf 33738815147) (lf 16383598451748) (lf 33738815147) (lf 33738815147)) (node (lf 24422941) (lf 12939146852372) (lf 24422941) (lf 24422941))) (node (node (lf 13764332424324) (lf 215355) (lf 13764332424324) (lf 13764332424324)) (node (lf 88621) (lf 27690310686) (lf 88621) (lf 88621)) (node (lf 102083) (lf 16795922131006) (lf 102083) (lf 102083)) (node (lf 117445) (lf 6696735304340518) (lf 117445) (lf 117445))) (node (node (lf 6132957785691270) (lf 205173) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32128196267) (lf 34136980526) (lf 32128196267) (lf 32128196267)) (node (lf 53843653) (lf 8386955540200456) (lf 53843653) (lf 53843653)) (node (lf 66969263) (lf 8176266186360874) (lf 66969263) (lf 66969263))) (node (node (lf 14592727393412) (lf 55658068) (lf 14592727393412) (lf 14592727393412)) (node (lf 64318131) (lf 15348101308424) (lf 64318131) (lf 64318131)) (node (lf 61011) (lf 9019450145661964) (lf 61011) (lf 61011)) (node (lf 66451179) (lf 9023167439884348) (lf 66451179) (lf 66451179)))) (node (node (node (lf 9705989) (lf 220445) (lf 9705989) (lf 9705989)) (node (lf 12392634598532) (lf 41434140) (lf 12392634598532) (lf 12392634598532)) (node (lf 8201198109) (lf 17622160179238) (lf 8201198109) (lf 8201198109)) (node (lf 114383) (lf 11429465836580) (lf 114383) (lf 114383))) (node (node (lf 72205) (lf 211273) (lf 72205) (lf 72205)) (node (lf 49633963) (lf 17478134029352) (lf 49633963) (lf 49633963)) (node (lf 8036082504795268) (lf 6624438387743752) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8671741968485542) (lf 12254367999014) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10884489743) (lf 215423) (lf 10884489743) (lf 10884489743)) (node (lf 6588486161) (lf 25012237366) (lf 6588486161) (lf 6588486161)) (node (lf 6020685853350202382) (lf 6202638773266444) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65923827) (lf 12942904948784) (lf 65923827) (lf 65923827))) (node (node (lf 6564361) (lf 8876926486720528) (lf 6564361) (lf 6564361)) (node (lf 8470160919) (lf 14523468636172) (lf 8470160919) (lf 8470160919)) (node (lf 114327) (lf 16786373255180) (lf 114327) (lf 114327)) (lf 67500789))) (node (node (node (lf 69127) (lf 197931) (lf 69127) (lf 69127)) (node (lf 12530342511750) (lf 47212572) (lf 12530342511750) (lf 12530342511750)) (node (lf 33872505004) (lf 15349990849584) (lf 33872505004) (lf 33872505004)) (node (lf 54887) (lf 12116660609060) (lf 54887) (lf 54887))) (node (node (lf 11839114384516) (lf 212309) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468586023) (lf 14045636759592) (lf 8468586023) (lf 8468586023)) (node (lf 14116233801) (lf 8174200038640648) (lf 14116233801) (lf 14116233801)) (node (lf 120523) (lf 8598478117701670) (lf 120523) (lf 120523))) (node (node (lf 19498866824) (lf 26221245468) (lf 19498866824) (lf 19498866824)) (node (lf 5516420955310679586) (lf 8881879926227002) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040392721) (lf 9018488072980492) (lf 13040392721) (lf 13040392721)) (node (lf 66448053) (lf 17615841959984) (lf 66448053) (lf 66448053))) (node (node (lf 49100435) (lf 13763241594896) (lf 49100435) (lf 49100435)) (node (lf 25683644055) (lf 15971275821070) (lf 25683644055) (lf 25683644055)) (node (lf 115417) (lf 8175712672446478) (lf 115417) (lf 115417)) (lf 34560931519))) (node (node (node (lf 9804456457) (lf 197939) (lf 9804456457) (lf 9804456457)) (node (lf 7931189803) (lf 12390725865502) (lf 7931189803) (lf 7931189803)) (node (lf 34275686071) (lf 15972895871026) (lf 34275686071) (lf 34275686071)) (node (lf 120483) (lf 9020140561659940) (lf 120483) (lf 120483))) (node (node (lf 21378702987) (lf 217441) (lf 21378702987) (lf 21378702987)) (node (lf 5444222897855679502) (lf 27425544236) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 20748875) (lf 8174887233413128) (lf 20748875) (lf 20748875)) (node (lf 129709) (lf 8597104265027626) (lf 129709) (lf 129709))) (node (node (lf 11416121877) (lf 13424771230766) (lf 11416121877) (lf 11416121877)) (node (lf 8201201189) (lf 34145369166) (lf 8201201189) (lf 8201201189)) (node (lf 6128983214008076308) (lf 8174475453420556) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 131831) (lf 8389847395389490) (lf 131831) (lf 131831))) (node (node (lf 15281266963598) (lf 26881331216) (lf 15281266963598) (lf 15281266963598)) (node (lf 16525325875) (lf 15346766466084) (lf 16525325875) (lf 16525325875)) (node (lf 128735) (lf 9018626585676820) (lf 128735) (lf 128735)) (lf 131837))))) (node (node (node (node (node (lf 5637) (lf 201607) (lf 5637) (lf 5637)) (node (lf 25443869) (lf 33860679696) (lf 25443869) (lf 25443869)) (node (lf 25685227163) (lf 14523743364132) (lf 25685227163) (lf 25685227163)) (node (lf 128715) (lf 6274932737073172) (lf 128715) (lf 128715))) (node (node (lf 4758337233298133508) (lf 208179) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 5372024291182003210) (lf 17475986542622) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34275684015) (lf 14526165583932) (lf 34275684015) (lf 34275684015)) (node (lf 117349) (lf 13491050154020) (lf 117349) (lf 117349))) (node (node (lf 27821153927) (lf 199017) (lf 27821153927) (lf 27821153927)) (node (lf 32124526251) (lf 34136456236) (lf 32124526251) (lf 32124526251)) (node (lf 54367883) (lf 8175024672367624) (lf 54367883) (lf 54367883)) (node (lf 122479) (lf 6697972791801898) (lf 122479) (lf 122479))) (node (node (lf 4974933052512019460) (lf 51210292) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15717393941) (lf 34150087776) (lf 15717393941) (lf 15717393941)) (node (lf 32939281045) (lf 6626775386841100) (lf 32939281045) (lf 32939281045)) (node (lf 125657) (lf 8175856285416508) (lf 125657) (lf 125657)))) (node (node (node (lf 99975) (lf 202005) (lf 99975) (lf 99975)) (node (lf 84517) (lf 26883428376) (lf 84517) (lf 84517)) (node (lf 8809175004832922) (lf 15348109172774) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59095757) (lf 8598063384919060) (lf 59095757) (lf 59095757))) (node (node (lf 11278859) (lf 207165) (lf 11278859) (lf 11278859)) (node (lf 6051088909) (lf 8951007962242078) (lf 6051088909) (lf 6051088909)) (node (lf 5840188786643076100) (lf 17623383081064) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118375) (lf 6274935152992294) (lf 118375) (lf 118375))) (node (node (lf 7259959083209862) (lf 199555) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32128196239) (lf 25011713076) (lf 32128196239) (lf 32128196239)) (node (lf 58038925) (lf 17610473250824) (lf 58038925) (lf 58038925)) (node (lf 8953285932850350) (lf 8600952555753514) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 40185491) (lf 66160252) (lf 40185491) (lf 40185491)) (node (lf 49638053) (lf 14526151952392) (lf 49638053) (lf 49638053)) (node (lf 60951) (lf 8386818638116876) (lf 60951) (lf 60951)) (node (lf 65922747) (lf 15968447275070) (lf 65922747) (lf 65922747)))) (node (node (node (lf 37032581) (lf 198949) (lf 37032581) (lf 37032581)) (node (lf 85543) (lf 27400359964) (lf 85543) (lf 85543)) (node (lf 11126790997698604) (lf 15349720840234) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 33866321) (lf 6274522567693348) (lf 33866321) (lf 33866321))) (node (node (lf 4829408839209325572) (lf 215373) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 49636013) (lf 47737896) (lf 49636013) (lf 49636013)) (node (lf 54366919) (lf 5851894024521736) (lf 54366919) (lf 54366919)) (node (lf 24753130737704) (lf 6909078489036838) (lf 24753130737704) (lf 24753130737704))) (node (node (lf 21242381) (lf 26210220048) (lf 21242381) (lf 21242381)) (node (lf 20897309675536) (lf 30112530486) (lf 20897309675536) (lf 20897309675536)) (node (lf 16385086166158) (lf 5851894561392652) (lf 16385086166158) (lf 16385086166158)) (node (lf 125557) (lf 13080343903280) (lf 125557) (lf 125557))) (node (node (lf 40184457) (lf 14038120544272) (lf 40184457) (lf 40184457)) (node (lf 10915272581729302) (lf 16795909023756) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473621) (lf 5992632319232014) (lf 25473621) (lf 25473621)) (lf 34021423805))) (node (node (node (lf 39654023) (lf 208171) (lf 39654023) (lf 39654023)) (node (lf 6587436581) (lf 52465692) (lf 6587436581) (lf 6587436581)) (node (lf 8471207455) (lf 16385212210224) (lf 8471207455) (lf 8471207455)) (node (lf 118501) (lf 6626916047021092) (lf 118501) (lf 118501))) (node (node (lf 14041896524420) (lf 210263) (lf 14041896524420) (lf 14041896524420)) (node (lf 14911036943) (lf 14595931543592) (lf 14911036943) (lf 14911036943)) (node (lf 5912387943877871624) (lf 6696731277808648) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65918635) (lf 8600952018882598) (lf 65918635) (lf 65918635))) (node (node (lf 75283) (lf 28496930844) (lf 75283) (lf 75283)) (node (lf 25146254995) (lf 30117249096) (lf 25146254995) (lf 25146254995)) (node (lf 109267) (lf 6907563170876428) (lf 109267) (lf 109267)) (node (lf 8883330578753716) (lf 9023990462998576) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 16005653) (lf 17474107494416) (lf 16005653) (lf 16005653)) (node (lf 92825) (lf 14522665423892) (lf 92825) (lf 92825)) (node (lf 47691) (lf 6203739358644244) (lf 47691) (lf 47691)) (lf 9024756340341950)))) (node (node (node (node (lf 9735) (lf 206083) (lf 9735) (lf 9735)) (node (lf 7614993) (lf 8950593766330384) (lf 7614993) (lf 7614993)) (node (lf 33738290867) (lf 14525353983012) (lf 33738290867) (lf 33738290867)) (node (lf 113245) (lf 9019313780449300) (lf 113245) (lf 113245))) (node (node (lf 20573393541) (lf 210231) (lf 20573393541) (lf 20573393541)) (node (lf 25144678027) (lf 23395327006) (lf 25144678027) (lf 25144678027)) (node (lf 17480431529134) (lf 16795921606716) (lf 17480431529134) (lf 17480431529134)) (node (lf 30722629) (lf 17614231347236) (lf 30722629) (lf 30722629))) (node (node (lf 23529856651) (lf 197999) (lf 23529856651) (lf 23529856651)) (node (lf 25682075279) (lf 25010140206) (lf 25682075279) (lf 25682075279)) (node (lf 10891856397) (lf 12937536239624) (lf 10891856397) (lf 10891856397)) (node (lf 66969323) (lf 8386822664648746) (lf 66969323) (lf 66969323))) (node (node (lf 28628560531) (lf 51213370) (lf 28628560531) (lf 28628560531)) (node (lf 15717386773) (lf 14518904167432) (lf 15717386773) (lf 15717386773)) (node (lf 8599858840176788) (lf 8174887770284044) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17625267687640) (lf 8176268602279996) (lf 17625267687640) (lf 17625267687640)))) (node (node (node (lf 83603) (lf 213273) (lf 83603) (lf 83603)) (node (lf 5263726381306497570) (lf 30104666136) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 96829) (lf 14525354507302) (lf 96829) (lf 96829)) (node (lf 66435789) (lf 16787446997012) (lf 66435789) (lf 66435789))) (node (node (lf 44898955) (lf 209815) (lf 44898955) (lf 44898955)) (node (lf 8200149517) (lf 17477865592872) (lf 8200149517) (lf 8200149517)) (node (lf 27567426181) (lf 5990982246471688) (lf 27567426181) (lf 27567426181)) (node (lf 62771943) (lf 12116929044518) (lf 62771943) (lf 62771943))) (node (node (lf 6581132813) (lf 213919) (lf 6581132813) (lf 6581132813)) (node (lf 8386960926004366) (lf 27696077876) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 14918915655) (lf 5780013988191244) (lf 14918915655) (lf 14918915655)) (node (lf 131817) (lf 12255710176304) (lf 131817) (lf 131817))) (node (node (lf 41758355) (lf 17344202864712) (lf 41758355) (lf 41758355)) (node (lf 64318117) (lf 15972884860936) (lf 64318117) (lf 64318117)) (node (lf 126681) (lf 9020274779388940) (lf 126681) (lf 126681)) (node (lf 17346914877) (lf 17618526314564) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 39131781) (lf 207141) (lf 39131781) (lf 39131781)) (node (lf 5299825134215644166) (lf 12392604915740) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34006726325) (lf 15971283161130) (lf 34006726325) (lf 34006726325)) (node (lf 17622443342040) (lf 8174478674646052) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 4830535840239196676) (lf 213327) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 49633933) (lf 52465704) (lf 49633933) (lf 49633933)) (node (lf 54365831) (lf 11288268785672) (lf 54365831) (lf 54365831)) (node (lf 61197001) (lf 8597928361883686) (lf 61197001) (lf 61197001))) (node (node (lf 10884489737) (lf 42803216) (lf 10884489737) (lf 10884489737)) (node (lf 46489233) (lf 26892341306) (lf 46489233) (lf 46489233)) (node (lf 13040393805) (lf 6625950753114124) (lf 13040393805) (lf 13040393805)) (node (lf 6705727163172169780) (lf 13492660766768) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 79387) (lf 6132957760207888) (lf 79387) (lf 79387)) (node (lf 64843443) (lf 14522126978062) (lf 64843443) (lf 64843443)) (node (lf 25473561) (lf 6626363338413070) (lf 25473561) (lf 25473561)) (lf 17347436095))) (node (node (node (lf 43851399) (lf 219439) (lf 43851399) (lf 43851399)) (node (lf 14105727527) (lf 58769436) (lf 14105727527) (lf 14105727527)) (node (lf 17062194735) (lf 17622162800688) (lf 17062194735) (lf 17062194735)) (node (lf 117411) (lf 9019453366887460) (lf 117411) (lf 117411))) (node (node (lf 10615528971) (lf 212315) (lf 10615528971) (lf 10615528971)) (node (lf 8468059663) (lf 23398997036) (lf 8468059663) (lf 8468059663)) (node (lf 31325522569) (lf 8385581150655496) (lf 31325522569) (lf 31325522569)) (node (lf 120493) (lf 9023989120821286) (lf 120493) (lf 120493))) (node (node (lf 47000211) (lf 42810398) (lf 47000211) (lf 47000211)) (node (lf 32664020627) (lf 28507678796) (lf 32664020627) (lf 32664020627)) (node (lf 109141) (lf 9018625511934988) (lf 109141) (lf 109141)) (node (lf 126695) (lf 8597929972496434) (lf 126695) (lf 126695))) (node (node (lf 81439) (lf 7893275889392656) (lf 81439) (lf 81439)) (node (lf 8471737899) (lf 14525081352212) (lf 8471737899) (lf 8471737899)) (node (lf 63003) (lf 6907426805663764) (lf 63003) (lf 63003)) (lf 131713)))) (node (node (node (node (lf 69253) (lf 206089) (lf 69253) (lf 69253)) (node (lf 18979) (lf 21246262296) (lf 18979) (lf 18979)) (node (lf 25684698779) (lf 29973585956) (lf 25684698779) (lf 25684698779)) (node (lf 25475613) (lf 8597238751192084) (lf 25475613) (lf 25475613))) (node (node (lf 10464723799172) (lf 220471) (lf 10464723799172) (lf 10464723799172)) (node (lf 8245123388097674) (lf 25005945886) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8949980942916766) (lf 15971288404030) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 61196997) (lf 6204154091426854) (lf 61196997) (lf 61196997))) (node (node (lf 27824823943) (lf 207215) (lf 27824823943) (lf 27824823943)) (node (lf 23533014671) (lf 28499814446) (lf 23533014671) (lf 23533014671)) (node (lf 11687544482993164) (lf 6909211901459464) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 62770895) (lf 8598066337709098) (lf 62770895) (lf 62770895))) (node (node (lf 14588969297028) (lf 53577292) (lf 14588969297028) (lf 14588969297028)) (node (lf 49638067) (lf 14522125405192) (lf 49638067) (lf 49638067)) (node (lf 61017) (lf 12250878338060) (lf 61017) (lf 61017)) (node (lf 33355323) (lf 16380497272892) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9703941) (lf 215325) (lf 9703941) (lf 9703941)) (node (lf 24338844293) (lf 7895063669542936) (lf 24338844293) (lf 24338844293)) (node (lf 8202770973) (lf 15972892725286) (lf 8202770973) (lf 8202770973)) (node (lf 65119) (lf 6203878945082404) (lf 65119) (lf 65119))) (node (node (lf 44906123) (lf 204101) (lf 44906123) (lf 44906123)) (node (lf 46488235) (lf 14179586563112) (lf 46488235) (lf 46488235)) (node (lf 28642216581) (lf 9639001331720) (lf 28642216581) (lf 28642216581)) (node (lf 62770855) (lf 6626916315456550) (lf 62770855) (lf 62770855))) (node (node (lf 10876100105) (lf 210303) (lf 10876100105) (lf 10876100105)) (node (lf 6589012521) (lf 34138553396) (lf 6589012521) (lf 6589012521)) (node (lf 6020121941324106766) (lf 6624438924614668) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 124531) (lf 9019454977500208) (lf 124531) (lf 124531))) (node (node (lf 48049799) (lf 10464698314768) (lf 48049799) (lf 48049799)) (node (lf 8597930391455892) (lf 14521858017292) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 108183) (lf 9020687096252428) (lf 108183) (lf 108183)) (node (lf 13378667733366844) (lf 17624968783952) (lf 13378667733366844) (lf 13378667733366844)))) (node (node (node (lf 51718789) (lf 202023) (lf 51718789) (lf 51718789)) (node (lf 31052357287) (lf 17477865592860) (lf 31052357287) (lf 31052357287)) (node (lf 17342724139180) (lf 15348380230704) (lf 17342724139180) (lf 17342724139180)) (node (lf 54885) (lf 6626778608066596) (lf 54885) (lf 54885))) (node (node (lf 23257750149) (lf 221519) (lf 23257750149) (lf 23257750149)) (node (lf 8468586027) (lf 58769448) (lf 8468586027) (lf 8468586027)) (node (lf 14114132549) (lf 6203875186985992) (lf 14114132549) (lf 14114132549)) (node (lf 29152811) (lf 9020278269049894) (lf 29152811) (lf 29152811))) (node (node (lf 23794622089) (lf 42807320) (lf 23794622089) (lf 23794622089)) (node (lf 7933291059) (lf 30113579066) (lf 7933291059) (lf 7933291059)) (node (lf 13040393745) (lf 8174063136557068) (lf 13040393745) (lf 13040393745)) (node (lf 34021435061) (lf 15966568226864) (lf 34021435061) (lf 34021435061))) (node (node (lf 41760403) (lf 11839088906256) (lf 41760403) (lf 41760403)) (node (lf 48058007) (lf 14525348215822) (lf 48058007) (lf 48058007)) (node (lf 111317) (lf 6626913094231054) (lf 111317) (lf 111317)) (lf 6886012573489609790))) (node (node (node (lf 6977933276680327) (lf 203057) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14103628297) (lf 14595931543580) (lf 14103628297) (lf 14103628297)) (node (lf 11197297449262110) (lf 14525357653042) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 118435) (lf 8175715625236516) (lf 118435) (lf 118435))) (node (node (lf 4866635141830415366) (lf 211297) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14914706983) (lf 24472742956) (lf 14914706983) (lf 14914706983)) (node (lf 8177644761352328) (lf 6697143594672136) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 117453) (lf 6908254392180778) (lf 117453) (lf 117453))) (node (node (lf 76309) (lf 99880) (lf 76309) (lf 76309)) (node (lf 8527424074368146) (lf 28508203086) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 6128983214411523140) (lf 6696731814679564) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973415) (lf 15966836662322) (lf 66973415) (lf 66973415))) (node (node (lf 25677344399) (lf 24465402896) (lf 25677344399) (lf 25677344399)) (node (lf 16524801587) (lf 16383594257428) (lf 16524801587) (lf 16524801587)) (node (lf 113355) (lf 9018489146722324) (lf 113355) (lf 113355)) (lf 131839)))) (node (node (node (node (lf 99973) (lf 204045) (lf 99973) (lf 99973)) (node (lf 84643) (lf 23393754136) (lf 84643) (lf 84643)) (node (lf 25145726619) (lf 16795915315236) (lf 25145726619) (lf 25145726619)) (node (lf 32815693) (lf 8175713477752852) (lf 32815693) (lf 32815693))) (node (node (lf 13764334260870) (lf 219451) (lf 13764334260870) (lf 13764334260870)) (node (lf 6588487205) (lf 28495620126) (lf 6588487205) (lf 6588487205)) (node (lf 104131) (lf 15971289976900) (lf 104131) (lf 104131)) (node (lf 117413) (lf 11704612181030) (lf 117413) (lf 117413))) (node (node (lf 7258857692533894) (lf 207221) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32123999887) (lf 7261747920015406) (lf 32123999887) (lf 32123999887)) (node (lf 27567950477) (lf 13487292057608) (lf 27567950477) (lf 27567950477)) (node (lf 62758575) (lf 9020691122784298) (lf 62758575) (lf 62758575))) (node (node (lf 14592728181380) (lf 55674452) (lf 14592728181380) (lf 14592728181380)) (node (lf 25414690453) (lf 14523736024072) (lf 25414690453) (lf 25414690453)) (node (lf 42519) (lf 6697968765270028) (lf 42519) (lf 42519)) (node (lf 66451131) (lf 9023579756747836) (lf 66451131) (lf 66451131)))) (node (node (node (lf 18094597) (lf 210207) (lf 18094597) (lf 18094597)) (node (lf 15692245060258) (lf 23365963804) (lf 15692245060258) (lf 15692245060258)) (node (lf 16793233965) (lf 14523476500522) (lf 16793233965) (lf 16793233965)) (node (lf 130783) (lf 8174203796737060) (lf 130783) (lf 130783))) (node (node (lf 6047408653) (lf 213321) (lf 6047408653) (lf 6047408653)) (node (lf 45438605) (lf 12805997094952) (lf 45438605) (lf 45438605)) (node (lf 8036632260609156) (lf 9776440286216) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 8175028698899494) (lf 119401) (lf 119401))) (node (node (lf 4463113) (lf 217471) (lf 4463113) (lf 4463113)) (node (lf 10699422554935312) (lf 26891292726) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 27836386959) (lf 6624851241478156) (lf 27836386959) (lf 27836386959)) (node (lf 64349875) (lf 8175717235849264) (lf 64349875) (lf 64349875))) (node (node (lf 9857674860046344) (lf 8947295231422480) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 15988452915) (lf 15348102357004) (lf 15988452915) (lf 15988452915)) (node (lf 126663) (lf 17611010121740) (lf 126663) (lf 126663)) (lf 34560404157))) (node (node (node (lf 3936775) (lf 199979) (lf 3936775) (lf 3936775)) (node (lf 15829952974498) (lf 12806265531420) (lf 15829952974498) (lf 15829952974498)) (node (lf 97855) (lf 14526162438192) (lf 97855) (lf 97855)) (node (lf 58983) (lf 8174890991509540) (lf 58983) (lf 58983))) (node (node (lf 14038137640068) (lf 214357) (lf 14038137640068) (lf 14038137640068)) (node (lf 6589009423) (lf 14183076237352) (lf 6589009423) (lf 6589009423)) (node (lf 14114132489) (lf 8385306272746504) (lf 14114132489) (lf 14114132489)) (node (lf 120491) (lf 15965226049574) (lf 120491) (lf 120491))) (node (node (lf 12114126772360) (lf 17948) (lf 12114126772360) (lf 12114126772360)) (node (lf 5516420680164066322) (lf 8952248670928954) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040390673) (lf 6203875723856908) (lf 13040390673) (lf 13040390673)) (node (lf 64342741) (lf 8600953361059888) (lf 64342741) (lf 64342741))) (node (node (lf 49100427) (lf 14038120550416) (lf 49100427) (lf 49100427)) (node (lf 8668436843023510) (lf 16383592684558) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59093657) (lf 8386818906552334) (lf 59093657) (lf 59093657)) (lf 34291441343))) (node (node (node (lf 9808650761) (lf 199987) (lf 9808650761) (lf 9808650761)) (node (lf 5370334616419582986) (lf 12528165343262) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25684696735) (lf 16383602121778) (lf 25684696735) (lf 25684696735)) (node (lf 124611) (lf 6909215659555876) (lf 124611) (lf 124611))) (node (node (lf 23526186635) (lf 218465) (lf 23526186635) (lf 23526186635)) (node (lf 5444222897720151054) (lf 27693980716) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 54368971) (lf 8385993467518984) (lf 54368971) (lf 54368971)) (node (lf 105133) (lf 9019316733239338) (lf 105133) (lf 105133))) (node (node (lf 11415071237) (lf 45696558) (lf 11415071237) (lf 11415071237)) (node (lf 8201201173) (lf 30120394836) (lf 8201201173) (lf 8201201173)) (node (lf 29181184661) (lf 8385581687526412) (lf 29181184661) (lf 29181184661)) (node (lf 126697) (lf 8600953629495346) (lf 126697) (lf 126697))) (node (node (lf 15281266961550) (lf 27418204176) (lf 15281266961550) (lf 15281266961550)) (node (lf 5660817894048293914) (lf 14522669618212) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114331) (lf 6204151675507732) (lf 114331) (lf 114331)) (lf 67500769))))) (node (node (node (node (node (lf 9733) (lf 201987) (lf 9733) (lf 9733)) (node (lf 8139281) (lf 34129116176) (lf 8139281) (lf 8139281)) (node (lf 33738816187) (lf 12941295122468) (lf 33738816187) (lf 33738816187)) (node (lf 104091) (lf 6626776460582932) (lf 104091) (lf 104091))) (node (node (lf 20573393543) (lf 214325) (lf 20573393543) (lf 20573393543)) (node (lf 25144679083) (lf 6345027946043422) (lf 25144679083) (lf 25144679083)) (node (lf 34275683999) (lf 28369264700) (lf 34275683999) (lf 34275683999)) (node (lf 30724709) (lf 15964957614116) (lf 30724709) (lf 30724709))) (node (node (lf 23529857679) (lf 201065) (lf 23529857679) (lf 23529857679)) (node (lf 25682075303) (lf 24204830766) (lf 25682075303) (lf 25682075303)) (node (lf 8247326714725514) (lf 9019449608791048) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074789935) (lf 6909079025907754) (lf 17074789935) (lf 17074789935))) (node (node (lf 4974933053048890372) (lf 47793718) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8201194005) (lf 34157427836) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530564) (lf 6697144131543052) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 131817) (lf 8598068753628220) (lf 131817) (lf 131817)))) (node (node (node (lf 75403) (lf 205077) (lf 75403) (lf 75403)) (node (lf 7125357093) (lf 27420301336) (lf 7125357093) (lf 7125357093)) (node (lf 8809175004828826) (lf 14523743888422) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 66437853) (lf 13488902670356) (lf 66437853) (lf 66437853))) (node (node (lf 11279883) (lf 197951) (lf 11279883) (lf 11279883)) (node (lf 8199099917) (lf 8951420279105566) (lf 8199099917) (lf 8199099917)) (node (lf 5840189336398889988) (lf 16799551514734) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 6626778876502054) (lf 29151847) (lf 29151847))) (node (node (lf 74257) (lf 201607) (lf 74257) (lf 74257)) (node (lf 6697148857535630) (lf 7894105354957876) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 15145852569740) (lf 8389841758244872) (lf 15145852569740) (lf 15145852569740)) (node (lf 122601) (lf 8601364872617002) (lf 122601) (lf 122601))) (node (node (lf 41759383) (lf 66668158) (lf 41759383) (lf 41759383)) (node (lf 49638037) (lf 28355633160) (lf 49638037) (lf 49638037)) (node (lf 6165082517612825622) (lf 8597924872222732) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65918651) (lf 16793084141630) (lf 65918651) (lf 65918651)))) (node (node (node (lf 39129733) (lf 199973) (lf 39129733) (lf 39129733)) (node (lf 7394316839) (lf 28476198940) (lf 7394316839) (lf 7394316839)) (node (lf 5696916990821685276) (lf 14525355555882) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 6345578553394901072) (lf 6626366291203108) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 4830534739116168196) (lf 216397) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 46488205) (lf 14180660309032) (lf 46488205) (lf 46488205)) (node (lf 60658375) (lf 5992631513925640) (lf 60658375) (lf 60658375)) (node (lf 119527) (lf 12941562771494) (lf 119527) (lf 119527))) (node (node (lf 10884489741) (lf 13421542128656) (lf 10884489741) (lf 10884489741)) (node (lf 20897309151248) (lf 33870641206) (lf 20897309151248) (lf 20897309151248)) (node (lf 16385086164110) (lf 5992632050796556) (lf 16385086164110) (lf 16385086164110)) (node (lf 16807930421) (lf 8386960908909616) (lf 16807930421) (lf 16807930421))) (node (node (lf 56963733) (lf 15412515321872) (lf 56963733) (lf 56963733)) (node (lf 50163379) (lf 17622153363468) (lf 50163379) (lf 50163379)) (node (lf 23374409) (lf 6625951021549582) (lf 23374409) (lf 23374409)) (lf 66435773))) (node (node (node (lf 43848327) (lf 216365) (lf 43848327) (lf 43848327)) (node (lf 5513169417) (lf 53516316) (lf 5513169417) (lf 5513169417)) (node (lf 17062196783) (lf 16795918460976) (lf 17062196783) (lf 17062196783)) (node (lf 120549) (lf 6697284791723044) (lf 120549) (lf 120549))) (node (node (lf 73231) (lf 213335) (lf 73231) (lf 73231)) (node (lf 8468059687) (lf 15420568410152) (lf 8468059687) (lf 8468059687)) (node (lf 31325523653) (lf 6907837511914504) (lf 31325523653) (lf 31325523653)) (node (lf 61707947) (lf 9023164487094310) (lf 61707947) (lf 61707947))) (node (node (lf 13380115) (lf 28505319452) (lf 13380115) (lf 13380115)) (node (lf 32664021683) (lf 33875359816) (lf 32664021683) (lf 32664021683)) (node (lf 108227) (lf 11426244611084) (lf 108227) (lf 108227)) (node (lf 33353271) (lf 6697973865543730) (lf 33353271) (lf 33353271))) (node (node (lf 16005645) (lf 23123220496) (lf 16005645) (lf 16005645)) (node (lf 47802520) (lf 14523470733332) (lf 47802520) (lf 47802520)) (node (lf 63059) (lf 6274108103346196) (lf 63059) (lf 63059)) (lf 9024756338244798)))) (node (node (node (node (lf 9739) (lf 207763) (lf 9739) (lf 9739)) (node (lf 25442841) (lf 8951006083193872) (lf 25442841) (lf 25442841)) (node (lf 25416259227) (lf 15349987703844) (lf 25416259227) (lf 25416259227)) (node (lf 25475669) (lf 6626913899537428) (lf 25475669) (lf 25475669))) (node (node (lf 27015844485) (lf 213303) (lf 27015844485) (lf 27015844485)) (node (lf 31590276779) (lf 7893277768440862) (lf 31590276779) (lf 31590276779)) (node (lf 17480431529118) (lf 17617452574268) (lf 17480431529118) (lf 17480431529118)) (node (lf 30722597) (lf 8389845516341284) (lf 30722597) (lf 30722597))) (node (node (lf 27824823947) (lf 201071) (lf 27824823947) (lf 27824823947)) (node (lf 32128197295) (lf 26889195566) (lf 32128197295) (lf 32128197295)) (node (lf 11687544482993220) (lf 8175711867140104) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62772943) (lf 8597928898754602) (lf 62772943) (lf 62772943))) (node (node (lf 28635900563) (lf 52512328) (lf 28635900563) (lf 28635900563)) (node (lf 10844766129644580) (lf 14519709476872) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 8600133718083732) (lf 8597100238495756) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128635) (lf 8387374836385852) (lf 128635) (lf 128635)))) (node (node (node (lf 99987) (lf 214297) (lf 99987) (lf 99987)) (node (lf 5263725831013024772) (lf 33862776856) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8202775085) (lf 14526159816742) (lf 8202775085) (lf 8202775085)) (node (lf 17347430951116) (lf 17612083863572) (lf 17347430951116) (lf 17347430951116))) (node (node (lf 53287563) (lf 222127) (lf 53287563) (lf 53287563)) (node (lf 8199096845) (lf 12392873352232) (lf 8199096845) (lf 8199096845)) (node (lf 30791799493) (lf 6202088480577544) (lf 30791799493) (lf 30791799493)) (node (lf 64869095) (lf 8174891259944998) (lf 64869095) (lf 64869095))) (node (node (lf 10876100109) (lf 215421) (lf 10876100109) (lf 10876100109)) (node (lf 8386960926002318) (lf 28501387316) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 14918915599) (lf 5991120222297100) (lf 14918915599) (lf 14918915599)) (node (lf 119473) (lf 8175030041076784) (lf 119473) (lf 119473))) (node (node (lf 48049811) (lf 15420854419534) (lf 48049811) (lf 48049811)) (node (lf 64318101) (lf 16383591111688) (lf 64318101) (lf 64318101)) (node (lf 111255) (lf 13487828928524) (lf 111255) (lf 111255)) (node (lf 13378874296035420) (lf 8600956045414468) (lf 13378874296035420) (lf 13378874296035420)))) (node (node (node (lf 43326085) (lf 208165) (lf 43326085) (lf 43326085)) (node (lf 5299825683971458054) (lf 12530044393500) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34006726317) (lf 16383600024618) (lf 34006726317) (lf 34006726317)) (node (lf 34418834652) (lf 8385584908751908) (lf 34418834652) (lf 34418834652))) (node (node (lf 23257750155) (lf 215375) (lf 23257750155) (lf 23257750155)) (node (lf 6626779844921484) (lf 53516328) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 60657287) (lf 8174062599686152) (lf 60657287) (lf 60657287)) (node (lf 61197001) (lf 9020140830095398) (lf 61197001) (lf 61197001))) (node (node (lf 21258769) (lf 51191824) (lf 21258769) (lf 21258769)) (node (lf 46488209) (lf 27429214266) (lf 46488209) (lf 46488209)) (node (lf 10892384785) (lf 6696319497816076) (lf 10892384785) (lf 10892384785)) (node (lf 66448115) (lf 8176266991667248) (lf 66448115) (lf 66448115))) (node (node (lf 8141339) (lf 6414432739015696) (lf 8141339) (lf 8141339)) (node (lf 50163367) (lf 14522663851022) (lf 50163367) (lf 50163367)) (node (lf 23368217) (lf 8174475721856014) (lf 23368217) (lf 23368217)) (lf 6886012574028586078))) (node (node (node (lf 52240007) (lf 220463) (lf 52240007) (lf 52240007)) (node (lf 14103629321) (lf 66123804) (lf 14103629321) (lf 14103629321)) (node (lf 17062194719) (lf 12943174170674) (lf 17062194719) (lf 17062194719)) (node (lf 120551) (lf 6697971986495524) (lf 120551) (lf 120551))) (node (node (lf 10615528967) (lf 215387) (lf 10615528967) (lf 10615528967)) (node (lf 14914706987) (lf 8948810818018348) (lf 14914706987) (lf 14914706987)) (node (lf 15971962424516) (lf 9018899852973064) (lf 15971962424516) (lf 15971962424516)) (node (lf 66442925) (lf 6274935689863210) (lf 66442925) (lf 66442925))) (node (node (lf 47001235) (lf 51199006) (lf 47001235) (lf 47001235)) (node (lf 6556824359486610) (lf 30118297676) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 15726848533) (lf 6204150601765900) (lf 15726848533) (lf 15726848533)) (node (lf 126647) (lf 9020142440708146) (lf 126647) (lf 126647))) (node (node (lf 8140303) (lf 8878438315219984) (lf 8140303) (lf 8140303)) (node (lf 8471737883) (lf 14525349788692) (lf 8471737883) (lf 8471737883)) (node (lf 6237280849675981850) (lf 11289879398420) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17347443297)))) (node (node (node (node (lf 71301) (lf 198925) (lf 71301) (lf 71301)) (node (lf 20003) (lf 39866392) (lf 20003) (lf 20003)) (node (lf 33738815155) (lf 15971281588260) (lf 33738815155) (lf 33738815155)) (node (lf 24422989) (lf 9019451219403796) (lf 24422989) (lf 24422989))) (node (node (lf 7047339141565572) (lf 210235) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8245948021818506) (lf 26885001246) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 35395) (lf 15972899016766) (lf 35395) (lf 35395)) (node (lf 61196965) (lf 6274522836128806) (lf 61196965) (lf 61196965))) (node (node (lf 27829018247) (lf 209263) (lf 27829018247) (lf 27829018247)) (node (lf 32123999911) (lf 30110433326) (lf 32123999911) (lf 32123999911)) (node (lf 11687544079550476) (lf 13074975194120) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 62770863) (lf 9020278805920810) (lf 62770863) (lf 62770863))) (node (node (lf 14592728181394) (lf 54085198) (lf 14592728181394) (lf 14592728181394)) (node (lf 47539877) (lf 14522662278152) (lf 47539877) (lf 47539877)) (node (lf 45591) (lf 8175025209238540) (lf 45591) (lf 45591)) (node (lf 66976507) (lf 17617452572732) (lf 66976507) (lf 66976507)))) (node (node (node (lf 18092549) (lf 217373) (lf 18092549) (lf 18092549)) (node (lf 30783396517) (lf 11840967949340) (lf 30783396517) (lf 30783396517)) (node (lf 16793237037) (lf 16795915839526) (lf 16793237037) (lf 16793237037)) (node (lf 48671) (lf 6626091413294116) (lf 48671) (lf 48671))) (node (node (lf 53302923) (lf 206149) (lf 53302923) (lf 53302923)) (node (lf 45438629) (lf 15416541862952) (lf 45438629) (lf 45438629)) (node (lf 8036632798268098) (lf 8383519566338056) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64868007) (lf 6697285060158502) (lf 64868007) (lf 64868007))) (node (node (lf 12853775) (lf 211867) (lf 12853775) (lf 12853775)) (node (lf 6589012497) (lf 7473129837336628) (lf 6589012497) (lf 6589012497)) (node (lf 6020685853485732878) (lf 5780426305054732) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 30729779) (lf 6697973597108272) (lf 30729779) (lf 30729779))) (node (node (lf 6414433838244998) (lf 20438855696) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 93751) (lf 15346491738124) (lf 93751) (lf 93751)) (node (lf 114375) (lf 15961736388620) (lf 114375) (lf 114375)) (node (lf 66451189) (lf 8601373194116200) (lf 66451189) (lf 66451189)))) (node (node (node (lf 51726981) (lf 204071) (lf 51726981) (lf 51726981)) (node (lf 31050256007) (lf 45636636) (lf 31050256007) (lf 31050256007)) (node (lf 33872508084) (lf 14525088692272) (lf 33872508084) (lf 33872508084)) (node (lf 58981) (lf 6697147352768548) (lf 58981) (lf 58981))) (node (node (lf 27552717445) (lf 206161) (lf 27552717445) (lf 27552717445)) (node (lf 6589011471) (lf 66123816) (lf 6589011471) (lf 6589011471)) (node (lf 10890807817) (lf 6626087655197704) (lf 10890807817) (lf 10890807817)) (node (lf 122603) (lf 13491318589478) (lf 122603) (lf 122603))) (node (node (lf 23794621065) (lf 51195928) (lf 23794621065) (lf 23794621065)) (node (lf 7932765715) (lf 33871689786) (lf 7932765715) (lf 7932765715)) (node (lf 13040392777) (lf 8385169370662924) (lf 13040392777) (lf 13040392777)) (node (lf 66448101) (lf 16378886660144) (lf 66448101) (lf 66448101))) (node (node (lf 41760395) (lf 11976528384016) (lf 41760395) (lf 41760395)) (node (lf 64843431) (lf 14526153525262) (lf 64843431) (lf 64843431)) (node (lf 56994457) (lf 6909075267811342) (lf 56994457) (lf 56994457)) (lf 6885977045520137278))) (node (node (node (lf 70153) (lf 207153) (lf 70153) (lf 70153)) (node (lf 14105727497) (lf 15421642156060) (lf 14105727497) (lf 14105727497)) (node (lf 25684700847) (lf 28366643250) (lf 25684700847) (lf 25684700847)) (node (lf 124651) (lf 8386821859342372) (lf 124651) (lf 124651))) (node (node (lf 4866635143709728266) (lf 213345) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 14910508559) (lf 25009615916) (lf 14910508559) (lf 14910508559)) (node (lf 15971962424456) (lf 6908249828777992) (lf 15971962424456) (lf 15971962424456)) (node (lf 117421) (lf 12117465915434) (lf 117421) (lf 117421))) (node (node (lf 11415071251) (lf 45172268) (lf 11415071251) (lf 11415071251)) (node (lf 8527424342803602) (lf 30118821966) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128138514200037396) (lf 6907838048785420) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973367) (lf 16791473528882) (lf 66973367) (lf 66973367))) (node (node (lf 15277104901262) (lf 8949356815739920) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471209515) (lf 16795911120916) (lf 8471209515) (lf 8471209515)) (node (lf 128733) (lf 6626089265810452) (lf 128733) (lf 128733)) (lf 67501793)))) (node (node (node (node (lf 71303) (lf 206093) (lf 71303) (lf 71303)) (node (lf 85667) (lf 24199063576) (lf 85667) (lf 85667)) (node (lf 33737762475) (lf 17620549042212) (lf 33737762475) (lf 33737762475)) (node (lf 24418845) (lf 8597925945964564) (lf 24418845) (lf 24418845))) (node (node (lf 13764334260868) (lf 198973) (lf 13764334260868) (lf 13764334260868)) (node (lf 8200149547) (lf 30106239006) (lf 8200149547) (lf 8200149547)) (node (lf 100933) (lf 32807643216) (lf 100933) (lf 100933)) (node (lf 64342725) (lf 8174478943081510) (lf 64342725) (lf 64342725))) (node (node (lf 7259957204161670) (lf 209269) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25681546895) (lf 7895066622332974) (lf 25681546895) (lf 25681546895)) (node (lf 53843597) (lf 15961199517704) (lf 53843597) (lf 53843597)) (node (lf 34288293551) (lf 15965762920490) (lf 34288293551) (lf 34288293551))) (node (node (lf 77335) (lf 58803808) (lf 77335) (lf 77335)) (node (lf 32932981427) (lf 14525078206472) (lf 32932981427) (lf 32932981427)) (node (lf 48711) (lf 6909074999375884) (lf 48711) (lf 48711)) (node (lf 66975475) (lf 9023992073611324) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9710085) (lf 213279) (lf 9710085) (lf 9710085)) (node (lf 15691169481860) (lf 24172843036) (lf 15691169481860) (lf 15691169481860)) (node (lf 16793233949) (lf 15348110221354) (lf 16793233949) (lf 16793233949)) (node (lf 114335) (lf 8385310030842916) (lf 114335) (lf 114335))) (node (node (lf 10342375949) (lf 214345) (lf 10342375949) (lf 10342375949)) (node (lf 25413638821) (lf 47212584) (lf 25413638821) (lf 25413638821)) (node (lf 8036632797480068) (lf 5780425768183816) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 24753131276328) (lf 8386134933005350) (lf 24753131276328) (lf 24753131276328))) (node (node (lf 6581131785) (lf 219519) (lf 6581131785) (lf 6581131785)) (node (lf 20897309677608) (lf 27428165686) (lf 20897309677608) (lf 20897309677608)) (node (lf 32132402831) (lf 6695219986180108) (lf 32132402831) (lf 32132402831)) (node (lf 64874163) (lf 8386823469955120) (lf 64874163) (lf 64874163))) (node (node (lf 20574972553) (lf 19337852944) (lf 20574972553) (lf 20574972553)) (node (lf 10911423350197270) (lf 14525079255052) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 102039) (lf 8600948529221644) (lf 102039) (lf 102039)) (lf 67500733))) (node (node (node (lf 10228231) (lf 203051) (lf 10228231) (lf 10228231)) (node (lf 15828877395078) (lf 47737884) (lf 15828877395078) (lf 15828877395078)) (node (lf 8471211567) (lf 23644119088) (lf 8471211567) (lf 8471211567)) (node (lf 58987) (lf 8385997225615396) (lf 58987) (lf 58987))) (node (node (lf 7189451020506244) (lf 217429) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14911036967) (lf 14595394670632) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877872708) (lf 9018624975064072) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65920747) (lf 16789862916134) (lf 65920747) (lf 65920747))) (node (node (lf 23660403852) (lf 83484) (lf 23660403852) (lf 23660403852)) (node (lf 5516420955041973266) (lf 27432884296) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 11827525788405776) (lf 6274244468558860) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 64342709) (lf 9023165829271600) (lf 64342709) (lf 64342709))) (node (node (lf 12803069781130) (lf 14175560028176) (lf 12803069781130) (lf 12803069781130)) (node (lf 48065177) (lf 16795909548046) (lf 48065177) (lf 48065177)) (node (lf 111305) (lf 9020137608869902) (lf 111305) (lf 111305)) (lf 34290392767))) (node (node (node (lf 9808654857) (lf 202035) (lf 9808654857) (lf 9808654857)) (node (lf 5372024291182269986) (lf 41439262) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34275686063) (lf 16795918985266) (lf 34275686063) (lf 34275686063)) (node (lf 124579) (lf 13078733290532) (lf 124579) (lf 124579))) (node (node (lf 27821153931) (lf 220075) (lf 27821153931) (lf 27821153931)) (node (lf 23802500775) (lf 28499290156) (lf 23802500775) (lf 23802500775)) (node (lf 61709003) (lf 8597099701624840) (lf 61709003) (lf 61709003)) (node (lf 66439853) (lf 6626916852327466) (lf 66439853) (lf 66439853))) (node (node (lf 11422413333) (lf 51207214) (lf 11422413333) (lf 11422413333)) (node (lf 15719492147) (lf 33878505556) (lf 15719492147) (lf 15719492147)) (node (lf 32940337813) (lf 8596687921632268) (lf 32940337813) (lf 32940337813)) (node (lf 131829) (lf 9023990731434034) (lf 131829) (lf 131829))) (node (node (lf 7824008685366414) (lf 27686640656) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5660817894048289818) (lf 15347303339044) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 108235) (lf 6626364143719444) (lf 108235) (lf 108235)) (lf 131809))))) (node (node (node (node (node (lf 34309) (lf 203659) (lf 34309) (lf 34309)) (node (lf 25443865) (lf 7191375148781584) (lf 25443865) (lf 25443865)) (node (lf 25416263339) (lf 14525085546532) (lf 25416263339) (lf 25416263339)) (node (lf 128667) (lf 12114513125396) (lf 128667) (lf 128667))) (node (node (lf 27015844487) (lf 219445) (lf 27015844487) (lf 27015844487)) (node (lf 23533541003) (lf 23126890526) (lf 23533541003) (lf 23533541003)) (node (lf 34275679903) (lf 15971287879740) (lf 34275679903) (lf 34275679903)) (node (lf 27576901) (lf 16377276047396) (lf 27576901) (lf 27576901))) (node (node (lf 27824824975) (lf 207209) (lf 27824824975) (lf 27824824975)) (node (lf 23802498703) (lf 7471479764576302) (lf 23802498703) (lf 23802498703)) (node (lf 105037) (lf 6697968228399112) (lf 105037) (lf 105037)) (node (lf 12886153764588590) (lf 12942099642410) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 4974933053049678340) (lf 51211318) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15719492133) (lf 28362980900) (lf 15719492133) (lf 15719492133)) (node (lf 7755433910044820) (lf 6908250365648908) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 131801) (lf 9020281221839932) (lf 131801) (lf 131801)))) (node (node (node (lf 83595) (lf 206101) (lf 83595) (lf 83595)) (node (lf 13569905189) (lf 27688737816) (lf 13569905189) (lf 13569905189)) (node (lf 8809037429298330) (lf 14525086070822) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58043085) (lf 9020688169994260) (lf 58043085) (lf 58043085))) (node (node (lf 37558923) (lf 201023) (lf 37558923) (lf 37558923)) (node (lf 8200149541) (lf 8952244912832542) (lf 8200149541) (lf 8200149541)) (node (lf 5840189336935760900) (lf 17624188387438) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 6697147621204006) (lf 27577895) (lf 27577895))) (node (node (lf 2285640201) (lf 211325) (lf 2285640201) (lf 2285640201)) (node (lf 8386960926004390) (lf 26890768436) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 106063) (lf 8600947992350728) (lf 106063) (lf 106063)) (node (lf 131823) (lf 6626917657633840) (lf 131823) (lf 131823))) (node (node (lf 40185479) (lf 66684542) (lf 40185479) (lf 40185479)) (node (lf 64322229) (lf 29966245896) (lf 64322229) (lf 64322229)) (node (lf 111315) (lf 9020137340434444) (lf 111315) (lf 111315)) (node (lf 8954181570909370) (lf 8601367556971582) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 43324037) (lf 202021) (lf 43324037) (lf 43324037)) (node (lf 5298136284355380230) (lf 34124353564) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 11126790996121628) (lf 14526160865322) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 17622443342040) (lf 6696735035905060) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 4830535838627795972) (lf 218445) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 49633957) (lf 17479207775272) (lf 49633957) (lf 49633957)) (node (lf 52792967) (lf 6203737748031496) (lf 52792967) (lf 52792967)) (node (lf 61198025) (lf 8175715893671974) (lf 61198025) (lf 61198025))) (node (node (lf 12853769) (lf 21915258896) (lf 12853769) (lf 12853769)) (node (lf 23802501777) (lf 34139077686) (lf 23802501777) (lf 23802501777)) (node (lf 8389164117101710) (lf 6203738284902412) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 13097123365570612) (lf 8598067143015472) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 56963721) (lf 10877015178256) (lf 56963721) (lf 56963721)) (node (lf 48064167) (lf 14519711049742) (lf 48064167) (lf 48064167)) (node (lf 23374361) (lf 9018488341415950) (lf 23374361) (lf 23374361)) (lf 9024618900863164))) (node (node (node (lf 52236935) (lf 215343) (lf 52236935) (lf 52236935)) (node (lf 14103629349) (lf 54041628) (lf 14103629349) (lf 14103629349)) (node (lf 17062196767) (lf 16797529073712) (lf 17062196767) (lf 17062196767)) (node (lf 124645) (lf 12254099563556) (lf 124645) (lf 124645))) (node (node (lf 10607664647) (lf 214359) (lf 10607664647) (lf 10607664647)) (node (lf 6319525391) (lf 17482429013032) (lf 6319525391) (lf 6319525391)) (node (lf 27030030985) (lf 11700585649160) (lf 27030030985) (lf 27030030985)) (node (lf 129771) (lf 8601364335746086) (lf 129771) (lf 129771))) (node (node (lf 39660179) (lf 30115938332) (lf 39660179) (lf 39660179)) (node (lf 32664022707) (lf 34143796296) (lf 32664022707) (lf 32664022707)) (node (lf 124627) (lf 8174200575511564) (lf 124627) (lf 124627)) (node (lf 126707) (lf 8175717504284722) (lf 126707) (lf 126707))) (node (node (lf 8194894349) (lf 6415532250651664) (lf 8194894349) (lf 8194894349)) (node (lf 95803) (lf 14523739169812) (lf 95803) (lf 95803)) (node (lf 63051) (lf 6625951826855956) (lf 63051) (lf 63051)) (lf 9024755801373886)))) (node (node (node (node (lf 34323) (lf 209815) (lf 34323) (lf 34323)) (node (lf 25442833) (lf 39860248) (lf 25442833) (lf 25442833)) (node (lf 33738290859) (lf 14526159292452) (lf 33738290859) (lf 33738290859)) (node (lf 25475661) (lf 6697282644239380) (lf 25475661) (lf 25475661))) (node (node (lf 27017941637) (lf 214327) (lf 27017941637) (lf 27017941637)) (node (lf 6556273527833738) (lf 24200636446) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17480431525022) (lf 17620555333692) (lf 17480431525022) (lf 17480431525022)) (node (lf 26511909) (lf 9023576535522340) (lf 26511909) (lf 26511909))) (node (node (lf 27829018251) (lf 203119) (lf 27829018251) (lf 27829018251)) (node (lf 32124526223) (lf 27426068526) (lf 32124526223) (lf 32124526223)) (node (lf 5984022775292528652) (lf 8386818101245960) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772911) (lf 9020141366966314) (lf 62772911) (lf 62772911))) (node (node (lf 28628560517) (lf 52528712) (lf 28628560517) (lf 28628560517)) (node (lf 10844766129644564) (lf 14521856968712) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 45651) (lf 9019312706707468) (lf 45651) (lf 45651)) (node (lf 33356411) (lf 9020693538703420) (lf 33356411) (lf 33356411)))) (node (node (node (lf 6836920372497540) (lf 211229) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5263726380768838660) (lf 34131213336) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8202775069) (lf 28363497510) (lf 8202775069) (lf 8202775069)) (node (lf 49759) (lf 9023986704902164) (lf 49759) (lf 49759))) (node (node (lf 44899979) (lf 200005) (lf 44899979) (lf 44899979)) (node (lf 10559441249519628) (lf 12530312829992) (lf 10559441249519628) (lf 10559441249519628)) (node (lf 28641168005) (lf 6624300948789256) (lf 28641168005) (lf 28641168005)) (node (lf 61197991) (lf 8597103728156710) (lf 61197991) (lf 61197991))) (node (node (lf 4464137) (lf 217469) (lf 4464137) (lf 4464137)) (node (lf 8386960790473870) (lf 30112006196) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14918913551) (lf 6202226456402956) (lf 14918913551) (lf 14918913551)) (node (lf 131761) (lf 8386136275182640) (lf 131761) (lf 131761))) (node (node (lf 41758343) (lf 15421668114516) (lf 41758343) (lf 41758343)) (node (lf 32932981397) (lf 16795907975176) (lf 32932981397) (lf 32932981397)) (node (lf 108231) (lf 8387368393934860) (lf 108231) (lf 108231)) (node (lf 6849983639570135100) (lf 16798721298512) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 51714693) (lf 197927) (lf 51714693) (lf 51714693)) (node (lf 5299825684776764422) (lf 45111324) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34006723245) (lf 16795916888106) (lf 34006723245) (lf 34006723245)) (node (lf 34418834648) (lf 9018903611069476) (lf 34418834648) (lf 34418834648))) (node (node (lf 27552717451) (lf 216399) (lf 27552717451) (lf 27552717451)) (node (lf 89647) (lf 54041640) (lf 89647) (lf 89647)) (node (lf 8106588688450694) (lf 8385168833792008) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 119497) (lf 6909215927991334) (lf 119497) (lf 119497))) (node (node (lf 19499129481) (lf 13423691717656) (lf 19499129481) (lf 19499129481)) (node (lf 23802239120) (lf 27697650746) (lf 23802239120) (lf 23802239120)) (node (lf 13040393801) (lf 6907425731921932) (lf 13040393801) (lf 13040393801)) (node (lf 64349909) (lf 8598479459878960) (lf 64349909) (lf 64349909))) (node (node (lf 15481371) (lf 21244165136) (lf 15481371) (lf 15481371)) (node (lf 50163351) (lf 14523737596942) (lf 50163351) (lf 50163351)) (node (lf 59093717) (lf 6626775655276558) (lf 59093717) (lf 59093717)) (lf 6886012574028577854))) (node (node (node (lf 43855495) (lf 198961) (lf 43855495) (lf 43855495)) (node (lf 6587435529) (lf 66649116) (lf 6587435529) (lf 6587435529)) (node (lf 17062190623) (lf 14525089216562) (lf 17062190623) (lf 17062190623)) (node (lf 124647) (lf 6909078220601380) (lf 124647) (lf 124647))) (node (node (lf 10615537167) (lf 218459) (lf 10615537167) (lf 10615537167)) (node (lf 14910510607) (lf 24204306476) (lf 14910510607) (lf 14910510607)) (node (lf 14870436743304) (lf 6274931126460424) (lf 14870436743304) (lf 14870436743304)) (node (lf 61708973) (lf 6626779413372970) (lf 61708973) (lf 61708973))) (node (node (lf 47003283) (lf 23371471912) (lf 47003283) (lf 47003283)) (node (lf 8527424343074466) (lf 33876408396) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 15727897109) (lf 6274519346467852) (lf 15727897109) (lf 15727897109)) (node (lf 66973427) (lf 8598067411450930) (lf 66973427) (lf 66973427))) (node (node (lf 16530959) (lf 8948807059921936) (lf 16530959) (lf 16530959)) (node (lf 8202774059) (lf 29969391636) (lf 8202774059) (lf 8202774059)) (node (lf 114397) (lf 8174064210298900) (lf 114397) (lf 114397)) (lf 67501821)))) (node (node (node (node (lf 75397) (lf 199949) (lf 75397) (lf 75397)) (node (lf 22051) (lf 15413589069848) (lf 22051) (lf 22051)) (node (lf 25684694683) (lf 15972892200996) (lf 25684694683) (lf 25684694683)) (node (lf 32815701) (lf 6697969839011860) (lf 32815701) (lf 32815701))) (node (node (lf 13763258682500) (lf 212283) (lf 13763258682500) (lf 13763258682500)) (node (lf 8245948290253962) (lf 27421874206) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 101059) (lf 16383605267518) (lf 101059) (lf 101059)) (node (lf 125669) (lf 6626366559638566) (lf 125669) (lf 125669))) (node (node (lf 27829026447) (lf 218023) (lf 27829026447) (lf 27829026447)) (node (lf 25681548943) (lf 33868544046) (lf 25681548943) (lf 25681548943)) (node (lf 11687544482990092) (lf 8175849306094600) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 66969295) (lf 13491855460394) (lf 66969295) (lf 66969295))) (node (node (lf 7471476828873860) (lf 54101582) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 47539861) (lf 14523467587592) (lf 47539861) (lf 47539861)) (node (lf 42567) (lf 8386131443344396) (lf 42567) (lf 42567)) (node (lf 66451187) (lf 8389848737566780) (lf 66451187) (lf 66451187)))) (node (node (node (lf 5511685) (lf 218397) (lf 5511685) (lf 5511685)) (node (lf 30783392389) (lf 11978407427100) (lf 30783392389) (lf 30783392389)) (node (lf 16793237021) (lf 17620549566502) (lf 16793237021) (lf 16793237021)) (node (lf 115423) (lf 6696460157996068) (lf 115423) (lf 115423))) (node (node (lf 7118946179815563) (lf 209221) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25412589197) (lf 17340694551592) (lf 25412589197) (lf 25412589197)) (node (lf 7473132551373956) (lf 6202225919532040) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60657319) (lf 6908391294264358) (lf 60657319) (lf 60657319))) (node (node (lf 21242383) (lf 213375) (lf 21242383) (lf 21242383)) (node (lf 6589010449) (lf 8881879120920628) (lf 6589010449) (lf 6589010449)) (node (lf 6020685853485730830) (lf 5991532539160588) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64875251) (lf 6909079831214128) (lf 64875251) (lf 64875251))) (node (node (lf 78361) (lf 7891764060893200) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 14522663326732) (lf 8470160935) (lf 8470160935)) (node (lf 126687) (lf 16374054821900) (lf 126687) (lf 126687)) (lf 66451133))) (node (node (node (lf 6907426824589445) (lf 207143) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31052353159) (lf 12805997094940) (lf 31052353159) (lf 31052353159)) (node (lf 33872508076) (lf 15349722413104) (lf 33872508076) (lf 33872508076)) (node (lf 51779) (lf 6908253586874404) (lf 51779) (lf 51779))) (node (node (lf 27560059533) (lf 211285) (lf 27560059533) (lf 27560059533)) (node (lf 14911036971) (lf 66649128) (lf 14911036971) (lf 14911036971)) (node (lf 14112033289) (lf 11425707740168) (lf 14112033289) (lf 14112033289)) (node (lf 128747) (lf 8176265649489958) (lf 128747) (lf 128747))) (node (node (lf 12114126772360) (lf 13770107686936) (lf 12114126772360) (lf 12114126772360)) (node (lf 5514450355327091730) (lf 34140126266) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10891858449) (lf 8596275604768780) (lf 10891858449) (lf 10891858449)) (node (lf 66448085) (lf 16791205093424) (lf 66448085) (lf 66448085))) (node (node (lf 49102491) (lf 37769232) (lf 49102491) (lf 49102491)) (node (lf 25683650215) (lf 19080716302) (lf 25683650215) (lf 25683650215)) (node (lf 59093705) (lf 12938341545998) (lf 59093705) (lf 59093705)) (lf 34560931567))) (node (node (node (lf 5509489161) (lf 208177) (lf 5509489161) (lf 5509489161)) (node (lf 87595) (lf 11978407432222) (lf 87595) (lf 87595)) (node (lf 25684700831) (lf 15971285258290) (lf 25684700831) (lf 25684700831)) (node (lf 120515) (lf 8597928093448228) (lf 120515) (lf 120515))) (node (node (lf 4866635143709728262) (lf 215393) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 14914706959) (lf 26888671276) (lf 14914706959) (lf 14914706959)) (node (lf 15971962423432) (lf 12112902512648) (lf 15971962423432) (lf 15971962423432)) (node (lf 129741) (lf 8174891796815914) (lf 129741) (lf 129741))) (node (node (lf 7121154581) (lf 51206188) (lf 7121154581) (lf 7121154581)) (node (lf 92725) (lf 33876932686) (lf 92725) (lf 92725)) (node (lf 6128983214411523092) (lf 11701122520076) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64868023) (lf 17616110395442) (lf 64868023) (lf 64868023))) (node (node (lf 15281266963606) (lf 25002275856) (lf 15281266963606) (lf 15281266963606)) (node (lf 8471209499) (lf 14522132745252) (lf 8471209499) (lf 8471209499)) (node (lf 113307) (lf 8385307883359252) (lf 113307) (lf 113307)) (lf 67501793)))) (node (node (node (node (lf 75399) (lf 206095) (lf 75399) (lf 75399)) (node (lf 87715) (lf 24467500056) (lf 87715) (lf 87715)) (node (lf 6697975103968410) (lf 17622159654948) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 32815645) (lf 9020138414176276) (lf 32815645) (lf 32815645))) (node (node (lf 71179) (lf 203069) (lf 71179) (lf 71179)) (node (lf 6588487181) (lf 33864349726) (lf 6588487181) (lf 6588487181)) (node (lf 11428729413) (lf 16798746208360) (lf 11428729413) (lf 11428729413)) (node (lf 64342693) (lf 8596691411293222) (lf 64342693) (lf 64342693))) (node (node (lf 7259959083474570) (lf 203659) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32128196263) (lf 8952247060316206) (lf 32128196263) (lf 32128196263)) (node (lf 58038981) (lf 16373517950984) (lf 58038981) (lf 58038981)) (node (lf 34288291503) (lf 16378081353770) (lf 34288291503) (lf 34288291503))) (node (node (lf 14430743) (lf 58820192) (lf 14430743) (lf 14430743)) (node (lf 32930883237) (lf 15349711927304) (lf 32930883237) (lf 32930883237)) (node (lf 60999) (lf 12938073110540) (lf 60999) (lf 60999)) (node (lf 66975467) (lf 13494539814974) (lf 66975467) (lf 66975467)))) (node (node (node (lf 18098693) (lf 218399) (lf 18098693) (lf 18098693)) (node (lf 15692243223684) (lf 24979722268) (lf 15692243223684) (lf 15692243223684)) (node (lf 16793229853) (lf 14523744937002) (lf 16793229853) (lf 16793229853)) (node (lf 115297) (lf 9018628733160484) (lf 115297) (lf 115297))) (node (node (lf 10346570253) (lf 211277) (lf 10346570253) (lf 10346570253)) (node (lf 46488229) (lf 13768073439272) (lf 46488229) (lf 46488229)) (node (lf 101959) (lf 10188757149704) (lf 101959) (lf 101959)) (node (lf 12673603213496360) (lf 9019453635322918) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10876099081) (lf 221567) (lf 10876099081) (lf 10876099081)) (node (lf 10699422554935312) (lf 27696602166) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 16385086166214) (lf 10189294020620) (lf 16385086166214) (lf 16385086166214)) (node (lf 65922739) (lf 8597929704060976) (lf 65922739) (lf 65922739))) (node (node (lf 40185493) (lf 37763088) (lf 40185493) (lf 40185493)) (node (lf 10915272581735462) (lf 15349712975884) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 126615) (lf 9023160997433356) (lf 126615) (lf 126615)) (lf 66448093))) (node (node (node (lf 10231303) (lf 204075) (lf 10231303) (lf 10231303)) (node (lf 15829951136902) (lf 48788508) (lf 15829951136902) (lf 15829951136902)) (node (lf 8471211551) (lf 15971284734000) (lf 8471211551) (lf 8471211551)) (node (lf 54851) (lf 8597103459721252) (lf 54851) (lf 54851))) (node (node (lf 14041896524426) (lf 218453) (lf 14041896524426) (lf 14041896524426)) (node (lf 8468585999) (lf 15420031537192) (lf 8468585999) (lf 8468585999)) (node (lf 5911824443228325896) (lf 6204150064894984) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772939) (lf 17614499782694) (lf 62772939) (lf 62772939))) (node (node (lf 23660403848) (lf 34332) (lf 23660403848) (lf 23660403848)) (node (lf 5516420955310408722) (lf 27701320776) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 108115) (lf 6626088192068620) (lf 108115) (lf 108115)) (node (lf 64334517) (lf 8601365677923376) (lf 64334517) (lf 64334517))) (node (node (lf 3899402765) (lf 15412515328016) (lf 3899402765) (lf 3899402765)) (node (lf 93877) (lf 14521860114452) (lf 93877) (lf 93877)) (node (lf 56988313) (lf 8175850111400974) (lf 56988313) (lf 56988313)) (lf 9024756340350174))) (node (node (node (lf 4758337232222555140) (lf 205107) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5372023466279846922) (lf 14177439076382) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34275686047) (lf 14525360274492) (lf 34275686047) (lf 34275686047)) (node (lf 100003) (lf 8598065532402724) (lf 100003) (lf 100003))) (node (node (lf 21378702983) (lf 200035) (lf 21378702983) (lf 21378702983)) (node (lf 25682075307) (lf 30109909036) (lf 25682075307) (lf 25682075307)) (node (lf 53843595) (lf 9019312169836552) (lf 53843595) (lf 53843595)) (node (lf 66427565) (lf 12254904869930) (lf 66427565) (lf 66427565))) (node (node (lf 11422415381) (lf 13770113454126) (lf 11422415381) (lf 11422415381)) (node (lf 7126927893) (lf 34146942036) (lf 7126927893) (lf 7126927893)) (node (lf 29718055573) (lf 9018900389843980) (lf 29718055573) (lf 29718055573)) (node (lf 64344793) (lf 6909218880781372) (lf 64344793) (lf 64344793))) (node (node (lf 8141337) (lf 28491950096) (lf 8141337) (lf 8141337)) (node (lf 25685227187) (lf 14523474927652) (lf 25685227187) (lf 25685227187)) (node (lf 128723) (lf 11702196261908) (lf 128723) (lf 128723)) (lf 199555))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66580725d2974e10ea0e268e8d5e83a9a0283d86ee3c09a421c5997e1e384be7dc80de038a0ff39ea0fb3c48b8183dcd5e10e873e66584261188d063468d1e6909a3639d892e83ccdd634060eb8389a3a421873e6658072109a0ea83bc462346a0e583ae0e268e873e6658702839cf0269060e3421873e66580721098d127db846213899ee1619239837c0e212f60db35b8b81835c0a636f523b1bb843a1cf999668599d61bc870e6809a421e38e767dc501f4079239834c3b60ec805d833c42e1f5a021832c42e42790b2125801213f502f492902d826d0ba819907581fc28219d604f3699a3d804c25619d5ff30ec884544ed002008504339d9a41404c42a1678492125876e02f9a2a18b9975403cd4a35e50073e28f6e056468781586853ffcad62b89a3628fc92e28cca4225e494f24a8d162b8894d223ca3e28c8c111cfdff267b84361cf853234d847a11d809a65985561d19a151cfcd368269a161cf9a42813802e018809a65980aa68d80a265f888e3d59a460f3900610d8ffe3998e6a680872a1b984761f3856a22099ce81f91393ffe04e028997e1cf9a4202a9a362b8a09a685809a65983ce018802a401900e119872a68084320b2830a4108ffe43c86ba1f7a012673500f8269a161cf9a428138062026996602a9a36028997e2238f566918ae20f3900610d847615a99ce81f842e44e901268a900e68082ca1f7830a1ae904281dd24643c50131f58881403e04e00b856a81f99ce10d878a1b687ce81d488f0f390067fc99ee2238ae244f9142403901241190360c2801a82c60bf3a5830a48dd01a48d604f82f997e8269a161cf9a42401843634d847a11f856a1ca99ce81f9a0210b87de39a82ca1aea04e831d0fa48f90b9830cf0a68e609f82790f182fc4361d48d3611f60bb18f9a2982dc3ca22060b30a0818582bc0da2e0513b051842e44e8ffe42c84fe3698e4e68f60ab24b8979829c0e22e0516724a894e3a59166828d22248c609f4919139826c74634d84361638475825c0d612e60931a0902e823d24a438608b12c84b600e8cda14b473f1cf856a821cd3e10da085804c4361f3a0111cfcd3e10d873e821c75611d473f6738d3e10d858e685a0861f387de680873e7fd802e11f60871d5a08581fd9ce7fc99ee7f185aa81f80d665d608716499661639a16673842e34f900610d847e00980a265fa07e80860833be9a4581fd9ce7fc99ee10d859e7f185ae12e8d6668f607716499661639a16028997e10ba022401c4361bba07640187ce81f8d3611f802e8209a427fd856a1639a0267387de68560831bb843634d847e028997e81f87121639a1581fc6ee811c4368115a3310d9a3181ed246427607710b99ce1bba05b10d8d3615a8475811cd3611d50071bb9ff267b843634d847611f858e15a802e00d80a268599ce65f87121bd9a426808e761b8876a816878e81399ae42d9006428a046135a0733c09a3981bc43602a8d4211f606b12580be65d5fdb7f6909d819d00e42960633be8e6129ec9320368a7a358899d7f7dfde673605f36b8db2304604f7fca04e67b605b67399ee7f185a61eb9a29815d09e49190dd814c80e804604f8128592659604b051853e13d60471248d463548d02810cdaa68f5ff315f9ff180fd24a42d603b009802a12e8cda149603717e852180cc2ca1ab602f051850680acda6809ce5268f5fd317299ce16785e61789fd1808c3ce051854a22084f68029139807e00a40a601b24b80aa3508971805c92e02a8d4225d601336d8529803cba62c5501b406904d802d24642c6007428a00349290f57ffc43200580b21ad876a12f503b47890397fed032458d23e4585ff739d86e57fcc4367fa9a367fb802a018809a028996665f8d3611d86ee1ca87561d19a026909a1610c82ca39a8ae20f3830a4108ffe43c86ba1f387de1f499ce68a85fe1475fef10d8d3611e5feb10d80aa35084797f9d23e4235fe3372816a14a5fdf2039a157f6cffe4818d797f5d00e4808cc17f4d97668f815e370852568cc6da1b7802e333848167dcc422e78c9141dc42e02f85ce125424349a907508fc23e00e8241675d996685870a65f53930f79391671d9c667599e617699f5675c5ae1699a31671d9be67585c26715fcf3898d017f2c15e36d852d7f1d9ae67b85a2673599b13584c66665fc331b8bb23fe8c957efcc727e349d327489ca2e05fbb37185257edc84e7eccf4a3d18d017ebdf820fe9fab0ea805d7e9c98a26384c127bcd4e12649e327b8b522784dbf24b8b0634e897936ecdbe36e8c11361d25646c4d833618ca23605fa346d92424195f9f49591e97e6c9f2287502340891a17e5cc7226189f62a05f933cd850a22688497e3c9862a25f8b3d08fc9323cc6e3118c8d7e1cdc214b48430e7885e1fd481b206816614a483f2108c0e20f4e133528da63845f830d583a60fe5f7f19084c137ecdda37e8d017dec3ae0fb415b054815a3045f7710b85da1f584f97dcc2d61b85f6f1098459) (ReplayFast.packedGroup 6 0x10999ce0519fc680a84fd7f1d9ce174a025006d9661cb997e1c99a160f394f21cf999610987326908d1a1bb807a1189092488904a423923e40c908649190b24278da25448a0e0068db667384fe174a041006ccee332873e665807a1108426004801a051830a6738ad62b88dc268d9a3e25e8d5200b849a1da86e9544c1920518db667354f31cc9a421bb872e65f872668587920ee523315885293a3c98e0174793399873e6658426346807a118909248892323a38f563979a450eec4421cf99965d2974e67b83ba13184e266b9a3a1e38d5e12f803e03880de1e4a0fe1ba494b24a8ae2252479367b873e66583ba13199ae1e384421389a3a35784be035997603780e2011803e12d859e5d2974e1f3a0fe1b886ee1cb873265f9a4201e8d1a1e499ce14687973488d011e4c42614d814a13d90ba48f908e11843bb67b84420ee878e1e587ce54499ce1e484be1cf99963378d663579a3e68e8d127f147931f3974a5d3802600f80e203780d61e4997639e8e761b28b8253c9a41544d9ee0ee8796544859e1cf9996203a109544c78e11095121e484b17f1c4421cf9996109853616b8da613e90ba48f908e115845a1bb807a7dc997d1e4c7ce1e384421cf9996009803a00f80d61b899761c99a161e49086422924649290b24389fc667385aa82ec14a5565fc71cf9996153882268a85be19d824a095a111544c7ce1e384425d2974e33786d639e8e761b284c2690802603880de0358b8265d94f2673880e208883648e9a2a0fe85be0f7951153cc73e6658d1a10985aa14d814a13d90ba48f908e115871665f838a0c847970ee878e110879653c8cde12d54f3110878e1ba803e12c479767b83ba1e3879611094f2843803e03586da65d87266858792421924642ca11682e99cd53cd9ee0ee94f21e387961108cda337a1221b787267f19a15845c14a28d610f0ee878e11084bd7ddcda67dd60bb67b83ba53c878e1e5873e665a0ba842da161539fc582ec4421c986de33a857214a5fc7846879153cc78e1e584421cf999600e804a04f86da1ba872e1c98cde65f9a16130807a1538792421908e491923e42c903228d99ce189815665d99662bfc3ce84b4a371cf9996153842613f955a36987d682e9a3d1e5c442167879600e804a1308cde1ba479716784421e584c200f80d61ba997633a85aa84547971678cda359852e68f85ae67343bb67b844266b83ba16785b67f185ba16c997668f9a2a0578dc2208852d0eed9ae67b84421cf9996109974a5d394f249190861e49a161c98796814845a0188002001808201e807268d997e659892e0b583220cc838a0df8afe8428cce39f8e7a0568b82017898e036897228d8c1220483ba1b6878a0fd610b0b584421cf99961099f721b9876a1f3880e12399ce428a03e13d60531cfa10a6654797110873e6658532154853665999ce055a0511e4c73e6658856153a10e690844239d87921cc873e66584265d2974e34b8a32114845a6758d1e3449f7268d9a3a1e5892e0298b06274897528ccd2e1cf9996018808201e807268d997e659892e2c18a31843c426346870e11554f366b99ee84394f21bb872e1c9997e1cf999610999ee685854e8476133055857614a612f0508256061611f01ea11a114610f427873e66584261daa10e1238ca2354800202f9a3e65da11e84ae11a116611f110873e6658532154854e14d996668599ce055880e18d851d53cd9ae67b84421cf999653c86da1b88e76690a11e1cf999634687ce109950a673880e685870e115a11b422924a4388679542d0b242784fa13d8cb2004849553cd0b266b99ee110873e6658426012802e01682c60b782da0b5997e01e94f284686de3338cea3998e7e39d9a4234687161179092488904a848950a14aa12a15c9a1584ac73e665871601e974a5d3857665983ce0c28ad62b8a12768d888e25e550b1cf999601e84261c58d1a1179092488923241290b242799ce83284fa13f8d5200481460529a3e123996665d950a1659a163ff8e9621b8309542d74e574864668a88be0fb9509848c73e665853214d852a673611b1cf9996846a11f15385367f7611b1f3873e665997e01e842613e99ce2039a166758452423923e44f83c622054f31cf99960b5997e01e802e01290b242799ae67b84263298cb2124849600480be65d94f21f3955a673880e68599d6153845e422908e492923e438913e19d888209283ce844d96655dc57606c555b109853613d54f33298da21cf99960b5997e01e82da0b7804a67b8442109974e1b78e766908716117908a49290e2556957684499ce3699a3e1919a2a22f83ee53c611714b99cd844c52a14c8679843c73e66584261da878e66b84c612460e3421873e6658072109a0e2118a10b346a103344a0eb81c9a411e4c7321e482da1b860e383899ae421873e66580721cf999683a9a428409f6e841cd1281c61031cf9996133a07183dcba22e060eb1cf9996346870e7db9a16131858667b60e3421873e)) (q (ReplayFast.packedGroup 6 0x1cf999665f94f201e9a421c587d5179c23200683ba20488161b0873e665974a5d3853255599662b5879265f94f2690871617981c20279a362b888b23e28b1a596479302581c2179d00622c42c7802908508cc73e66582c640a9a42346801a1f383ba110842620a85e60ed881220d83ae2099a166739a2a41085421e495da118908649190b27dd84f668f8146052996665d858a0a8861e06c802608c55db1cf9996018808201c9a366598a4216281c140ac4421cc8e761b8479317585ca1e4997603599ad20ac2c600683ba110873e665842639f881620e882a1b89a166739a2a1bb872e1cc854265f9a4201e8d1a118908649190b27dda025179c2c600683ba110873e665974a5d385e6283888e2b59a366598d1e020923a555902a0f29a161c9858637b88b145ad1e245a55571cf9996151855a7f7502b1f384421cf9996109819240c902a48f924642390b211886ee41086e26858cde20387fe6739a2a13d859e17284b666b523b04f814605099ce65d856636d888b1808525179c01a1f383ba22285e5410c4421cf99961bb870e41086e1222c566673858a65981461cf999601c858614c8889179c01a0ee84421cf99965d385e6203882236d9a1668a923a1498156057996665d855a3978e526919a3e7e285ee3e595d948ec01a20883ba17e86063f099ad411e07a4214fc368f9a2a1cf99965d38e5a3979a3a6919f8a197c4ce3e595ad179c2c600683ba110873e665974a673865e009802a17985421519a1665987261ff809e02586e268a9a3665f8cce33a8e761e48e026908f8a1c58ae206f8b1a1a5960d179c65e0188026673801a1f383ba1108fc21cf99961098e5a3949a3a68f904e369908649190b213e859e17485e53f0c2c600683ba110873e66587261ff86e268a8cce3378cea39e84be38099ae3de8e5a3949a463f09a3a68f8f961339555197d9ce0b1801a0ee84421cf99965d2974e411803a48e87261ff86e268a8cce3378cea39e879212f8e023e28f7a4018e523049a463f0996668f81623e5854619795d948ed04604f99ce00687ce0ee84421cf99961099a161508e5a3949a3a68f8d123698d4a14090ba48f908e480904e003807a330997e399872e7dc504f1cf99963448426413504767390460709965411d04600687ce0ee81461cf999601c9a16150888b1098e5a3949a3a68f888a369850242e923e423904f118845a48ea029411c01a1f383ba1cf999610987fe68a8e5a3978e5268e9a4668f81c23e58d4a36985da6598e0e151922a13e915643142c7006873e665974a5d3804a00b82de0b185324139a16203881667385464119965413c532006873e665974a5d3855a1509966673883a411c1c22b5ca3a2918c11222c73e6658d120c2ce5a68e42c71cf99960b5997e01e801a1b586c60b782c6016802e1f384265d2974e8109a1667583c68429a4234b904e3d48f36222913e48f908e41184620c28d1e2b5a125413c73e665807a1098ec63c08ad668e830a344904e11891e2425610b1cf999601e842634684624249222412830283fc36e1f2606b26289e9810c73e66582d665f807a00686c600f87ce0ee8442814880e1ff99ce68a87921f5871653c9a4180ac4ce66b54f316192333e088b11f5c73e6658426118908649190b213e84f6369814a1619a3e65d861e574479316785ca179c4b266b401b0ee801a17987d668545e70ee873e665801a11085e61b78e7669086da0b5997e1c592321e445e700683ba17987d716188a1179c78e66b878a68a876a48c801a110873e6659a161f59a427fd804a0b5997e675807a81c873e66584263448d4e1338462179924642147d7685878a68a923200683ba1cf99961c394b2685873e665870e59195de1f599ce15883ca65945e71cf9996109909e42c8492274859e17999ce7e19a3d48cc01a0ee84421cf999614c849a673854248c449b14c849a48cc8a2685449b1cf9996156849a659401b0ee84421cf99961c99a16006855a1509966673849b0558db648c401b1cf99961cc9a42346872e65f807a1c99a161bb83ba11084261189086491909e42c94f2006849a1ba876a1e2878e68a99ae27499ce158815648c851e7f48dc27f1c60268f9976544cd523ffc0be12749d317287d613e84f632c8012127449b1cf99961098d1a1bb807a1189092488904a0b1849a0f18309126cae268d8d3200b8ffd006d4f21cf999610987326908d1a1bb872e65f807a1189092488904a423923e40c908649190b21c99a16110974a5d399660f3849a66b801a1339a3a1ef86ea00b805a0b182da0c28ad62b89a365448d2625d89d2356cd5a340551333295122838979126c3ba110878e1ba803e12c861218285fa68f9a2a7dd99cd006c72e65f94f21cf999610987326908d1a1bb807a1189086491909e0ee84420069fc61268d5268f860614b804a1ef86e9126c4421cf9996109a02a14b804a05786ea65d876a02f849980ac73e6658426167860281a5fc765990b21cf9996) (ReplayFast.packedGroup 6 0x42f879265d861e68f8da635481c51e4c14a02f882a141475f0069a020c29a4239a873e66587020039a2a167842618085fa181997666b9a3e1db80be35486b2801849d113ccaa328842642990fa124844e1ac430b1cf99961d7a1060c2475f809801a680800e68a85e666b876e32c8cbe368859e1cf99961098da6673843e180856628c997602f849e428924a40087921f387d214a9a1604f80220b2997e1d78dbd1e4c59e1cf999610985e666b8cb20069a020039a2a1db8da6673860265d80be12790a249290f61598cba1ac86ee1bc923268545e717e861281399cd0c2c30a1799a3e184880266b45e7352a0710c2c00e68a859e0069a021cf99961098f0268e85e667387ea0c299ae184860e68f9976052850642d924a486a082186cf96383430b0039a2a0069a023c09a3a28c830a685858617999ce1fa859e1cf9996109876e133849242790a2491924a42190b6117a02e14186fe659813e052997e65d80960a881b1179c00e68a859e0069a021cf9996109860217e860665d99ae68f80be1db84ce39789ee69190a63e5923e4878e0d0c2c00e68a801a680873e66584261bc830a15099ce18085fa65d99ae02f876e13389ee411845d0c2c01a680873e66586f20039a2a1f4859e1098462421924642790b213e8fc267399ae180876e3ff9975071c49e0048505003c73e66585e607199ce003853667b860a0c299ad071c5e61cf999617f862267b84c666b400f179873e6658426003923e42e81c667b84c666b863e18e9041003c5e60069a021cf999642392028148792182861a66b9a3e1338da63549a3a83984261c08e6a00384611e4e05243e908e179873e66599ee1389a3a0069a021cf9996109974a5d38f02690870239a8462002808201e80721ae9a3665f99661f78a42685874a1658791179c01a680873e665842617999ae182862218f863a67b99ce68f997614d900642e923e42384561c09a42841801a680873e66584561c09a421099511229c42642390a611680021234803353a071179d1fe6858802673859e1cf999610988a61f385e614d99ee185861a65d9a3e0528da6354a09a14145e747f9a16229880a20187ce20099ce167801a680873e6658426179950a1bf8702491997e6909086450951328c845947fc802673801a680873e66586f215085e5229c01a680873e66588a617986ee1c09a423e088a9179c802673873e6658456274908665d924619185e668f48a720099ce0069a021cf9996109853214d99ee185861a65d9a3e3698d5241d909e4289246492908647f88a65449a423468e6a117800f0038cc1544cf8222b48a70069a021cf99961bb870222990133e09a41200c01a680873e665843e17f863267b9a3e354901242792464219512154854e6599a1620094f1544c01a680873e66584561bb87021bc9a42685880236fc5723e088a5115c73e66584261148456018808201e80723469a3665f99666908a4236f54f336da13148ee08e42251533e08d2e38051431cf99965d2974e450514f0598c11071c61a813873e6658426167861613f814a65d41bf06f802a0714fc316785fa3f099cd450cd1e68d80a62238dbd413cdb680d45e736985e5410da3e65d900736985de05284fd3e2c60e357a095274c0be173842627484963288cb211582c61f549d3109909e4289246492908642d845632987d525ed22245048e3107941d222c40250748274de841a4ef47d705285ce13f45e71748d5283243bb03884b908cc15e222401b17982321e399ae1e29a2a00686c21da83ba11087d625e99ce209853255599660558db62388525209c97a673873e67599961098826421924642785667f495d21819fc5209c73e665997e01e99d6109882525ec73e665997e01e99d6685842615089d24919086209d00611847d71799a1608c878e66b878a68a876a0ee873e66584261f58532159858a6739966274924683847d71799a1600683ba1cf99965d2974e3e29a3625e99ce150974e5d283ba00685e63e29a3625e99ce11082321e399ae1e29a2a7f49a161da87ce1cf999610989d249190861f58826401d04e346a0e91f5c73e6658426001807213d996642d8a42492914e1f5497b0298d3224b883620e8db62238e0225e8dbe3148e5e3e3482717988253e2c5e668582321e399ae1e29a2a1da873e665842634780823e299ce15088264219246274d09e42c89d1209da161cf88266654fc31cf999615084267dd84f668f814a18799753e2c44208c878e66b878a68a9fd2006876a1f383ba1cf9996109974a5d3883620e8db63e295566598ad602581561f581ba14991520a8860648f997668f90a65444f8b68a9fd257588e31818fc120accb212748271098462413870e83a47d7025882606e814e1f548270a887d765d83de23845e708c878e66b878a68a801a1b087ce0ee8442814880e205881267385ca179873e66584265d2974e16187d6209996601c923a13d90ba48f908e116830b1338309209cad61e447d7))) (q (q (ReplayFast.packedGroup 6 0x32453933688c89494cc0e3e352331c39cd5487c782480d24244751ff47b905b490905947dced63b38d0146dce2e29f51773cf8f3a340514b0258322450c04a070513f2b38f3a3a051272b1a00d43fc5de79e50f731d8f4223f8fd143cc20e2a050b72b18c4e2c450b32b18b112c2c9522c250ab2b18b09429d1fa47d509f0b586d9423cc762438e323f3413b0d7898e2e0413704d802604e46af36486ad41fc6a67b64e3f38e8e3e34050633a88eba34050433f98ed231d8e9a3aa8f2a41050571b0883d410cfbe404ce163888d01400c3620fb4fff0ea81f20fa4fc3456912536fcdb61494da34798d0749a9265330cc663b288da3e74cbf1468d0132dcd9e39845e731b85e528dc98627a4a33495925127bd25a20a8aed271d1b63d7924249648e727188a746c8887495917520ad24246d481f23b83627de481b4948803495926d1e4d1b24959055179cbb2179475f7e792511abced231d8d8a3408f3e3858fbd1aace9a3aa8d01187d1fa41f46074959061179cc4a3fd8c9515bcf1e3d744fb0d29f79127cc6e67d449b0ea83ed116c082116448f31389522c344571d18471113cf420eeceea3f1430b3428d79071c43a35ba0dd006c43a00687aa2e08d6e0ee401b10e84b6003ced6836400b0069a021cf9996109974a5d381c667b830a002853214d855215399ce6599a1610f8db653c8156206881e2b5801665f807a1bf82ca003844e117908649190f21ae8e6a4549a41113d74e5d281c667b873e665800a14d99ce1539a1614c843e36d881a154996653c881e2b58d063469012380400f07199ee1cf99961389a3a39281c667b873e665800a1389a3a14c974e5d28536673854e685843e36d881a154996653c881e2b58d223959a4638088960069a02055801665f86fe0039a2a68f9f8a3e59665005c096070400b12381c667b873e665800a68e84e2115908a49290e21678679002c48e127830a15b997e005801a680873e665842611386ba002a0ed113c01a6808e6a839401707199ee113848e127849a685801666b824a167873e665842643f922242f84fa3298462018800601c8a3665985e667344fb123801666b844e092830a07199ee167873e665842613e99ce1899976095996602585e7055957515bc48e127873e665842601ea0ed127c49a685830a123908e48f913e2218f0a6918f56839449b123830a0069a021cf99961098f026908d1a39a849e1d2997e01e82ca126449f3c0848e00599ae357843a0c2801a5d28ef659195de4c18d927ec8dd63a08d01123c01a680873e665870269081c667b859e1098a323c09a3a1388d1284a401707199ee1cf9996131801a680800e68a876e0c2859e1098456421924642790f212380161ab449b11886ba124e076421444f0c281c667b800e68a859e0069a021cf9996109849265d844e66b86421899a3e6738da613e90b649290e21a0444f1db84c619d90e648f844e229449307199ee0039a2a167801a680873e665842612499ae1db84c602f8676815848d124c01a680873e6658492691849a48f849e1c08efa690449b1249a4607199ee167873e66590e61268675127c1c667b873e665908e115849b138a0c1124c30a07199ee0039a2a167801a680873e665849a1c09a4212490de49190b2452a0ba673862a68f8f960f788e5126c30a07199ee0039a2a167801a680873e66584261269a3e18a99ce052955a42e90b648f924a42390fa43884926908d1a39a846200286b9126c4263e5868243990de48f924642390fa485849a118800a1ae8cba32d8e0d126cca23298e0d124c1c667b859e1cf999619d84e281c430b0039a2a0069a021fa99ce0c2862607184920ad99ee1cf9996659855265d825612684e268e8d5e65d9a2a0069a021fa99ce10f87d268587ce5d38db615c881a14a803a12f87a60fe9391126c1c667b800e68a801a68087ea673830a18999761249966095873e66585520ad87d268585724e944930039a2a0069a021fa99ce10f87ce53c430b0039a2a0069a021fa99ce10f87ce07199ee167873e665842666b876e131830a65d863668f8d52124909e491908612694f2659449b1cf9996131801a68084261548072115845a1c0a1010c2c1c667b873e66599ae131801a680800e68a876e1f49a161fa99ce1f3859e10981ca02f865a1238dc242790a2491924a42190020c284561aa849a6598072050845a32b8021126c43e055856e14a430b10f873e6658552848815665941c70039a2a167801a680873e66584260c29a421c08d1a39a81c61f387ea1f499ce685843e18085fa181997666b9a3e02f876e354849e42790a2491924a42190f61ad800a0b2846265f874a12641c70069a020c29a4239a873e6658d1a1c0859e109974a5d3875e67381c666b843a184860e1799a3e65d814a14190ba48f90fa48086b21ae876a0078cc23518d4a12f9a3a03880de3bda0f9071c75e673801a680830a6908e6a1cf99961c0800e68a859e109876e1ac90fe48890aa) (ReplayFast.packedGroup 6 0x632c8ee675513f3b7913d53cc43e53c4f8b10e8f89581c43e7f856032eb8c8d57fcc7a7e055fb0d1839157dc36224083fb31e83f957bc98a2e055eb2b88375579c81e1f255df00f832d575cbba3fc950f3678f1550ccffe01753cb08293a70eb88f60fccc7a0fc52ef02181254bacdce576510f31c89862e0507f6579abe1369b4113ec4da71a4457443845612795fd115d10e2e98ac611596024ba92ee106841e10194324f2950e31e834a3ff87c61f084fa22c95de57995ee21ea00e0c5831e01781fe04e83ea3bc8ed23b383ae58186de57a8fda41f44fb115960210694321f195de21e87c257988b2101950e0d28c7a10793ca4438ba62b18c3e4ba92ee554a02e575801a12284fa57d8da33219d8913ecb923f58fe613e96063c78da13ffcc7a3ff51bf2b898c927bce8a27b510f443912e77451b331b93a5327cc6e2ee8c9d44bcc6e2ee8ffa327510f77495fa115960257f8b863178bba2b08c3e106841e10194324f2950e31e834a80387c20b995e61f195de21e8e8a2bb91b246f925647e926e443871e1a995ea7539f7a58188b63c78fda44b5dd37748bc22eca071774d5fa8239dd1463d1fa46349ef2b08c3e21e89ed823cffa809cc6e32748872609f9a26f88864605dd357f841a50c95fe57b8456580a0ba2e28ac230f841e10193ca54384fa57a886e3c887c682395de27bcf5e0bf89ed57dd91e57595521f0801a57993931229d99368d5ea31796068099dd257d8a9e3828c8a3688fa113ec34a31e8c5e75384fa0eb881e58188b60fa95e63c7820e3b2939257d60bb5808fda58187c657782fe823887a2b08b8a30f8aee46f91fa443871e101950e75387c257a86a6579608f3a287c6577608307c81fe017607350c841a57f605331b84f9813c74a1f249c32a789c1544c4365444f333cc8f2e340517b4909179810cd021aa8ece3c56037378a03541cd15a41c60373738d01803c34a04883917ddce367dd5da33ca890e2cd59f71d288a1499d26a31992663e750fb48f90f9115dda211599f5542cf2631988c244bceca3e74803200912d115d2ea4bb950a1159da317995fd542cff22f08c763ca8ed24108fbe126ce4a3c54457115841e4f2849a80351a33c988c255d449b0d28c7a2f092ea4bb91a2367812227889ea80b87c20e480a62638916126950a0fb51a357b91a21f095e657a9606774834a31e92ea4bb955280b95d6245848a0fd9da207f84b180bc34a31e869608282be0fa810a04583a67ea60270d28c7a08383f60fa8c0a2a18e361f08915326cc6e326600f101950d7f7cc7638b8fbe3f28b763ba89120848a8943ccc7a26190f10eecc7a24283b97f4cc7a38b820e3ef8b762a25fc746491717ddcc7a7dd51a32aa91a17e3c1aa0175f7708b9f8d2bacac22ba5dd30d28c7a22d88ca0fd820a5754c9731b8c95270c98227044571798455772c2e62c4cba62c4501700891e24055bef1a582bd113cc76113445757f840611551b726191b5115c5e61155a3f47e91bd68dcc6e2ed8c95667da4a66784ce66d519349a9191448c08606c4dbf10f8dbd3e1c8d668f4457115950d36eced23f79042320cf1644f86ad2cdcc762cd445711591212c4cac62c44b2b2ca8b261e14b0b2b18b09123cac6123445757f9f761154b373f88e323f2445720795fe1159a4267d48f33b58d8a3c5445722583ae23d99f655495e6575848a22d96063b2834a23c84563178c7a10783ea4f281ca0839a3657d445722d834a57992ea31e841e0fa93ca08381fe12c845523ccbc20d2955257995d612296064ba92ee31e866e4f28ff20fa820e07f95f612c8e0a115986e77488f23b58ef63919dca33284e211d9c7d23ccff22e08d62391899e36e8d9e3e18f15115d5d658195f638281ca2f0955212295de3b28c2631792ea3218c8244787861df8b362d08a6e464926a46b88f27f19dce1c187026fb9c7a02884557f1d5de23c8ff24bb9fc63b58daa3915fc73c58d9e362899e6178b8123cce863ab88f257e5123448950e7e7cf3623f8c763f78ed23f15f7767d9d4f23f8c7613e512344896052c4ceae2c45a476799d4e1329ca9690cc7a13e55f331e9f79448d55257f950e0eb8c7a3cd841a107881e50c93ca579834a13e83ea22d88f6072820e57595f612291222a591a337b95f1448ce0a3b28c66447877e1e186a22d0884e29b84ee46985f6436d15a436511f319912244791fa49091a249c8a6a2f38fa968fc48a1e15a373828fa6680c5f249d90d348b90d167dc41a50c59d731e83620eb83f966bc9f6304597f2188f5d23cc2fe2bb481f31e881d113c8f211359772ea90b5400cbee2f79001446c116042805d1fdc7f6446974f495912d5d2cf1e330560f02181b9445d26a4454e3b38e95d9471d26a4718b49576cede3b98d01574d276467d22e46755771a98841556cc7a23f9f7932fdfb232f55572b38c1132fc8ea211884a1b38cbd4e4cf9e2a79391544cd2a11d550b0e9805d2c4cc522c4508345690814e9cc46)) (q (ReplayFast.packedGroup 6 0x53823938ecfc638e8fc9891d1da42662430f09f9988fcf260cd623b0eb83f1081c9960818a81808c3a60d583ed1e0c6fa1e0516f45b8945483c3a680851a3409920d200d1a2200950988dc3a6304623302181b588bc9f229a622b0609a75833c9f283362270bf9c39888c50a20f621f3cd884582ec35e82e621b7e28599885cf223d85ecb1a988be2189ec97bbc1de6e74ae730a893e2b95adb7d99eee1c09d156a2da8a886a216777855a6b6621b14d85521539ae1885c5421519b056a2da8a7299a8e1529c816a2e2166a28556722621714f853a6a562130b38369883de7e6c6854a77c55df00995dd882c0a2881cd3e1206203029a0a987fc2120af61fb30a8aed87dcc1a2bb61f310b85361165efb150854e77d52337bea1f248c9ed987cc6fa1c09cf17bedd227be9f3987bcdee37c81b987aceca0cdc33632261e734da1e53f0cfc247061e71648481878c20e0fa492731e8c7624961df24f8ae9876c8467de883d875c14a16a84f5874c57636f5efb1bc9ef9873cfc249f521f54288c20cf86a63b2921e49c61cb80f90e1499ce323f3433749991e50cac33600b8329871cbba36789d9837cb8a83761c3057805d86fc22e2a361bb0579f7986dcf1e27b61b3370862a1494f9f3c988ca3e761af055852586ace362a161a703292ed868c936304619f38c9f71866ce2e29f597f3a2997d865c93e7c444a3128805d864d1763ef618f0268481862cd2e861cdaa340597f3c8997d45bd16e426618334c897185fc3aa08683e9836c99e2e04ae72b9a0da28b617b37b8de225c617705381b185ccf423f4616f2dd89e985ac98629f52eb37892e9859c9f247361633b38e81857cd3a25d615b2609fe1830cc1a2e18aaa24fa0c1855c206017615334c8975853c3fa088c216088805d456c0d6456614b3f78f2a851ced23ef61431b38e8184fceca825613b350a0a947cd19e47c613736789ea2788b7683595d584cc98608d612b24283ed239c93e30a88e62ba61270278971848ceea2428fd104ac0c204a611f23fa115846c03e0c861173d08fc5844cbd2287610f02581b1842cbce3e6524b2e79249386cd02280ca023868a7d841c3ae0fe61030128321229c8a62b960fb2618a8183bc8f283acf323e349ff27f8a49823c98229949fb27e8c11491cbb282343670d99245839cbb246c60e35748a61837c93e2ba8a1a836d18a46e60cf0728a69832ca6e5748fa1830caea36191ea32260bb0d5805d825cf1e3e7608b0fda0730fa83ae245416f05b805d812cd3a25c523b7db923a1a2603b27c8a6580ccd127db60230d582e11f9c7e6473600f05581c17ffc0aa35084817fdcf2a3ef5fe327c8a617f7c0a625c5fd327d8a817f3cd2625a40230089031527c9862764457115949d7ebc08a0248b0d7dfc366666c0ce2e0496325890a949acbea42a525734b8d323c58b76276524b3108c95491c35a017524336a9fcd48fdfd27f75167345916548bc43a7ff522b10ba021488cc7a7eb4f873b28f851abcfe61ab461b3528619222c40a2225217169a0cd116cd1e116413b31e8139413c43a41347d710fa08910ac42a1f55213134999947ec43280c51e310ba049477c43e80e515b10e9f7d1afc4321af46b710c86b51acc4321ac46bb10c86b9125c42a12544ff10b84fd13dc42e13d450310b8501141c42e141494724a8945118c4261184a673188a652bbcac22bb4ae72b08ae52bccac22bc4c8b3178c893e7cc663e743e331a83e13e8cc663e84f9b3198f993eacc663ea4a733188a7129bcc6229b4a633188a6129acc6229a445f109845d114c42611451134569111474d1fa474506f47e906d008d23e008513b4929139457d24a457508b4929089462d22e46250cb48b90c92d2d2422d2510b4909109472d25647251834959181473d26a473512b49a9129455d15648a51db455921145bd15645b51ab47891a940fd1e240f50274789025412d22241251d749192152f6d1da2f651d34778bd9473d1d22f651cb4758bd92d2d1ce2d2500b4728b49008d00a0084b0b2e88c4e2c25fcb0d283ed3e9cc663e95fbb2efa00d2cdcf2a2cd509f110909d253c07e253500710b900508cc43e08c5fa710ea0957e2c43e7f25f871109ff57e0c43a7e95f7b10f9fb97dccc767e25dd310f9f85120c436120447f10d847d25ac92e25a497724b89753a0cace3a042e32b482e111dc43611d447b10d847911cc43611c44bf10e84bd130c43a130451f10f851d324cc6e32444bb10e84b912dc43a12d44b310e84b12c6cac62c64b0f2b18b0d2c5cac62c54a0b24d8a0925bc92e25b497324b89712a0cc722a0499f24c899d14bc43e14b452310f852114ac43e14a452710f85252a1cc722a14a7f31c8a7d2a2cc722a24a8f31c8a8d3f4cc763f44fbf31d8fbd3f2cc763f259971cf99951b9c4421b946eb11086e91b8c4421b846db11086d91b7c4421b75d4f1109f710fdcc7a0fd43eb31e83e90fbcc7a0fb4fc731d8fc53f3cc763f359d72eb91b1) (ReplayFast.packedGroup 6 0x46dc36284a445b31d91b5109c426116504f159904d770c7628825d5b2a28a86265a2653b7cee63b791764048fc9746cac683d4a632a7898229840cf03389ce2674c570eb8c7a3cd8c563045a4b0eb83e966cc9f28c1599f2b289322f08ed22e049c73a289c62bb5987661999e13684e671e59876929dc21329d19484d986756921271d84de66c62c78b2a2c5915c4064a1482f20b8c11914c92e24c81222ef89dd913ca92865644b24d89328665d5b66199f272d84ca75661c724b893287164472e98b0d910d2aa10692c190fd32624f933590ec1fa2818a81906cfe685163172e18c8961ec15e370a3155fed87a906988615397f9906c53a906587b62b9802150987960bd82e62b6437009803a06e4a3f0278d3228f64332ab96c590bc4124da58d760f992215398d5387ce2a3878d0131bc7c631b577f151977d90ad70254f840e51661d3055a1d1909c44210f884d815c0be815449312486b9869c2aa869573303281255c8d7225cc64233368525907e24635e641b14d9811905c0320705fef0269fed904cd2a903c09a11e640b0b18b45901c79a8fecd5e12d577739a86b95dae3fa5dd977e15397698fee3fa60085566046403138a3ff15495518fec55215698ad8fdcd2a8fcc08e11e631f14fa31d8fbc4064df6397346a3958dbc412535582f5cf84de6045757144850e8f7a36e12f57235c89756137982d5c8c4e25c863eb35984bd2bfc06e2bf63cf4b684064b04c6f31ba3ce8f9e3e6535840e50763e70ffa3e310194558f7cce212a805d5ccd8025cc84e663063db35784bd8f5c0ca0308651128c50e12863d310197058f3cc6e31ea3cb54e947210694258f1d6a610194bd8f0cc7631ea3c28d9a35b8d695418f0cc7631e95225a3a3bf23396718eec7261ed63b780290058ecc2c611863af357a3ab03284bd8e9d4aa8e8d62a10195158e7cc7a8e788de23295258e7cc7631e954223196ad8e6d4da10694595c8c4ea5c8639701c84618e4cd6612d514740e91458e3c0d612c638b357a3873598e618e0d52623796ad8dfca52384637b58a8fda58c585360498ae13198518dccd5e8dc584703284b95fcc0ca12c558f35784b9541d50656397f21389865563c4d6131982d541d80263084ce61154f70a086891f9c7e654188d256347e723788d653d47e31f887e58ddcb925b0637312ea36f0118d018dac40653e636723688c2549636331d8c7a585951623396318d7c0ba8ce635b22f96ad8d5cd6612e63531079539540cc7231e814e540634f03082458d2cda613f55030a795018d1cd4a35f63432c1a2018cfc79a248555f02f85ea8ce54ef55794ee23695718cecd5212555bf5c1840653755b756f95b62a595b18cdd4fa56984124eb63334da939e0ff937d8cbd4fa8cac4065695f4f0579dd17a3d5a65678a965665503030823550bca964ed542350b950250884224e3542f50b840e104936550bd42e10293bd792c72a2135e273599fa52d1c072114477f1df9e8e77c85da7af477f1df9f4e16b9e251dfc5a61709e491dec77e2d18779884cbba2f081310dec37a88463270578626149418b01d89467fe81898c8c0e20358a8108ccdb615982318c7c146872631b01c9f6d872cda616b867e87284fd8c4c0be8c4631718d85258c4cd4e815c5b619fa056125630f05185a213f51b32ed91b18c2ce0a3e863072608a9e299630339d86e18a0c0860a7a2818bfc0c60de9c85714cba63148eae42a4e27389899229f49d72758d2602489752b9cb8a2b95c3314c9c0e70c9c5216385966f69a7e01c84e280c62fb3488d2e3c562f72e48a9e32262f32e4a2ef3088c898bad27649e919e4298a622c88c898b9cbaa045831e0e462e30248d2627589718a8c6ea1d959a73148c5682a598766984e213584ea66159a78a884e613399a58a8e2a266362df730855a6c762db72f855a6c662d700b81b58b4e2d27849ce614d9e758b4e2d214e854e72562d372d854277b62cf8b39ce66d0855279d62cf8b39b161539aa58b3c55a1559cb5721c08a04c5a936a49c8677e855a6b75c8715085466c85a937219cc61529a918b2e2ca73885466cf62cb15285426a862c77839aee1569c918b0c02a01283258afc4ce1359ca58aec05200d81c18addde272a854279a62b30239fed8abc62a12d62ab6d385467875d037389b3e1549e716d5de2a7a4853614f9d028799b558a9cdc214862a31369c658a7c04a0cc629b056a25a06c629702583318a4cc3a06083d1456cd66456628f3f28fce3b991758a2cc1e32262873078aaa322628305381b589fc0a202a8b0d89ecba228d61bb86e884589dd0aa42c80a60c862732fa8bee212626f57fa26a0fe922230289962a0626b2de835e2a0a267281805d898ca8a2a18b7a30283f9123cba21234db336c8a09897cba227a625b025809e2c360e3382898227ca0e23ea6083808a081895d9be0dc9bf5820e0827eae0220fd83f20d79fa9894d5da3f3624f07d820201761e7026a1e53d7cf223d7624b)))) (q (q (q (ReplayFast.packedGroup 6 0x9abc20e9ab66db030a24990bc3a60fa49ff08ba371254c34e07f83e9123c1222ef8c4e254848e02b89de0c58e8e06789fd48dd3e2107965d0c1c2ca2b88e6a0c192363a551672b88e6a45943030b283017b6c4ca1379d61735d42690b945570adeda70a9be61bd9cd570ac70a1bc9c297b6dcf270f86fe7b666d768889ae7c766d326289e59b3c74275366cb1b6909e0b68391889ce8a88966c793184b63579721845c15e14b5f7323f83ae8459f722df987a0fe66c349890a688266bf0238d2a11f66bb057851d9adcad22b1833191acbaa0c7a4699acce761b766af0d28ffe0fa82be0e991199aac3a20d088be0f866a73ca8fe20ee64d31d8a4d1457c94645790a19a8cdc614a669f4648d0629a669b12285f19a5ce2e852669300e84b99a3e4463b1668b01b83ce06164a31d5a4a19a1c4e28c6668302f85b6125667f032813159acae21c5966999ec00e83666773b2878599ccdc6148666f3188c1e85943230b4832199acac62b38ec5295cb2e29591c929aca6e29a8b3e84266672de83e9998ce3697e665f0d283f5996cf423ef665752c965e101951d994c02e00986e233784bd993c9ae251664b15a8471991c2fe21c9a75990cbb23fa8c95372cdca149663f1f0930998ed6fa3f696fd98dd6ca3f696cd258ceb62e98961495cbba49561f72e1a1f5850cee285061df2e2a1dd4b1c29e4b162670e9a2655d5c43a5d5629b2b1a299838ca92838626b0d5a26984dcbba84d48872a4888598cceae2c2617339d8ec523ec8fa85c662f38ca41998ae4c216666270288481988cd2e3b1661f3c78f61986cad22b386e1113cfe611366173f6945997bc69697b66132e990b5983cd9e27865ef89382b532fc8ea97b8cbd982cd963638d01981c44a73661a32b2a1a1980c54a77d65ff2a996bd97ec21297c65f7129864d97cc9f62a165072b18c7227d8e2694159af31c99ad259c9662c3645b27da45986acc7227d8e263798dd2555422b27da1a9087c21e08a65ef129865997ad15e482616b27da169979c8fa38e6507379a505555cd027ec9555978c98696265df36389e168eda3a74284ca76d65db21996a5968e5a249b65d710192b9974ce0619465cf2648b81972c8728a465c7215889a8a4845592dcc1e92d65c31a3845596fd13e40465bb466917a95f65b7219845596cc2f22bb65af05c82c196ac032015832148fcf2a48f65a705681c12c6d0b22c68ba28064edf3b78fc5968d74e1fe659f587a59b2aa9619965c0a20cc604b2c3a04a42c649b23aa499918c31291840af2ef831e02b495f1b0895d8d7c4d28d76593110843e20f658f34ca0a9962c21238d8a89961c4065b1658305ca4dd95fc9822a489bd95ec406532657723e9f7195cc64e95bc65695ac0d612f656757e805d958cd3234b90a9957c69a115655b381a159231c8c658c655752fa5531069441953c406531654b0d083e1951caaa5b06543429a2f5271cc2e271653f2548a4994ec2ba0b081f694dc0c201765331778505918c3b29184fef3fb8c9d854e152292652f0429b820ae625b4749135888cd121185faf1ae8caa118495f23a889288840af2579fae896a27e02b652b05c82b9856ca92856652725489e1948cbb6324651f3748d01946c14e0b0603b2a5a039945ce4e85c63bf236a3bd944c9f2595523f3f8923d937c69a937650f8199031942cdca28265077ec8c11867c8fa8674e8f24c8e8d28acbce28a650334c8d2227664ff3ba8906499507b4729079271c2fa27164fb14d9cf193dcf1e3c896ad93cc9f226e64ef30da48593ad19e46e64e7026a4a1938c69a0b0569300384bd58fd692234963d937c1220b0613b02aa1392f6cb4a2f664db34c8969935c752934c0a211f64cf0288471932c2d61b964c712c84b6037800d2f1cdb614a4a2f10d843e1664a232888bc628b64c334d847d92fc0c2049609f82788811ebc7ae1ba64bb3ba8fcd5adcf223c796b592dc9f22a58e0a8ba8fa592cce0a074a22d92bcdb614861572a5a28907ec1fa85564ab08482b9929e06e27864a334f847d927de1e77d854e727649b1428655925ce360848a85746cc722619d19924c50a193422b08a805d923c4f2787648b2628d71921cf2292144a319684a2195648721a8f61920c17e289647f3c78335880cd32880647b261a43991dc0ca04b647320f878e193646f13c87f991adfae0e4646724c8aca2e05b8306681a601755fb2ea831657e5b336e087026cc64631b19f09917cb4e2d9839187fdb1a2b89a717c2c3460b85eff1a5a1fd70bde6e79f8ae270252cb70b9efe2b89f094b1c0c2021812d26ecac230a91c9229d2c64b2805d041c8a626e41030408002041645b38da169574cfa6574a22d8f7c8f657c639f2fb8c918dcc36224083f58d8cc0a0fa61df30aa1dd8c5c43a8dc6313135a311885cc3688548e72e288e5495cd22495630f10ea3dd8b2e39e8d862af14fa30d899c3560fa599f31d999d882cc1a8c5612b359a2ad0dec0c60de60f70238471) (ReplayFast.packedGroup 6 0x4d1881e4c393ca4b0934e4be8eca31f88a6842841a87a92a94d1d3463f6934da13ced23f9a11d9d0e7229fd823999bc41e4ff65bb122866674964437839dea1539c9190fc1ca8dc62430d883f54d8c90a0ee83629b853574d59246910933d4a1ca9e9c052834a0841a4a1535749193624a6933e4b4c41e4b052cf2c791c9229c8a64b38c3e30c92d14d4c92e4d49c524d548a730888a54d8d2464cba1ea4cf892e4d8934671493362b092c20e78c1a4648d068908fd637b932699ba15a3c68f26381a1464d3624396e8bc2919834a4c3950a9d04c1b4cf8a9e4cd8c1a45f91ae37b93364c9a43e890a1dd4d8d33e914931e2e48a9e4d892c196ec4064b661eb914931d4d8cc223c88bc210192da919834a4c3a742230a1e9229cc2630688a54d7c93e2e3a792856837296e52d324b9362714935d229c92e00d805a01480462299c524b4684b3b48fe642361a33cda1a1667c34a66768472ea8b0d868cc7a0eba1a1919ceda31e836291968432ff8bf22e049c32e489c1a0fc11a0b0632736da325a0ee3d255068371079409a0ccc5242a60f337aa0f1a0bcd2e340682b1839fa5a09d156431682334289ae25266c3308a6c265f67ff31889f2473a7fd1e4cb8a1e4a1dda07e4a23c549d313189d1a06d9e283bc26a65c5fc7260893e27ca57e7f18a65466e0ee24b9c51402cc622a489822b08c2a24f900a471918245c919983bcba683b681766484d271a6813235a4b5a03c3ea30290f1a02d276467a159a01c22e08a665f2438187082a65d008c022061680307298c99ffd17e28967fb0d283ee0fa820a24567f70d2a3dd838c22e4e95e233b28fa5450c0964508325466e57e03a91996efceca235a0e141ec90a92e43a30e8907a9aa5b9b6e685aa16f9e216e6dbbe1699b99881e27e881667b829a679041cb8a24f8a92260810588dcad288d66cf39da6cd9fce18a398664f0cf8f8501ac06a99367ef2faa6419fadd4a6e785ce777488724f88859f9cc768e4a4c69f8cbfe8515c6f1389c6d75ac48a75a67df1e6a3919f6c0a625b6507313a50583bdc523ab8c5234ca0ed1fdc7f61de4ee712da3923b99ff59f5c4b68e384b233880267ea5d6b22e9d699f4d13248087791e4c7920dd644f382a79141dc9a2936a44d1afc0b626b80fe4688d81141c7fe1c986dd078c5ce02f9076078903e42b401f10b850642e90fa7f5801e1af67ab9ea9661349cd2684967cf184a3559f2c0860aaa175252c07e25257770b297759f1cd4e78b67c32dd8f15503ca1609f940d9efe5ea36067bb33a8e0182fcae201f82ca39a870682f67b708892219ecd03a06367939e4a1dd848d1b6303a12196bc20a8dc5f9b82e8b81466e5ae7e64aef465919a36192022ca8aed832ce0a83267af3c98fa1920c9f292067039c0a20936ecbc236e4c833b48c819eacfda59967a72f08ed23f9a7063c567a323da05193ac9f293a610b8bd8e0a4799192341a10a298679f0bc8ae99e6cac62c49c52029888e8606797232a46d9e4d1ae464a15996ccc3296c678f8918d819e2ced284767873afa6119e0c8f6841677f3828fa99decc0e0fa677724f9e959c3cc1e2a5a70d9dccc0a2fb895606a8a499dbc8ca3828f263ea676b2ee89e9934cd3e93467674ea956a1079475993cd0e9934d530eb8f4223f884913fcd5236985d213f5fdb7f69c721369a397f6c4461399a3978bdfda12559cf78b89ae67367632eca0259d7df3678785d2766675b243822e3f48c063038a8e2de83f99d5d4023f694099d4da8a9d3c59a115674b088862e8086747035862612c6743667934d581d60636d914e14a673f110843e214673b2b386e57fec34a0fa41630588239064dffa064595b0978252656434f0d399999cdc4be0e0800d697c43a10f865165bd96e09d9a5d9cccba625d672f0a883e99cac3aa0fa64a7367a4a6484672704281220e0a0d9443d0f22fe910d858cd027ec8ea21b2a161006e4c61e980199c8c34a692671f4648d067f88b3e3e6671b30f887e3d864ef02283311d7cb922aaa4ee1d7a28991bc39e219a46d9c5d2ea3949ff59c4cf2221aa46d9c3ce0a27ca2ea8c24b2f472919e2cb8a719c2c0e212e67071ab8f3a90667039a791e59bfd5da7fd66fb3798d01826c3620fb555f19e90e6819955d10ae09a10a66f73b48fcd124cca632e849211864331898d5e7e9636f34989758d4cbb68094abb2948ab981ccb5a1e99ed57ebd0ba7f990fa7eb457b15e874611d5ed707184be0378b81734e0722485c3b90c9401054c1b205483e92a8d6c62a896e9709dc2670ea36e4df5c3b10084065005c2751ca3524e75c1b00e802a04b5be315aa3f56f2dbca7b59c1a1c386f27095bcb6f29be273b87067315be31bd87127345bcb6f29bce1be9be1706ded6706870270e5ed71c5870a1bf9ed59bccc8650066ef79b9cde1319d8539bce6e39e87659bace6a1ad66e700e802a12e850e11e44ff125801213f66e330383f993ae1de93a8a659b7c0a629261eb3f6a1e9)) (q (ReplayFast.packedGroup 6 0x12f81261ee93e135fcd121338d4e35f430f117853201e901a6258d121c58462425916a424904a02d8ae2253894a2688a0e2b1830e4ff501b02d845e14c8ac6275988e0208d1e53994225f18f026278ae24ff8716118909645a901a253894a28389a20c3c136706836e0c3817a88c976d508d4e602d8ac6275988e347808211785323008ad22d98be22d38386022832e04d812692f86ee26880ca1189892610909645a8946285976e162987632483ea1319421539c0b62b189d66238d1e020845e14c8446092a25e5dba35e5f194e6620859a1c282a6118979a62490960508a169ec54e762480b6897a35e5f1976e2b189d662383c22fe8be22858a4a59a94e61d3a0dd8d7cac62b483860228325897c0b61178ac62b48be22d380863249892165988289797c60e18325897c0b62b189d66238d1e020845e14c870a0f18462425916a89794eb2b8894e2528aaa53a566b02d8ac6275988e3c0966a62762eb5e6a18782c82865db40b702da1863969875897cf0262740b7625989202d972a8619876117827e162976d02dd72a01984e6856909a47690964098d12861987662489b603f80b602e979a610a82a3518d7d861d72a019845e14c84de8569086426908a81e91da43898920a5a186626a2ba19f984216785c2622a4066258d1226da345861d72a6248066137a15a42691da861a25e62561875ca98920a58066137a15a42590262b18d56861843a00c984202e80fe26889aa8db988d8aec5ba8d7625f13789b6360615b11785327db8d1a344989e3c0989582fcd56861474b2b18ad21d2a4ed117c45e397a0be3a1845e2d88b4e85661eb32195a5871c7ce5dd615b3968f1582fd89e829a0be620845e2b18b5e2d398923969896115855a5db8a3e62389da269875a5f183c653160bf117a15a6278f026258ac634ba0a66208456156976e28f988e82fa66a2d78b4e871808687b89da70661c762398962d78b4e5ca89e626b964e6208c022ff885a87a884a5a560bf09282a20aa979a5ca84e61af445f61da1c6117989e829c74e829445f61d8456154976e11784e213184de62598425ca843a357a3ae611a0b28618e971e68655117ce9611760a32b897c53a5c6ee1c5a0be5f1445f2b18a3e623a15a346a1c61179086424a0768288e963d4a2ba1c9874a61fa25e5f14e972b18a3e623a2ea1c9874a61f97c639a8ae23a562eb2b18a3e623a2bb82f97c62b89659897d77687fc7ce22b61eb2b486ee1bc870e61f989e1e2a301871d8821538455861cace2b28d22861615b2b1808201c988e850ca3e5db60df2b8989d82fc0969ad60a73e0a0a519dc5b619d60b30218aca2b4814e94d41e742b903e07960a734ba6693eecb763ee8a7d503c9aa503607331c8b5e29d8c1120bc83220b4d5b3b88d597fbd4567f8d40210594d57e4e1fe6c35f873d0a5e52cecfe29c54a572ce8a55459c706459516f020916d4a7cc364a7519b3fc91997d3cd1682f410730a810575acb8e9e75d0b154a68569ec63e9f757771c19775141c78a14159b32e3a5b1252cd16252597f023a4a14f1c5927fb53c305aa509372c16a372496331389614d9e44a011535719a845532fda5e32f44a369784a123ac8ea91c535330aa0dd30bcc2e65f532f313a53d249c92613080de82953270d2a2e6820531f021a1754bfcf46850516f347916e10952fb032a7cd4bcc0a21d484714b4c09e28f8a42897a181190c642789473b1ce88120b79f85259cc4e25952b34ac92d272c84d674252d313384c67a952b376d9d561389c714abc20a9ae515336d9151014c43e00a80520579fa94a8e6ba14783aa0fc529f2a6a481209c8264d94ca34f193be3f693c119dc4c609a86764399fe68199f6e328a6814a4c6367d351c70828659390c3c282c4c1b8f9a3c92f2ce429d64b0f2e189ed26ec59e12d9d691d8d0aa1d88b0d229c92e24c89d90efcc52868433b85691964608c3a27c8c6224fa79226e83be287404701192464cf40478f3804687aa84e4d34047011a1e9016cb7e81c40473e48046229a3ce4c9932e0ce8bca0eb8f9224b80360168e0a4bea7f623d92aa4d192c27149f924cd8326115a2ba0bc81823e59a792f2cc7e24b9346714a1c64b0931e8569192306433b4b48eca4ac92922a58c1e318833a2e5833e32283364798bca47189824f292a10ced2b24a492ae2e489822a58c1e3188c8a0cd91e647b8bca46499b22d281ca0cea72284188f64a752af4bca7f687192ad4bcd29e91492fd4b4d29220793ca4bc52b322d92922a58c1e4f2a23a690929e0728b9632291e646499b24a8e1c64bf52932a58c1e38292823c7929292da10a22d88d688e81ca9a7a70247993528558bba2e5a46669092a14a4ca963078b262cf8c8a47c9fe14a2ced23f9a6594a0cc1e27ca2ea9c78f9a4798b2632248a74b49299011d2d222980469159289011d2922298052011a7424a0529322993564ac841e4a448a7229a1eb4d59315315cc4e91148a78f3932e24d8aca315a84e) (ReplayFast.packedGroup 6 0x11787ea14f81461bb86ba63f874e19199311aec1e269e86b91b9c3022d146bb01c853e05186ee644874e652864734684620c0c302425430b2b38aca86241e314f8146078830a1918da602d90ba430903a14f814610b86ee2b187461d597d6645806e0b286ba641a13a283818e0a299091aece6a43e892a34590167f58d4648b464711787ea1d198fe69e99110c2c1e211787ea1f3853e05198161e6830a245864616b85aa60c915a5e44647901982a3e4879a15ea39260c457b36980b635290c64558e0d0c2d816167863e18e9792051853e60c80b680290de0958681078c53e05181e25fb980e5ef874e01b98360c2849260c430b01b853e05186b28ab8cb215e920a0c28e4a60a430b135830915ec06e14f814640b8e41140c4d660a41e311787ea1f387465f587be1d1984e01b853e05181e2124c6b202d41e363f84362b38aca644849211a8daa82f8d026438d461359012051891624686460f597a209581e1124c53e115445f14f8146117849214087461d597d66139916168977683184f5140d7ee60397be168874e13d983642e90fa5dd449314f81461bb844601c84920b28579117c45e14f81461bb857a01b82ca124850260390ba1d390fa5dd9835140c4f6875859e5e49e2602d9831124c4927eb850115ec53e05186ee5f597be1d380725fa8d1a1189086802857a02d97e5117c45e1d197d5117c53e051806e11782ca01b853e05186ee1ae8cba14086b30c090c1186c7465ce457b802a07614084f68758cba16886b21ae876a0b2978e45697c1117d1020c0d03a390413f807818d02dc5ae8d2407b01e97f602d808e04f874693040b701e97f604f874602d858e54440b701e97f604f858e625807a5fd813e1d18b5e2d39ffe279a0a6933989e5f1972a01e97f604f87467ff988e26b80b661d84ea2b18ae256e413f04f807a4f197f505be09e47e413f02d9876620976e155816e01e97f604f81a3119845504fcac62b4813e0c998825db97c60f3816e01e97f62b1875662781a2623a13a37d9fe9068cae2534413f02d9876620976e155816e1bb807a5fd8b662d3836e06897c601b83ce1ca987e0c0904a40da12e5e6839201b80b661d807a5fd84362b28ad2030805e04f8e41068c16e01e87525fd416f3008bfe2b38ad205b884a213878a1b8416f0688ad201e97f62b1a5965db98822b38ad21b9987e05b988a1f497c60f386f652b416f2b38ad21b9987e62080b661d807a5fd816e068976e1e69842117808e028972a5f184d20f386f651e445f01ea4c25fd416f05b976e068c07a87997f505bc07a5fd816e5ca808e930416f05c8ace2b486e661f988202d807a5fd81a2610816e11780a298a92f1117c0b661d988215581725f183ce525947a98a84ea009a3da62541a36208ace2b486e661f816e02d987613481a262580ea01e97f62d78b4e81b988e27989ae55f41a301e97f62b18d2a0688f02935988e560a0a262741a301ea06e5fd4197268a01502dc07a5fd857e02d416f01e97f61bd86fa5f1a4d262740b701e97f6821989e02d807a4bc97f502dc07a5fd8c022ff8ac65f19fea6238ae202d989634aa412544857a5db872a620987e21383ce7d394c221a94a102dd7c601e97f67fa988e2b880b62d98b4e0e48b5e2d380b635d89e65ca988e26b8ac60dc946102dc07a5fda2b201e857e5fd407b01e97c68d780b501ed01a6258d1202d845e1118c022b28ad22d9807a05b989e068979a0fa861a61d8196138826a021a15a421909a81e91da252984210e80ca0179b82706938e26883de8d1988a69e9899186c07a4069896344861a61084ce353a41e856461b117869202d81a25e692fa5fc989a1e6988a17b988a02d92fa626816e627807a4069896344845e14c8c022ff876a1e3987e21482ca1bf8462421a07647591fa1ad87d232e9882186874e6288f7622a494b353a681068c94a623816e627901a62580b62fe8b5e2f88b4e62489da26981a2021976e29283c228594e1068c44611780b606880c204b494b111845e02d816e62781a201e901a6258d1214c8ace2b18ad20248d3a82a9892283894a11886ee1bf870a99a987e620889a1b9494b02d80924069896425903a252843a61084ce508928d252c0b6861a0dd068c2a60a78197829859905bc07a406989634480b611785322b18be22d38716118909640e916a068824a05b829e5db989232483c253a81966238a0e0c3c092963416f068845e14c807a40698963448716118909645a816e623894a269989105bc0b61178c022fe8aca2b4809259a984210e80ca6e0816d068c45e14c807a40698963448716118830e62394e6068966a61060df02d845e14c8aca2b480c282c805e5db813e063566b406989602d809242691da2b18d3225d89a235f54232b198920a1a141068c0b610e9892068826e8ba41a32b28ad202d809210e80ca017813e117853240698963448462425903a2b1818e5db81a282a8cc650854e702d80922b18a0e963542302d80ca))) (q (q (ReplayFast.packedGroup 6 0x5d7856a2b19fea5288ae25d1442f33181e211a80790c2c1e201e830a10b8cc635797e213a971a11ac08e15a847910bc1e201e830a10f8ace2b2842e5c684ea5f88d2a36d8d0110bc43e2b28ad202380ca0178d369b9430b10f8ace2b297be13897e2357819736d879502cc1e201e80b206597be0c284c613797c25c68d6618a98450c2c1e201e80b213d81965ef85520c2978e1bb8452424908a25e90e219197c210c846a1f3889282d97d50c2c0b206597be15484f6078807a1bb987a4a486421f388925f097d6131842d065c0b2078807a06586420c2843e61e9292224a0be0f086b6613430b06583ce02c81e201e843e61e929282f84f614c87ce190830a1add482140c4c6140430b1bb830a5fb842f114842e424430b1908731065c0b2078807a065885615583ce1ad86ba0c297925e584de359862a61197150c2c0b213d81e201ea12e40c9fe610fa0be1b9830a35987335fb84e261846e71bb87660c097ee1e3a1291aec6b615580b213d81e201e86ee1aea12e40c90367f9897a2d197ee11a87ce22046bb1bb97925e5845211a90921f3897a22046b7078807a02c84f610f86b613194811adc5565e4a12e40ca06682f982a119c4d6252419702c84f6078807a06584661ad857260346b714c86ee131845242290e219185725e8464716da011119c19602c81e201e8572119446b359862a9a49dd1119c43e6138d6618a830a1d9878e12d419702c81e201e819610c97ee154845510ccd6618aa69286c419702c84f6078807a10f819613184d610c419710f81968ff843382f9829065c6ee35381961c9874e10ca4025e444331248d4e9a090a2422a002742980660d82ca5dd86e61f3981618ca2a5065d80e5e8855211490469a040b3078807a370843e1ae872a1d5874611a863269e864663799165f5990e61384320b2806e1358d4e02c97a205085b602fa68242892de44e40b301b843e37086ba6438aca2b18ad2057987a4a484661f3805e5dd80b20309102186916a409827aa0880fe0659905191c46a078807a15586461cc86b610f8dc21ae97e235384d65e38256815473315586321d5843e37086ba2b183ce1ad873215a949252885b62b89fea5ea47335ee993e16d84d651d464711a9a7a078807a18c87561ca97c219186b715a9879191c3ce15586461f3806e61a984a5e5977684b903a440464715aa2a511ac7461d5872a078807a10f8dc21ae86ee3008bfe2d88b66211929211a87b61cc85561ad98565f0984a5e5806e0f387d2191a12d1adc5562ff8c0221186b61eb97ce15a87d21db95e11add7a664986b6135a50e25247af0f387ae5e787d21db94b51ebc5b20f3806e155a12e40d903a25e90ea220a0121f484d663b473363799165f5990e63f97a21cc984d11acdc210f8ace2b28d6618a8d0211aa2a51ccc2ca1b9c76e135894a801a6e91aecace2b28d5634a8d011add8fe5f68afe5e9467b154855660343038888462346993d078c1e21c9830113dc07201b97bd117cac62d78b4e11744933448d0a60d445f963a4da02489e90c0c4f6078c45e078853e05184ee19881722b38aca5f3830263798ea0a2a68a40e90ea36a8456166846a10d8d0282f8d6663b984a16884d619f430301b853e051830219e445f078853e051845e63d84925f346b301b86b1117c72a14f814611797be60c849301b8491117c66205c84ee11786ee07886ba1c9859a14f8ac61cc86b61b984c613884de613986a61897260f389d65288ae261646e714f95511aec53e05198f6612980602d84c6902445f1ad845e078853e05186ee01b86ba1ca87321c99912603991602d8d1a8ec46bb14f814663d98de02d90ba7f9867b1bb87461d3980619e98f91adc1e214f81461bb97ce5f980b61ca873242e97be5fa9fe68e5467b3468461117c1e214f81461ae8d5e11797ce5f997e216b80b680290de19e84e21ca97bd117c53e05186ee01b92160f386b61f386e602d845e43098e640ea12e5e7879a18ea38d1b9cace2b487ad1adc85613b86ee3008bfe1ad922a21386c216785ae16aa38e5ed46bb300885607884ee1bb8bfe1ae86e61f3884e1b0922a16785ae16a84c203597b51ebd8f61eb992d1b9c3ce1bb921601b853e051845e63d98e602d90c240ea68a84b827a5e7973618e98451aec85607897ce13dc4ee19881721caa751117cace2b4878e1ba41e307887de30088562ff84ee1a8884e1ad853e05186ee13d97c2117859e16b85aa5f99e265e346b714f81461bb83ce51f922a19ba68a191d14622044f71bb853e07887de05185a2117c4f642f842f25ea0b5078c53e05186ee11787ea078807210b97d65f6874e5fa8d1a1189086422a00a43880b65f99a7a5f084c6168a07d10bc1e201c853e051842e1bb82ca19180b642e90c27f990fa114846213884c632a8cae34686b6405876a02c86e61d386b91b9d84e8f6990d1aed93e8f69869191c1e21ae807214f81461bb86e601c853e05184e213198623c0864661a46bb0788072) (ReplayFast.packedGroup 6 0x5a147ef1da87c91f7d24a0ca47af0bf82ee514477300aa101100e3321058402509476f0d2895250c473311486be3d0964621e8f2a22a8bea3f9a6425a9841a107840651095261cc8bc21f0a84a32195929f99672585848a76247333ca8f423038bfe31d88aa54993ee51091b6254834a7f28bc259c95925a48fb22439d9a12296151afd4b21148f4252f88621af941e4b092ba3ca88aa3ce8f3e2ff8bea31d8ed22f094821cc876e1ab8c821f094ba1a99ece1dc8fce1dd8cc63b18796731a27e928479713384e27599e4e18280191ddcd027b58d3e75984ce731477352e94823d094be3ed8e2238c89ba52a47331af941e52c84523d094be3ca88aa3038fb21db87c21cc476f3d08f3a1f086dd1ccd4ba7b29fca51c46e7930a7511afcbea990836e3038c1a46d87c90bec2fa53445cf46d8c19114c4523ca94d9114c6e61db834a30384521af8f2a3d096aa21788aa1db87323ce8f3e3c6907a1b7968a1a99ed21dc88b62438842173962d1dcc76e13d86e51dbc6e63ca8bea1db970268d8f2a1db8fea5c0476f3ca8747101953d1b9c6e63ca94591ccc6e63ed8f2a303945a1cc9fca54f47333ca873210197011ccc6e63eb8f2a2fa9a3651646e71068f2a9fb97011afcf2a59846bb1f08c191adc00e249467b6a28455186c0be35385b678b45cf0c2a7d10b2c2ca76345c3446839115cd15a76645030fb8c1913dcc0e7f2449381b8d3e9a3446b17385de76444533ec83ed0c2c5ea1749ba68459df90c0d9e21369e750b2c4e671a41e37609e6a13184d61349cda7c1a6be683416f2b4a73903fc8f685340b33c8839e89687f901bc6ee05b806e13d80fe02c845242290e253d40b301b80b25ef816e078807a0b2857260383ce37d98221179486285981d0b2c0fe05b955102cc06e02c97be03f816e078807a0658d5e5fb82ca60383ce3c2983216e94762ff8b623ef983a5238f96557981618b97910b2c57255440ff01b84f605b80b2078807a14c855219e97be60c82ca03f830260740ff0658d5e5fb8ac6275971e09ea2ba02e90a242ba00240980fe268a36e1c9802a1d398062f1a1c660d4303065817224e83022fe8b5e2f88b4e3958d8e3258a7e6088a4a57295c22a795b10b2c1e201e806e02c855219e853205b81722fe8be20b2846a292830911ac55201b81e201e80b205b85320b2981e5ef8ac634b98362b88de65718182522430b36d8b622d38e024548f7a3c542cb36d983210f8c022ff8bfa2b38aca2d78b622d98d323408d728c98a8e5e485c60c284a61888fd260583fa0b2958a57388da53f430b8c997920b2956501bc7460c2816e02c81e201e806e15a955101bcb5e2d885321559fea5f5990e34d846a641806e11e8d72023a3265ce97a209e86bd0c2cd2a05b81e201e843e05c8bfa2b38aca2f88db615a9be298295527fa847a1558a4a00a8e022f188965ce990664289aa28595b105bc1e201e830a10b816d118c572115416f078807a05b850236281950c2c55614c816e13484c6078807a2b1830a13d97be140971e19e87261d3980660d89d63488db605c8bfa2f8981e0c091663d48a4a380430b8ac861905bc16e0c28462155874661344630c281e201e842f15a84550c2c16e2b197ee15484e213798625c989d6616830a285985d0c2c6ee5fb97c201b8d1e118909645a894e3c0986905bc1e201e816e357819710f8ace2b281950c0ca1660842cb294982105bc16e10b830a02c81e201e86ee191830214c855219ca32660c982a5e487261d3980660d84920b28e6a170a6ea440910646a901e1ae981e34c86b5170ce6a2d78bfa2a397925c398320328c022ff8b622d9876a5fc84be1888cc63f498160fe85c25dd910244191aa40786b660786bb2b88e911adcac6024897696389a22838aba60845c31dc87762af8ac622f87ee1fc88c255295462b68ade2968a5e2f6430310b864605b830a01b81e201e85c20c087be9d197f25e4859e1b9430301b86ee13887261d398ee0c0993e0b29086425a07640ea6ea84b876a9d197b1170c3c20c2416f10b830a02c81e201e86ee19e85c23318d5e1ad83ce191806e2ff8b6205ba7465fc859e1888fd21ae97921b9c256824a12d1aecb669d18c025fc86220fe8ace2b484e25ec992684b86e640c97567f980921188d1e64d46b760384e2643416f1da86b61e3879a601816e60546b71da84e21e3879a63b992605bc7d205b464719184e21379751191d71e13a9829170c42e0c280b2191984612d86b60f385c21e686b9170c73217098311ccc4de5d685c317094a9191c42e19e8c020c280b2078807a2ff8b622d986261888fd20fe87be12f80ca1ae86461b983ce1adc6b660346472b38ad214286468a846e752694a623694691aed81613797411adc4de5ce464710f8ace2b28512a0b442f078807a10b846b10f8ace2b28db634d8d0110bc30a078807a2b18d5e10b84ea1d5874664f990e15583ce15a9fea5288ae264d442f0c281e201e842e18685560f38756)) (q (ReplayFast.packedGroup 6 0x524cbc2a1287c63f996269f995a222a9391114d6fa58995a21f18f221149659523e02e99b4cbb3b28cb9522cbea3018a49521c40654d547f33c805d51ec866923547721b96f917cc5f253454630c2a41917cd6a25b592da101946217c546b374a6f9518e7f654d45f317c881e54d45f31f185f150ccf1e43345f317c8c265a0962654d965a5bea84e50c96fe98e90d73c788d684f90cf49b902328c8f6117cd68258995367e796fe37f845699b8eca235a72256881ca083848a19996e638285f243590ce434902248092763e18faa2d08bce29c543321e96f9508cf9e87490254f0ca8e0115353382a69d4c3c19e7e352fb10694514b7df7235452db514841a534522f05d86726c1522b3f987be297516795092793d6d3c220b47833c78eca0d088da330926e49c8a324808f5a1e08f61058c0da2d78c1281c8161455d3124d0886e4ae51471b89bc91ebda8a166955113ec4fa66442fb1eb82fa50750f3591966221b94b1160da2273c84e67cc43f308391520fc8e5247e43f3083858243c8b7a2a08c063eb9146302a4260d8915238d8e2e24583f143cc20e3eb91464548e3638b83ea0fd8c0a43c9cd24558e520af45830838fae456858245191fa1a691660d2820e3eb915a160914647e869a45992170d887c947ec2be02182b9475e3920718a8946dd45e985945546ae63a5bd516b56b8fda569515b38b9151160c0320838c7a45682b20af85824598b662de8a822f98c0627da5a5459da4a228515b45683620d287c9456d15238d820e0fa9a4a0fd8c0a24590f2455c03201087c204c51530838a862a28c0a9995147083805e89aa3620814ae72aa8ae544ecf1a8a551373ec84c61328d0944ccbee2135107441913215385526d251338b69e7d441dcee72f85566ab510342b9e7e14d9e1943edbc61c49cbd40de5be9bf502f9109036150902d40dd036738438f0e3a72543ac71679850e33788dee71491f602995d686050c7009803a0704d0b678854266f461b342861942fdc0a14d9bf942bc542153870a6fd50a378585c66e550933cd884d3ebc9363eb508f79b9b0e1529de5412d04a78785566bf504b14f853a6d35047357a56916cc59e8fe85a677d9d621729e91169c5b276985a675045b316885b278a50433dd864d40de44214e9cb140bde0e14d9e71409e49e409a4fa7a050277be853a730501f24c893629f80451b1c6c67fc4d8f38a8d8e3984e930558e91406c15614a50172d4a7c13f4e76a3f1c30e2764ea705782b939bcf361b28ea639b8e813eddc62719853a71a4fb33ec9d2e14d9d493ecc54e1509d253ebc9322a080453e7cf9e8b7854e1559ab13e7db4e73c85527a04f7738d8046387404f013a4153dbcc6293c4f3f8838f3e6d2853e7864f3f155853a6be4f1b012802e0704e9302181c116dc5b674b46d31b487b539ac08e0ab4e3f3e08f6e38f4e4300c80560cc4e3f3a0a035383cee696e4da30889fa9054c0864c7815134fc51e9ae8d3b05983e932ecf2613c88ca9688f9d32ccc527ffa206a0c4caf14d85526bf4cab7309df61519b1d324cdee06f4bdb00aa29d2d1dab2730853e7274aff36286a92b7cd3e8634adb27c93512b2e12219083f52afc00e6114abb012a2d5297ced20c28fc51f9c7e653b4a5b1b28e81279c1d283249d753ea32a52049bb25c8b1525ecbbe28d494f3028bee06a820e29280920ac494b08382b922fd04224a452389f8471102dcd622f842210295390edc52637285220ed8c11056c15a005492b2ee8ed23f9950d249dfa287748bf7359402103939d220c15e08e48432ee87ca1d38f151fdc7c60cc47f334484e67db47ef0838c191e7c546152980d1e5e54e54a47333a68e811c6cba62e046bf1e78b811adc6260ab461f3ce8f3e38fa251173cf3a3cf901289444531a9845113dc026846445322e848a1fd430b3f9a7ee1fb85ce3ca8f4222a86be114873221b830a1f0968613d840654844f72ff8c762f08ed20d28b8298f87c24c38f423ce86de3ca8c0e2fa908e32086ae071958658484927f28f3e3d08bfe31d8fb613d86b61bf861e70d9d8e0e184ca68646b773a9c6a17a85d26e2a116722461f1bf84e61339bea0e199a913ddece1e59cc50c2c7ee1738bc23b48f2a3d088aa1af84521cc886e3ce8f3e3c68bfe31d876a1a986de187999e0d284f622d8fb624395767b486b644c9d66442830a4bd8c821ab95623a19ece13387191ddcd4e3449e2d187c6be114873221b8f423ce876a1b78f2a22a87ee1a998e2636a7ee173839e30f8c063c6877610188be7b295763ed91367b4861e474a6aa0728a5a2a196e91ddcf423ce86de2f08ed23cf8f2a2ff8bea31d92d64b68c821ab94fa7b38776388a6f61e59cc6124e4d212442cb0b299a91fbc5ce2f08f2a3d088aa1af84521cc886e3cf8c0e2ff8bea31da642597a65648d834a46d9fca2548ffe5908fb23ed890e14b957a5a4960a9d7848a36845cf1fb8c0e9fb87f2173943d1fce7ee1fb86be3038c1a10691b6) (ReplayFast.packedGroup 6 0x3e157d30bc9c3d2cbc6a60db84564919702597953a5c18c3e3c782ee31989c65bd8df65b6985a7fb98565a183623b6a5ae2079d1a58a96a622a96ea232839e27ca30a2cb926e1a681ca47291fa0fa83225f4585b37d96da59797025c18f1e5b1841650098565a1836296b881e3ff962a5a988ca5d496ea083970d615c8025a9984f4f2962a235a13e5c6d272480a64e56954af25f898252b96e9574c8ca5d446a71a9957737c8455386ce1a74651b3529831681250033828a9a07495d11c7c8024f946a761386a61c79001442cf2227b500359794565c196a62008c471f096852edc9020d2900291a8eed1c7d84e1a9953a9fd94551a9c6a61c788aa1f0945a50e849e514832a0bea2263be9c3d1c7d8561a9d87e6168bb661a86a61c7849e31188b66174c473c78c3e319834a4429642591965a84f839e2b0926e472a5222fb8c460fa965208ba511442d10a59c971a5a0510b84f880249b96a228c8c2f3a2856d1c7d6aa62096611a9d6665c2968e5ab86a646c96fe30b925a442871d46cd68e59996ae93d934e4d2834a310a46a17c88b655d912a493a21646c96e1620c8025a2456f30f856d61fd87e9e8951e54f9542127953686d8b8a44b952961fd45a50e945e127945286d8b8a44b9445613d84e49198771f094555c6e1b630b8b265c6924d615c7c22079425613d84e5c0962a5a198565c1586b54895265508802547585f8e79fc9616d44250e943e200945d615ceca30f88d63c790ce825584f468945a50e943650f945e30f8eca235a09649b8a3215b8e8a1279451612c9b679c58431319cf13bac3622428eea8ee45737cd85726ee58376789e7226a9e6d60ade661bf9cc1608c0460838fad093d9e20939b9d03fc3ae03f581f8b9a565605c1be313a2995fddfba0c58e8d5fbcc3230e96d55e5e52e0af528308482b50c1ca964a0407f01f830553bd01e7564e6f24ca02d334c89639b405b2d9805924cc93233447371cd97951fccf4253b406701987f1296cf4629647333b387314c7c29e4c757e715fa0855f8cc3275a57db3449d09259cbaa25957c73888e1638b804634050778528e16388a69601186a9345ca0e41d4c833f98c810c1cd160c1433b2a483395f0c43a9f557bb177a37d5edc0ea7f657b310fa749271cb8e27157930039041386cb763b88e19572c5de1fe53c382e975d3bbc35224085f138ed20e1704cf731c8eee97347fb27c9791170c34a3ff85c1121ceca3c9911644a8d061e187fa1218fa9334ccd233d95c929ccbd229c4b3b4d98b3924dc93224d93c1187c61e38e50e33ab8b1237390e15eacfe64048c815d0d7428dc57a785e9c51121c48613ba5d15e8c20e69291fa89a50133f98ed23ad8ebe3a7901251849bb1f18bc21b7a6b29b2909e333812298489b95e7c30a98b579b3ab8ba63b4a14a3f784995e5c7fe4274eb72e98eb63648f15551c50a55157932a4a08d5e3cd9e57849670c789655ddc62a391576f3829985562c3ae31e95895d7c3ae23da73e03f575b38ba419562ceda56257430c5831e08849fb3b591f67ec89f93d2d9ae3d29fb247da5cd05aceda2e98ac605a413b0ef813951fceae5d08b0a51f43f390e83f104ec3ae2b18c7a3cd813a2239c515d4ce0aa02a30951fcb1271480a63148ac604e87b6015872e96a47b72c48eae3148ac631e83ae81790e11cbc34a3ff8c7a0eb8f365618952304947e282413b3cd83ae225a42604e416b00687b504ecc7a31483ae2b18f363048b1271480a62e988960c6a182817a56247d813a017816a1cb90915d1cd8a398574331e83ae3cda7995cec30a0ee87c95cdcd9e949572b10e843e19257272e28a927f1571b341a0955c5c0468934c63318a1655c3e42e0fc566b36795d62dd95e3048a769573ced63b3a0f1572cf7624da1be01155c72608a9293a51a33fea351040cd8246881014a1ce0a4a1549f367949d570df2273884ce7624e1f36795d63988ece3788e1d56ecb5a2df8f1556ccd9e2ee949d562d8ca0588b81561c20e9c846cb3cd8ece1b28731560d3ca306557f2e0800e9c2555f08b94a1554c902826497b0488f0a25e554b38b9fbd551e56e924550f0a9a23953fc52600a8479220c0c222054fb57f86e12f2c90e2f2a0220118da12f2c90e2f2822e2df83f553dd04a7a050ff6e790fe7774fcb3f38fca2dfa6e153bc8fe0eb885106dc08670681b534eddd24a48d3953ac7c20118bc23f98ed231d8d9e3c086ae3208ace1b694e700f8346836522b242922945dd176851471f0bf8e8a1c754c330083e952dcbba3c554af0839fd1529e17e089805d039c1fe03954a30d2a781526d4865bd54971319ce1524e51a0af548f2628e4551dcaae0024b2f31989f2382a30a49b8b2e49d53373b2a8113b7cbe63018f8d173c5ce3b752fb99ca14532ed91e2e0445311487c24be45f380882220fd445317c94864be96d6525839e5a08dee51d84521f384564cd962632e94925bf53374cd9332523445398ea84a114549737d96d5))))) (q (q (q (ReplayFast.packedGroup 5 0x84f9685089d246709856e14c848206f92465b6818259794561a98af25bd82262288b26933a645089c34a500818214c9a429fd881e69288b658a968619a8eca40096ea08995a61a784b22d2c48a6ad4af32bc9246515834a50084825b6933e4ce86a615b85322ea8c5232c8b260eb9fca0faa46a9fd881e22d962a5a18eca40096ea52983162c44b2714c81be5b6818259788a25e54af315b853212081be49194025b681821a9970222c8f1e6d3a71a4988e5e4639b066cf929e19a8aae5ba962a7dd96c5120cdee12049b322d962a07296ea199848a38285f36808fa5120d24659794561a9970217c953a12096f630b924e341974a311448349185f215b853222c965e51586a62598af22588482580896614c8962120953a5c0965e26ca66258a88de1f0892298195a526cc96614c8962120933a12396c65978c665ba89821f08f0a5a195a60d08eca5d2844a49c980a7389ce626c8b492bcd24670985f31a992465c08f1e30f965e4cf933a515834a3d296f60bfa1b630b8e8a2c98b8a49392625b18d0668fa0963e68af222d8e0624ea16a5ba8e0a58a8d9e278811e17c4f4b49194560d28c7a15b853222c965e4cf933a1a98ac62ea8c4e5d4848e25887c256985225a1844a2009cf25a98f0a3be8ef29fd83ae3d29a4a42d8b8299e962a5ba8a7a0e1976d5d4d24651589662ea834a15b853222c965e500817625884825d497974439a955d4cc7a605a1769de560373c910f11295a5206c81a9c6506f05d81824fd4c3373a9b461519e151a9d10e5c1456f1a983fe15b4b2f14386568fa864915bc56e1a984565158df22cb468f1a3a24e5e54b2f5c1965e5c08b2e3114a131a681ae0ae456f17986a615b943a59896662848f1e30f90ce5d24a131f0964115bcc321f097520e68c6a5168c3e3c78ffa49294520be8ac286d8e8a2e2856e511924e4989602473906e68f944a0f48a122bc57531f0945d30cd10e3fea35230c510f468945d30cd45a50f8b2f30f87811a9cb2e1a985e659746a71158b2e1a9836e179953a5c198561f2836261796f63b68dfe5b6881e5a997525ba8c325b18bba4434c330838c320bba1de47090721a698595d4cf260e78eda30c8ac231891ae66c8e8696b975258a585f0db87ca0d897064cf8c523b68ba63ab947e89d96a60e9955258a8dfe5b6975287896e95d4c8ca3c9975257596c5616c39e0bba52a0f458571a98b2e1799fe103cc0f24eb80fa4fc40f303c80ee5654f8749c9202) (ReplayFast.packedGroup 3 0x28acba614c9ffe3158b165b68ade88a46a71349c7d157c1860db856e14c88a21a9855e26cc81e30646a783f8185157c53217988b1120ccce9ee4227235a13d061d2461a9856e515965e12096da089855e54e839a06196f60bfa29241790660908d0620aa1de5b181221f096860d088da3b283e23e981ca3819fbe5ba81de6fb9629061d6da0e681865c08b120b9a292417906a341918a3119c5224e818230e8a2a330455f59795a61f096863b288025a99a429fd958626ca721061c18230e8f1e9c6924e4978d06432818654e87823114187569844a157866658a818696b88b6)) (q (ReplayFast.packedGroup 2 0x15b855e3fe836e14c97025c18c3e3c789c65bd9fee28a87723068322452a4ce2bc43231dc9fee4cf933a14c89629898af205c80960c8a08282e88b60fa81ca082820e0a7962a5ba97368c28e0a5b1926e49d94ae181919e29c83d12bcc53239782ba6a28adf0828dbd28aca2a4439bcd) (ReplayFast.packedGroup 1 0x1dc832215781860db965e492832a5f496591dcc56e061836e15783220bbc2ee70f87de0bb9c3e14c95a611292f273c43233fe965e06182ee))) (ReplayFast.packedGroup 0 0xbbc56e1578772061836e0bb47733fc8323)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,23523794952),(3,8142874722520726),(5,14041897835146),(6,15284770004135),(7,276136600306751655651071498),(8,159786306414064146735172612),(17,105667),(19,27425588877),(20,25546276491),(22,30928359063),(25,20080191621641),(26,22279223282185),(27,14524141822477),(30,55399466),(31,2237906735346757653),(43,15146926027397),(44,302676207383063020954211357),(45,10492577332614666),(51,15833180768905),(57,3572702457211719815),(60,26881307145),(63,1792709036090150429828),(64,3699312246661129),(65,4088545417140809),(74,7047339143139972),(77,26883465353),(78,17414665104031),(79,5388982192421737476),(84,6062658566560393),(86,2309849960703174191757),(88,2309849959943228694671),(90,4006703821669096598),(91,28368791731),(97,4581999217378081304),(98,923708835992394799626),(100,5857356555278881796),(101,31333131947),(104,24336730668),(109,14045654620809),(111,27425579149),(113,52260007),(120,1755833739226090338345),(121,5316995104567464966),(126,3735817411837107844),(129,27836097159),(135,3735818307338051204),(136,3500961729889246852),(137,13449243309403695),(138,27836898958),(140,46487183),(143,14179607584911),(144,211743),(147,1737169482601117786637),(177,153381),(178,2143214871364120891942),(184,12252775786643),(187,4581999217378093597),(190,28494031381),(192,2143215221273492738599),(193,2310319823034555981),(194,66975412),(195,28507736713),(200,4584536069885687837),(202,28501422229),(205,605636479971047367548990),(206,2201632750865519133),(211,4439367835569164935),(217,6838365632402564),(222,12528190827145),(227,2273100658112838574729),(232,576997368096435623181838),(237,2310066204542032763051),(238,17626477194911),(239,17414667204255),(248,10066995192540174),(250,21381065870),(251,25543128214),(252,7296795679728785),(253,25543126158),(254,13078081645710),(256,21246320669),(258,30106267792),(265,20075359784997),(266,1913118077396995599),(267,44911148),(268,32123213479),(275,66942647),(276,14581570246685),(277,88108),(278,34279888073),(279,31193929925),(280,49632812),(281,20217631886863),(282,4294052922707957263),(284,24204364420),(285,30648916133),(286,30646815364),(287,30648912516),(288,33886673068),(289,511695605839509748597001040918),(291,7508385767961233),(292,8883330576640165),(293,10351220965264902),(294,17625267691224),(295,115413),(296,576366584977766626628279428),(300,24473325190),(301,30917876903),(302,30915776134),(303,30917873286),(304,15829952974470),(317,24199113351),(318,1736990112678251876900),(319,5378642594998538279),(320,15418704605334),(321,32530856627),(327,12805221734026),(328,7755433902168229),(329,16103756617354),(330,16105367230090),(331,16105367754378),(343,4582319454444091421),(348,2364576360721198107662),(350,1164148172610763511306),(352,2365369207839256508457),(361,4618382753749033519),(364,2365387293848840503343),(365,1737062235410834150415),(368,1995748864086720455825),(371,9024753373904034),(377,129761),(380,605636407629567254875150),(385,213789),(390,4123793666625039),(391,4620673727438872226),(400,62738063),(401,8177296181584425),(407,4580203647379197477),(413,1727063133527556),(414,6626779710703756),(417,20278834384912),(419,1792492792938486112900),(425,2364179410627099641865),(426,8918513877615778),(427,17556008436898),(428,10523500420012554),(429,3176703176267339912),(430,58814110),(431,4439367835580989111),(433,8809175004834451),(434,34020882101),(436,4440104917056171155),(438,12806297577106),(439,16655125670067),(440,16654588274322),(441,6627055125469316),(442,16655125669522),(454,8670639901215894),(455,1681252296427868273168),(459,313731750881862328265608864388),(460,34022745778),(461,13150835009173),(462,32932980379),(463,22181617672),(465,17338547094045),(466,28369562249),(471,2310247731867973165),(472,7755433906367141),(475,1792258112626897789572),(476,4638649634158311453),(477,3697525544208902),(478,21311373730854),(479,4403900197238269999),(480,2310320026766043679),(484,1533938089839831048),(485,26885014088),(487,7436843795895821),(491,6626779440683048),(493,8916309474362527),(501,12806296000167),(503,17622432297109),(504,3810949247288091113011),(505,8949360850665000),(507,15420985778831),(508,17548612031647),(509,14589103514756),(510,22962928652814),(512,4512334934207005),(518,13484427412265501),(519,49114783),(521,15413601652752),(522,215893),(523,4006951489216804523),(527,13081982624938),(528,4620357343907245208),(544,7259960828305033),(545,850138490570293909512),(546,39861777),(547,8811376985606810),(553,31195239107),(559,17557476443298),(561,8948804627494431),(568,20426534929),(569,1876493624525727752),(570,4294054382359633578),(572,34423819992),(574,17556546614959),(585,19596479599124),(586,66971849),(588,26218415263),(589,62490254),(593,11406618723912196),(594,14248595759756),(595,7297273896444549),(596,10947106513543),(599,12875151531693),(601,28642194053),(602,15696548434117),(603,14595962014340),(604,15695473642116),(605,15696547383940),(606,17688741360273),(615,15833181032070),(620,30113885848),(622,3843623706738107012),(624,11547633910583816),(628,938475786163997199),(629,58801192),(632,31191304328),(633,605636478632801317969425),(635,2310249451334429213),(638,598288106006883776978568346),(639,27831131807),(640,61710022),(642,16108059989642),(644,27560059534),(648,22825623914508),(651,12942929381004),(652,213885),(653,15971963998856),(655,55675533),(661,7516304312079519258),(662,16937804199605),(663,34426682548),(664,11759152459977801),(665,11757088458443790),(666,3529349439522477219342),(667,11759150178274318),(670,32130567823),(671,31998186694),(672,27836124302),(673,31998186638),(674,31998184590),(675,16383071587470),(680,7895482428858897),(686,27419025549),(687,4006810747964042377),(690,8985096188935830),(693,8811376985584781),(694,2996179809112596),(695,6063484408503946),(697,4088064380277260),(698,11969020535539732),(699,3091922545385173437460),(703,8918513878402210),(706,32805067465),(707,2310249452542388765),(708,66431636),(709,16796599290004),(710,8600133716494996),(714,21314999447078),(715,1755725512029786150534),(717,34291940527),(718,34291933858),(721,2364359768204564781604),(722,1626308798237133001228),(749,3843905249899789977),(753,25009673866),(754,17546997218948),(758,28501420683),(774,58801304),(780,2198555244323287889965),(789,28642216084),(792,7444245411029359130),(795,114357),(800,8988811476952226),(802,12393708111573072),(803,34418831565),(804,34002247821),(805,34418833624),(806,67224284),(807,67224265),(808,4584539095698788368),(810,2364359768204564783149),(811,4617676999601969701),(813,34422231728),(814,1211198775945620654456892),(815,576527182422131912791110798),(820,8918370117568660),(829,8142461599575702),(833,211839),(834,1737170467761924885000),(837,3825672997741826620),(841,16039071025805),(846,8421870150696598),(847,6556273527832214),(852,17548748608671),(854,4457805617201508002),(863,24753123380773),(864,48345944104),(865,213845),(867,17623243120815),(872,3501490389229839492),(876,27702433418),(878,8989426995250329),(879,23399061130),(882,27291900075),(894,8918307172866722),(899,162575564116793014215271353963561),(900,12885122159762475),(902,1088251064248307531203734),(903,2365749483083210514082),(905,60661450),(910,1995749427243638925457),(911,4566314010000319650),(912,28501427861),(922,6203807700162693),(923,12047693460113),(928,17212950832818),(931,7085755747341444),(932,14041903602313),(933,4293877703509626510),(937,12117617219723),(941,34424343253),(951,17626207196860),(953,9024756726193319),(954,8985027473132703),(955,3501244098625221252),(966,27425580685),(972,8918925657080994),(975,4402140015747983405),(982,2051559162755627710123),(983,6849983638758520891),(987,14680278366460442),(989,16662251265698),(993,13484349277884950),(994,31319215759),(999,4618312797056466989),(1000,13449243308645438),(1001,13449243307596862),(1002,13449173917031486),(1003,99982),(1004,3392911073873251365),(1005,1737170469839078444068),(1006,17556672713919),(1007,17626477227246),(1008,174903),(1009,4186954874533285001),(1010,9024754715016846),(1011,17626476174526),(1012,8177646239322822),(1019,66962121),(1023,21380014731),(1024,1182883606523211701777),(1025,20493313791503),(1026,832476018731502141739542),(1027,24753937369128),(1028,17556405847202),(1029,34423820487),(1030,16105367230093),(1031,122051),(1032,14680696063309884),(1033,4618312797868064813),(1034,32931145362),(1035,6626779440652333),(1037,1211282345727947841299618),(1038,207629),(1039,207631),(1040,2236170012927875173538),(1041,31320526479),(1042,4618312381515194925),(1043,25010984615),(1045,6697975105284778),(1046,215833),(1048,8636282440346274),(1051,14038112418317),(1052,221981),(1053,34291968674),(1054,17626474049183),(1055,2143214869714853450252),(1056,221983),(1058,201509),(1059,1811173830293925683245),(1060,8914590545564826),(1063,12806297577109),(1064,2198555242800705986090),(1065,220001),(1066,16797136956100),(1067,3176525659607685669),(1068,16797136956052),(1069,16796599294612),(1071,1737170468588169218580),(1073,27425577607),(1075,13484427412289596),(1076,217903),(1077,2310320026767355439),(1078,221999),(1080,34013021346),(1082,2253715536025596480021),(1084,17342319852084),(1085,17556546614943),(1086,2253679091545940451364),(1087,2198555455842092605487),(1088,1153994592288789119654437),(1089,4402140014942677037),(1090,2310247114462751261),(1092,222005),(1093,211767),(1094,3500503712831706249),(1095,2870760691398346570766),(1096,11839114384521),(1097,32805062804),(1098,211771),(1099,115401),(1100,8811305308611754),(1101,1737170469835320349221),(1102,7473129860442765),(1103,34289608370),(1104,7473128781458061),(1105,1154492870975979347059765),(1107,4511425704497862283),(1108,31998164625),(1109,33871709757),(1110,34279866001),(1111,10386271933336068),(1112,203589),(1113,13484423646322249),(1114,17484845742632),(1115,2678969353654309),(1117,4620674419475448994),(1118,215881),(1120,213837),(1122,217933),(1124,211791),(1126,34013018274),(1127,217935),(1128,115353),(1130,8954177939112532),(1132,71531252252367396711527904982933124),(1133,8954177923383832),(1135,4402949244878872597),(1137,4294123994113195665),(1138,7516303143849202714),(1139,7444245549811274778),(1140,7732475925962986522),(1141,14249405009550),(1142,208745),(1143,11980319313541),(1144,10488935200871949),(1148,181071),(1149,17005177570466),(1150,23660403845),(1151,181017),(1152,215863),(1155,23932512403),(1156,8174891275718697),(1157,24200949911),(1159,4512334934207001),(1160,1792762621681473227908),(1162,66940575),(1163,1737169407007678282257),(1164,4620283948412502069),(1165,15417359755293),(1166,1803166914215944196),(1167,17557478012049),(1168,8531072656442530),(1169,225),(1170,67224277),(1172,9024618089248923),(1173,67226313),(1177,17626476149935),(1178,17281394518724),(1184,7295283176478856),(1185,1182882868063986015758),(1186,66968763),(1188,32126883471),(1192,6697835918612127),(1195,6556135951508111),(1196,8174891275690025),(1201,26881104521),(1202,2254040297070268808252),(1203,7516303143851037722),(1204,15969545427592),(1206,28494053972),(1207,9024748003350687),(1210,17557488501922),(1211,10464724849286),(1212,45173397),(1214,4620674413555701931),(1215,32812922551),(1219,3699788614818142854),(1223,23123008137),(1225,3843905729190507153),(1227,14664816235148),(1229,2310318100881632815),(1233,17488621142625),(1236,7444458922175127054),(1237,23098318353),(1239,3876132708717081),(1240,17626459618958),(1241,130755),(1252,2364575797764532493865),(1257,25144671886),(1264,1182384329753501452801156),(1265,84621),(1266,25144671889),(1283,3681984076846471689),(1288,4618312798404935725),(1291,3680010522196725776),(1292,13484427681511484),(1304,66968756),(1306,16661037286562),(1309,6166621318291976),(1310,2364575938501884533277),(1311,8916309474360977),(1313,14589760940061),(1314,33742489740),(1315,4584082394396855982),(1316,23660402312),(1317,3392482662429250087),(1318,15421658408989),(1319,29045396164),(1320,12874072011406),(1325,17625267687625),(1328,28361698446),(1337,1163827537165161588667027),(1338,2356165330837481538713),(1339,8388127270444164),(1340,48846477),(1341,2364576152505227966509),(1342,4366182001142480526),(1343,8248834508543653),(1344,29968112265),(1345,8178122433841193),(1346,26268053304887),(1347,6697905037320841),(1348,31320004773),(1361,2199312554334330379949),(1362,34279887502),(1364,24607800986),(1365,566865534806481813436712090),(1366,34274623126),(1367,14250076356249),(1373,129580),(1375,4439367835574685334),(1376,15418307457169),(1377,14250072158865),(1378,605503826471521633563389072),(1379,31318429318),(1388,54366916),(1389,4042487292412334120),(1390,34423820439),(1391,34150087711),(1392,4185966545618368553),(1393,2996110820124686),(1394,6020720006661430827),(1395,33202723490),(1396,1182883747260702946863),(1397,34021697737),(1398,8989020060222626),(1399,14592728181383),(1400,15969948349073),(1401,25145982616),(1402,2584654957020113546248),(1403,4439684908055106198),(1404,25550470806),(1405,12599194104974),(1406,28628559496),(1407,25543124622),(1409,4511425704493668523),(1411,7189451020506249),(1423,2346778138157082770975),(1434,17418829509265),(1444,4006810749037784198),(1453,8952248670680672),(1475,3735324625006304394),(1477,3717134510257938052),(1478,6907404668752387609),(1480,8178122433302569),(1481,2996110820121608),(1482,13080368858766),(1484,11496591528580),(1485,28642218632),(1486,17626458832536),(1488,1968079487948692468373),(1489,34422247088),(1490,13449243309403679),(1491,213819),(1493,1144918902468562336425092),(1494,66974927),(1495,2309344394049402512516),(1498,7859057902819373),(1501,4584082397619377831),(1503,4023835158358808101),(1507,27029746321),(1508,153672239097225821973364169327766),(1510,66976469),(1511,66939055),(1512,3735819133855022737),(1513,34013024388),(1514,8986886928950434),(1516,6837817086647940),(1517,8174203790447113),(1518,12885122160547343),(1520,13081173905055),(1521,17556010027170),(1526,20080192932365),(1528,23376048437785),(1529,64316069),(1531,28507683357),(1532,24473325193),(1533,1007721549206760875955332),(1534,7859057904404525),(1543,1007656318752479142023302),(1544,51199633),(1546,2364396008106186006549),(1547,4023837646242478121),(1549,3537448882711853104),(1552,2364575727395786740263),(1553,30915776137),(1554,3392906594628952073),(1555,542483318852404481510895129),(1556,4023837646518253609),(1565,30112792600),(1566,32123213455),(1586,25146769038),(1589,4619545076330201133),(1622,6202088480580111),(1627,3175539957498389006),(1629,16796194517652),(1631,64309897),(1637,18274600968),(1638,4439367835568378503),(1641,17416687291012),(1643,8811239547181722),(1644,23380213643801),(1649,4294123993434185224),(1651,3536812811076276778),(1653,59087561),(1661,25415997589),(1676,6556824359491749),(1677,34418833561),(1678,4185192348241666089),(1679,219989),(1680,25550470809),(1681,1755617073034107052073),(1682,25140472974),(1687,16378903742094),(1698,6626779440683053),(1700,3392981442373903405),(1718,4620283259329224757),(1740,2365585027127288547852),(1749,2364612322456078679085),(1760,3500891359399975558),(1766,4186037186293948975),(1775,2292126543291641391),(1778,8597929985124405),(1798,26881365641),(1801,58801296),(1802,4618312934497517621),(1803,2254040225876890908720),(1804,2697410179573636691988),(1806,7895062595805773),(1812,66431684),(1819,1755436854615883403814),(1825,13764335571590),(1844,8949980403936398),(1856,3392910658075916333),(1875,16654588274325),(1896,34291932831),(1904,32928516757),(1906,66431509),(1928,13449243305475127),(1938,4510227164203403930),(1955,15420865159720),(1973,4439649723683007655),(1974,4617889892538796553),(1979,1737169478684107628063),(1983,27829019272),(1986,12252776573075),(2011,10280714513697284),(2012,9024747865200287),(2013,27835850399),(2014,17271987721866),(2015,4439367835577029255),(2016,13839371951271),(2017,4620673727438085794),(2018,25010198159),(2020,2254039801739206746124),(2021,27836912270),(2022,595841864647958121852769412),(2023,34291938975),(2024,174877),(2025,30915776143),(2028,8847113526539938),(2029,1088250721305268557792410),(2030,13833995626641),(2031,31998186126),(2032,115420),(2034,25543128217),(2035,16040145817797),(2039,15695473642133),(2041,203557),(2042,51730597),(2043,30104690784),(2045,17626478013678),(2046,21381067406),(2050,199467),(2051,14041903602308),(2053,28506688165),(2054,27432946341),(2056,49888915),(2057,67224280),(2058,2995182453471332872),(2060,10281058111080964),(2061,17418568696994),(2062,11758256690334734),(2063,201515),(2064,1211263556287815114392738),(2065,47274149),(2066,3970782161138690180),(2067,25414938773),(2068,15487432736409),(2070,47273637),(2071,16178931147930),(2072,32945852592),(2074,15973979624072),(2075,51734693),(2078,199463),(2080,6838846670840452),(2082,8949360850971790),(2089,64333501),(2090,15696548432516),(2091,4439367835568381575),(2092,14521590422153),(2094,6836922120737924),(2096,4510276845343252),(2098,605636478632801317969422),(2099,11761421947805261),(2100,6838640511356036),(2101,32936921749),(2104,27832180383),(2105,115405),(2106,1211263736361292946569378),(2107,3391712454533980680),(2108,16661034392226),(2109,24204364425),(2110,27836125838),(2113,13081841052814),(2114,1182883607762180018735),(2115,11839786261130),(2116,5984022775290934796),(2117,16105367754383),(2119,17626476148383),(2120,34288004767),(2121,15695473642125),(2124,3627906667493790854),(2125,17413460798088),(2126,28507736741),(2127,13449243309407287),(2129,34426713326),(2130,66976494),(2132,3970640873626081412),(2133,12393708110519885),(2135,16864778488452),(2136,4223477350927264418),(2138,31998188233),(2139,17004905992840),(2140,8883328695494835),(2144,27432946308),(2148,2365785584796439774370),(2149,3537442621724332604),(2150,34279888070),(2151,34426681007),(2152,17415606728351),(2153,12185801661065),(2154,3970464950688498842),(2155,16103756617357),(2157,2310320026237037085),(2158,898987000655481112704143),(2160,3500820990655270020),(2162,2001325298223685642),(2163,196407),(2164,45700749),(2166,1755833985655236539530),(2167,23376050819604),(2169,47270541),(2170,30098629160),(2171,17405392000132),(2172,10278584881795109),(2173,23380216818196),(2174,11970669802986004),(2175,33872500795),(2176,28507736725),(2178,24206461151824),(2180,29161229444),(2182,1737350825481400819340),(2183,8914728121099418),(2187,11759150178277902),(2189,8811378326978195),(2190,25550470798),(2191,605636407174237379394619),(2192,25549422222),(2193,185125),(2194,7259957204163206),(2197,3176525669672703001),(2200,16383068421774),(2201,41756302),(2202,3735817413583510660),(2203,3735819338133609604),(2204,15212555105962),(2206,15971561345672),(2208,27417975433),(2209,12393708110518857),(2210,12393708110520397),(2211,4620674419198098594),(2212,5118802502559740948),(2213,14592727393421),(2217,16448965138603),(2218,2364575939335782685221),(2219,10492233734966797),(2220,45173385),(2221,1755833598076016681005),(2222,20218437193225),(2223,3392910653373043239),(2224,28494080651),(2225,6626366312194093),(2226,29979401279),(2227,4185967232828887085),(2228,4185967233640484909),(2232,31326309001),(2233,14657823253125),(2235,12393711870980176),(2236,12393711870976073),(2237,12393708111568457),(2238,34424343256),(2239,26883205769),(2240,16860746704530),(2241,11758256689549838),(2242,6886012574018337839),(2243,8139638313653380),(2244,3697732239499279),(2245,8530729735642279),(2246,10280714513697293),(2247,3908838338076685),(2248,27836108423),(2249,23130361487),(2251,30106210333),(2253,30106263592),(2254,10351839440555526),(2255,17480428375710),(2256,16866927020693),(2259,7259959083209865),(2260,67224217),(2261,32123735686),(2262,8949633572699703),(2265,12803062398519),(2266,21231849501),(2268,24607800974),(2269,14595398087252),(2270,8952247061117486),(2272,8949633556182063),(2273,17623385202855),(2274,34420383911),(2275,24473325199),(2276,32125836455),(2278,33862776929),(2280,15416558115869),(2281,30110465070),(2282,30917873289),(2283,31320526473),(2285,26746786174479),(2287,12806283623967),(2288,29979405375),(2289,30113559583),(2291,51199073),(2292,17484844908061),(2293,8385998717784711),(2294,31320526470),(2295,25144671894),(2296,15413572024856),(2298,32125832838),(2299,19352796688),(2300,30646815369),(2301,31317904009),(2302,31320530087),(2307,30646815373),(2310,66974958),(2311,20148926335016),(2312,15897598187146),(2313,17205151221402),(2314,17347414405244),(2316,31317642895),(2317,14041896524423),(2319,24607800847),(2323,2290824721524350484),(2324,27028959889),(2326,27836912303),(2327,28360124552),(2328,25146241683),(2330,15146913442949),(2331,5660817893910927901),(2333,13766347526788),(2334,27835835019),(2335,605636534014242895994942),(2337,13378874288141869),(2338,8671741968487078),(2341,27836112529),(2342,4294018922169850510),(2344,64309892),(2345,7084451961573417),(2346,14248599954060),(2347,25010198699),(2348,6021283025603812881),(2349,1182883607760434658351),(2350,17626474052791),(2351,10464725373572),(2352,47270532),(2353,7825802244218023),(2354,16655125145237),(2355,24204364437),(2357,59853461),(2358,28507738309),(2359,13835874673292),(2360,23257749640),(2361,32930613901),(2367,34426678959),(2368,30792585926),(2369,3844364161122124954),(2373,17695195626683),(2375,8530454180627618),(2376,59095193),(2380,5372203513187933706),(2382,1792510877704799983748),(2385,7472843819360845),(2386,10066998415078414),(2388,12802249225245),(2389,25004393018),(2390,22984404015689),(2391,46473772),(2394,30917873295),(2396,4295532332011577002),(2397,17626474051247),(2398,27405883423),(2399,5911824375046506504),(2400,13835874673165),(2401,15420025224733),(2402,27835063953),(2403,28507736708),(2404,25550747299),(2406,7048844647111214),(2407,7191379180823086),(2409,2309849960703174187652),(2411,24607800977),(2413,23101470237),(2415,4602273061315110050),(2416,23802487340),(2417,2624001963996864590868),(2418,5118802021523403796),(2421,42779167),(2422,7894094071487005),(2423,31057086600),(2424,27835850385),(2426,185157),(2427,1792492404809806188676),(2428,31998188174),(2429,4295567516517883562),(2430,16383072362129),(2431,7261737586036753),(2432,2364359765720039447053),(2435,52791432),(2438,28367743155),(2439,13378874565244988),(2440,17350255028404),(2443,66974895),(2444,34013027017),(2445,8954174696112712),(2446,8954176306725460),(2447,42807862),(2450,24204102276),(2451,10915890115400217),(2452,12531150966405),(2453,30112037940),(2454,17626476174523),(2455,17546996429457),(2456,27836898961),(2458,17350251357876),(2460,17273598859435),(2461,10915891057019926),(2463,13766349623940),(2466,4830008073718340106),(2469,66976463),(2470,2787442124183280833038),(2472,17273598334602),(2473,34291936927),(2475,3735818376060940945),(2478,12805221734031),(2479,31320001161),(2480,2310247732943550005),(2481,1021971353252540728807465),(2483,32931145365),(2484,8178677567555720),(2485,2364720687567690043964),(2486,7259957204163209),(2487,7754676503386245),(2491,1811173830022269007913),(2492,15412523999760),(2493,34426707134),(2496,1182883326286264049166),(2497,17555471565986),(2499,1182883748497923013679),(2500,5660923447027194394),(2504,25140474510),(2506,21380013195),(2507,6238580965450381),(2508,15697218472580),(2509,2051487103507346297478),(2515,6626779440683052),(2516,12942928595084),(2517,8952243034585616),(2520,131297),(2521,15416554445864),(2522,31191305352),(2523,13449173369910831),(2524,14114511200901),(2525,3537020409259266608),(2527,6885977045511994415),(2529,28642208404),(2530,34426680991),(2531,39353356328),(2532,3876132708717076),(2533,5660997938939976221),(2536,15487026937497),(2537,8988814429734041),(2538,8954172011758132),(2539,13449243305475131),(2541,917894696594267584400516),(2543,43648323624),(2545,3701237201522182),(2546,12186470390409),(2550,14595962014357),(2552,34426707155),(2553,9024751760137383),(2554,1737170469836129591343),(2556,2365605299661530816674),(2557,25144671897),(2558,4582214042942780049),(2559,1126911603785847813132),(2560,25146768911),(2561,27836898975),(2563,7296999017226894),(2565,1736990112672209195556),(2566,3392909145705292296),(2567,9024135441238660),(2569,188203),(2570,30916562575),(2573,17474107523613),(2574,17484853345309),(2575,13836275226757),(2576,17281662946454),(2577,15146924716692),(2578,66936479),(2579,66942623)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33195,get4 s33195 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33195 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87a4b371aaa0e911ac0be185869611a9cd637b8b36764d5a64eb959a56b8ab27c08f967c9446b1a484561a58e5a18582ca570a7ca11aa6f66f88286623446b6f88dee41b82864df40bf11a80be1ddd562396990e57087762949beb6fa9b911ddce5a570962a588a5f27efa59d02fce5a1a580be6e49b8a6eb9bb213395a676493ad02fc696396822a11a95a64eb9d927629ce27c880be1dd5d932ac8aa6566a5f2567422b39695c26438a5208a590f7649f2e1339ce908ace5a570869608a990e9bc422b39695c20b286961a4808609b92964fe94ee08a804a06e5efb00180b543fc7c212c4cef3368cee45d50a342890fd7b4cd6a95a54af52b9ca667884e679d5ecf1f191b57b2e5ae1ae58832329705411c7be41145ef1e685ed332ccc6332988212e5e7f884a81d2bccaf26855a1f3219ba52bcd9726709a1a2bc9a1e5eee8265ee5a7b1e69a7a1399c8a1769cd9798c5da596580b9c1988d093d80a093468716e86868ae425f097a819786c41a4da560378699e1097d6020979b9d01ac9ae9ef806978bdf0209f9b35238c8e27fb5e2b031999916ac5aa9fa5e27351936d786c2766c153b34ef93b23288a9e38b93b906cc53206c43030c084d61349a1977edf0a4465dd3107940575ad4a66409ca5094c25275a5be36f89abd0fec3fa3065da73e594de502841e5c1537331d808e4dc834d75ad95e69982666cf5d671f18c1955cc2ca1a785fe735556f55a956e3f69571523cbba9da8a365235d5b3219fed750d482569841e4eb5d1b184860a9bd5d0b0aa808691d5cef7629e0e1749f25735e6f645a5c3727da32164cdbee70d45eb7c69d8617a9ba925bc96e25a802633184b9642d90a76245ef64c9f2e6ec85ee7c14af32bc9a1d731dbee7c59c3726d9a1156dd5b66fbc9a626a9a19643d90e6f8825a6fadbb21339b896f8da961339b416edcc864ef5ba77c89ce21399a156b8c78a245516b45a95a96abc5ee1759e1569ede121769f05680df2e78485de6ec4253094827665c59bf6d19ae21779a65667c4b612c8cc60098479661db466af85d26b8594b3b188f164dcbc21f2593364c84e6687997217b9a0d64cdcea6e285ee73644cb3538d1235ea2468c642cb13282c9644d9121339f2e17a9bb1325d28a325a145504c4b212d803a9084fbf3efa65a99c52fb4a292f9132c4ca13384da664536f34484e690780652bcd9c2401997103bc0ee4db80fa98d941103bc0f603ba6362bc592f6709a1e1779971132dce668684ca763471b2b18719649df1668484da7614fcf9f88c7692e8fce2d5a4c5644dcea17a9b89643dabe0969b9111ac46a7649d2e1779b9111ad90e11a85d26ed590f78585ea6e5590b7c985ea6eb59078afa7c5640c4ca678424f0939b0563fc29267858fb10d91f6418872a3a058f700e802a04c57771caa5bd1cfd7761cf58eb52a948219b937d639d8e613184d673958e771a84e276353db78385a276253d74d5867255853774f793da3f693d54dce4a224a536f4dd93723f6936d638d85e24f91a9637d6f23f696ed636db3a0959ba9628c436418a4e5627d97e3c5589b31e9f99625c456623866a59658938f09901623e756501588b4d1933d620c03a14945b708fa11e4a445ab16a9b961689b9116ac5aa16d57770a5827a6cf4dc33708d665dd587f0239731124c75612440d30578236034a0ad241c90692e586b2d48b5635ca191617e6365b1585b01b9779615d6de5b88fda5b6410753294c6533810653458177659d862b89be91cfd95e0a2873d602d80a657825665c580b098827a69957d309e9a1d0d3c12e04d8bc20d3579753594da3f694dd5dbc4ea1349d8d034c0d208d57532d48f1513fe00a13f565b8de962d580c28e83b510f3578f1244350a342885ae16a9bb552bd4ae66484ea73954af13884de68654a7a0584de13199a935fcd1e020894697a8d7d43bc9a225c468b47690ee1a2515f10f9fb29a840bb347808213280ba26a915e8ce4563158a1ad329cca68ab54672918a3a53c882e8748cbe4c7865932fcd2210fa1d2032a3ae90c808653ca0d232f535f268812d4d6c386721449716884954a7c7be811525f28589aa5384d0f14c8479119c4e21688d123538d7e481920a81e908a12580027db41e71ea8b81064cd3615fa3f101dc0760648945050c14211980be079418b2698a163438189463cd32849514b492a139443cef67b550cb5a1962a12295a5402cb8a402506b5b696f624f96c52c9d4aa2c994bd419d4ca53194ce4d794d13f2c90e38c8fc93e6ca924d64f4b021a4bd371d4be53788c252e4cc352f94aa22e94b932ce6d67cc4c97371a115311e4960848e362a28be62d48c9530bd36a51180f650a4b2713c84552bcd36e03d946529ce2aa73c4a2b1519b4d15cc5a216a85ae15c49c752a94be23294dd258cc36987488b51c888a4df47733718f4d15bc0522f142ef30e8c3e5b74187061836e1dc82ee258856e0ca49630bb8772157818670f82f2596856f492965d) (ReplayFast.packedGroup 6 0x3928e520c0850108ac1fa01f8daa3eb8e2a10d8d363cc8f763928e5219285ba4f191f61aa873202382b63c5872a1e29a322f08229050d1aa61798e23459e6e6ce9d867c598da0504c974d2933a2b7cfda4d047772e98e9e3c5462f344990517ac536782427309c9a6507ec07e3928e52166916a37b8df207e85ea38d804614045eb115859a45aa1d25da96028b3861a5208f7e441959a06085e9140d16a3788daa10f91f6392863238a86aa2cd8f162fb8b5a2f0850107ec07e3928e52166916a37c845637b902e16a956238d9e8d01fc1fa01f8776325862e9bd477724d807e07e877610fa7063984a876e7825a79c477701f81fa159a6f617f92f9186cdb6376a4ad09cdb0609c9b3d08ac8f610241fb07e822a39845638f78c1908ac07e08a856a34d8db6158869653f4563407807e08c822a06481fa4f1a05a0949986623422b08a856207e859a37b916908ac56237b81fa01f823297c822a1a5916a596990e57099126e48c8629496e908ac56237b8df607e916a08a869d17adb066af861a699456307e8562166877645a456301f8db61dd85663808d3208c81fa4958a861a5985645a856259695c26f88a1617a4a8701f856607e8a867068dbe08a91692a1c07e15981fa55c477707e8e62407807e36d843e37881fa47d919a08c8df22b786963728dbe92b87762a1803a00a8f36642a0aa17a8ea68848f163df86aa35c8b5e2da83b53a9c2ca27895b52b7c07e07e8df21a785fe764822b01f823208a9be907ec07e07e901e1ebc56a3488db610f8d8a47da05a11e8d02418802a2968bc50d3c28a0959bad07ecfba01f8db610f8d8a39681961eb985252581fa0d38ade15d8df68b898569bb8a165834adf07e8e5a6148db610f8d2240791f636281963678e025198ade2f08ea610f911a36fa5fa539434f367985e348901e47d834e021922e37d98562ab988d48bd01e39684565e5922e60241fb396985236d843e348901e47d8d8a34081963678dee37c8f321cc98163a49836045838e07e82b960dcdee37c8e922b7c2ba306815e2b7581737c8136706838236f8bc68f79c255dbcdee37ca00d583db066af84c66a5560360398aa154977907ec43e08481fa1b59f893eec07e39694a61ebcd9e10f916a37b919a56687ae93695a28659595376cf360ed4493124828258044933ee9b05111d3669c140bf0239e7d01fc0be124808e34d843601f8ed2407a70661aa81d01fc0be124808e01f844637680c23988d9e9af92e71f1813145dc4227fb48a70238d3610d847a88495cea07449301f844602f88a60c08491376c5aa1949659124cd3610d916a8518bea3ce92e645d986a12488f1229c07e11180be34d84363678d8a407917645a985e9358f023c488a637d985680698362c591aa63898161349a11229cd36935916a4f184567faa04660d8b161f191aa46d907e03e98e501fc0be01f808e16e473f0238d3610d847a930a21237687c6a07813222991f516ecd3637c84790c0c3025db9d4901fc0be64993c61118df2115873e01f844602f93c637c845616ea04655887c6583865101fc44602f99264f18df2115873e37b8436466a13a3d48d3611ea04602886ee3ac94821ca906e01f592702f8d3610d8dce37c8d8a811901e80d8f3263e444702f9926111407f6579b3a69d9b4a6c8837201f592734d84363b48e5a407986a5f98f15111c0be064857e34d8446396847a7faa04600d89e2661985e45a99266fb999626b9f21661cd3610d8dce3ac91f61ca8f162d48d7280d98ff3cc8731616d85a62a576f0c0976d5f4d7d26d158e714f99c15dbd76e66a507f69d9b3a2b89b491cfc30241f98e674b45d31cf960116ec5d2661853e16e58e714f9d493eec28e6574a7f29f8fba264a19116edd2e16e9e155d4d6c62a496e9583c20a30653570a698fd4bad75235c479f01e879e5de52e34ba9ff51abdce66d08546784412f7369e061519b3502fc0be04b901e4d5916a9068f3a39892e21ab535702f812e37b8df21158e6240b87af36795a65668aaa565446b4d593ad04bc46a02f94a6166901e04b960e1eb85aa0a7a751583c12e02f859a34894a6614846a37b8dce37c960e11585aa6a2808640792f63678d8a2bf91f62f88be62a190c60e3813104bc0be166901e11a812e1eb85d219b988e4a5a705174dd4a77785d279e47af59692f69c1412f02f859a5298dee37c84566a2808690d8d9e04b446b02f865211a87ae407821239898e645a92e29c158e737b8df21159e8e40b47af02f846a19387ae45a890e8cd47af02f846a1eb8dee37c81bd2bfcd8a2bfa0e9525de725259d89166d8e6752a2be79d446b02f846a16694a61948df68a054a775a94a6752446b02f86521159a8a11a8cb64b1560f37b8df21159a8a053846a0a7960d11add6a44d9c690a1c58a0a8869d02fce5a11a80be73b95c255840bf02f846a3969f021a68df6162828656993ae7c1cab256642873969be232182865005f03115869e0a882a68b182ca)) (q (ReplayFast.packedGroup 6 0xfe843a1a48de237b8dce46684560c3859a1e7862e04d8bba2768d6e810447b11e847e4f1846a01f860a1848a867359ba67468afe29089e2731985d2bfc47a11f858a0fe81bd2a1c47a11f858a0fe8c9111ec07e11f861217e860a11a83fa10e8692094845674693ae2a1988e466847a4ff4a8709486ae8b1823a04b8c3213989b63e59b8a5058a527ef941911ecdee378a04611e9fea1ef8eb2028872a41f92ca20f906e37141e71e981e517bc0ca1f08bc212f8cc623c87c699a856911fc07e0fe846a11f8e62032862a8fa87c24bb987e9d440db050a2d226b80d911fc46a11f8e6116dc24e4f194ad11fc46a0fe807e10e8daa3598e323eb825e4eb94ae34d8d026238d3637c8dd911ac07e0fe8d9e11a81361f0a3ad11ac3fa396825e392893601f843a6028e4a24d8d2201f83fa10e8dce2bf8bee11a87c2554840911ac07e10e8e4a24d8d223738afe2f78d5e80d8ace443414305099e10fec3fa394807e11f8a8611a8fce4a2a146303879a12c8912037a72d11ac3fa394847e0aa8a86396a1d24f1846a596916a16d85a911ac3fa394807e11f82aa2a18e5a874858a4f1843a37b919a28f89e232f846a6e99a1e17b8b3511ad562680992e11a89ae5654cbf43184b12cddcc658e4a871a583fb0fe8e622cd807e3578a852cdc3fa39883fa3eb847e01f8b360af8cbe3a54b378eb82bd0fec07e35983fa2a1d8460af43fb01f8e32392847e4f183fa45a94ae0329eca8fa43fb01f863e3928d6636a8fae10e8de28108b362d68bc22fb83f925bc9da04c4547032a21111fc07e10e847e24d82ba1a68e5a1a585464b888473f3a7e231da1462fa8c0636b879a07184b65fc84b29318cc69da80262e9a152380454711f82ba1a686963458456396807e211965a45a854636d8cca50491de36f8dca38087c217b803a63d932e611a2121ef8cde65245471ab99be16a85461399b9664b9aae5fc879a04b48470ae869a1a5807e25b904e5048dbe3cd879a1e38166211496f11f807e10e919a37b82ba1a686963458456396a2c625b87c21e687a62a1496f07197f2475a76a25b9cc65ae8d7e66f8a1611a4d7f58e8a9658d4d1701f8b774a7999d220ccda380462f1f0856917ac3ae30645b768084e664b45ab73a9b8a1779c89166d8125df988515ac0ca2f0a735124cdb615a8d3653f447f01f8d663948fae39282b6032984618a88a69d4406b2838a4201a846b7c69baa1779e090c0db961519b8908ec23a65741cf5d48aaa2a596bd050d9c214d9991036dcde17a9e6d01fc14201f8e2e38c83020738d16392847e89280da4b489e2053802687b8e5211a859a87495622dd93564ec41cf01f8e4a394846a166814238c8302874847e38b85aa4ea956a5598aa66eb9f227389d8a073862d11ad3c60c0c47e050807e38b8e323948302124a752220807e39484929d48e4a16681fa11a4493050807e10d8d365f18ace36a9366576830211f93710c0c47e050807e4d98e2e38c8e4a3948daa124830235fa7524a3846a16d987a37a95d911ac14201f8e3211f93aa38b93ba4ef8e4a3948ea68a992de11a9eee4e34ea714c8df650b8ea535fc07e3948e4a0c0849211f81424d98e2e38c8daa10d8d365768d7e16d93d26ed8b7535fcd3601f8e523928302124847e0508e3236a93aa16a856a53f447f050807e38c8e4a394901e11f93c6874829e1668d7d11fd01e050807e38b8e323948fba030847e48ba75111fd01e050807e4d9843634d808e11fa4a25dd501f050807e38c8e4a3948302407a1d2558a1ea2dd522f4a4815e9e2824545dd61e9669629407c07e39482c13eec07e39482b93a9de726eb9f228c49d8935fc5aa5584d170a7a6d92ddd3da79c4a870fd8c19238cb522dda2f9174cbba9b4450345d88e10d3df2268589ae7c442732ee8092276423b670854666441fb09c834e2a141bb14f9b3d050c07e392814206e8df262281fa03088a601f81ba37c8e4a394859a45a41fb37c850106ec1fa050807e3928e5261e823a8ac84569d4a2d240b814e0a7808687b81ba6258a0e2909d4a7299e6e2698d7d08ec07e3928e520c0916a01f81fa36a8e4a5238456050987a3458d3610d8e5237b93c646685ba93685d2009802a00d80a20b0823a4ff92423a6907e41b937d345ce52392830236aa7528b4902e45a8dee523918e64c959507ec14201f8e4a38d804634580c22298142345807e07e8df618d8e528a0a751345c1fa37c8d1507ec07e050863639481fa8ac931e9d441fb115807e38d804638a8e4a394830207e843634d8f7645a8ddb10d8f321cc872a11d422b6849f1626d9f1107ec07e3948e4a0c08e36050863640b916a37b9e8d050c07e3928e5236a8fae07e843634d822a1648df215a8df616a985647d965a3dd877684e81422ee989e278414305098e26ea422b07e8d368fc822a345c07e140ce4a394830245a422b07e8d368fc822a07e807e39485ba4f1802a09382b636f85aa4f4422b07e8d3608aa3f201f8fae) (ReplayFast.packedGroup 6 0x841d72b18ba655f4023174924600881d6a1396a5075d24600894563b48fe61c9874e49195a65b180fa1f396860cf80db49196c65bd94d612482f21e496d901acfe68a992f9008ced249180da3f5802250f87261d38c1a5148ac2511945a308941e3f58c5e3b48856847a84a51094363c8839e22e8492512841e4da915a513833a27c8f6e02c919657240230368fd63b492461c9874e3068b963f58ed2847a84a22b853210694c64ad92be52e948253494aa03e833e108937e45694ce12494ca5c9879201a81da07582f60ba80211d3cd9e21040db49180da30647273f98ed23af8ba63ad892a81387261fa40db1d3876a51088923b490f623f80d91dac8261d3c74e3b488561da945a5078c223f9884251188a68bd841e513915a4da48a73c888451dac74e3b488562e5876a3088fe6210888610694ba5349482531833e03e84224df915a5338a9e8bd898247a91ee28c917a4168f5e57a89bd221cebe220cba63c5484740891e9209e84e1f5474f3c487261d388264aa92a632048271c9874e3c4841a4ae92c232047eb9e18b1624b897200c8c811f5c41a52f47a30dd91fe322476b10694d91cfc502786937d1afcab62ac96b9190e2a634f8b7e3ef461f49194d5184e4965ba460f4919c25174d24630645bb1c9903516dc2fe91345ab63294f9166d1ba470918a41c8a1e2f483d1162cb8a01a457b0b98b120be456724f82f25f89fa28a4449337d88ad11ed72a2cb805d11ad442542943d0fecf26574426b09a995a65b426b0a3826a0a099510d3c8ce232951509dc2760a0828e65842776c28276679430f51088c250f425f097a35a5a3425f8ef825d0a1da7e1bf9b2509cc6fe7b942678088da1097e366548419750c9509036c0da88e41433ba83622428ac903bd26e28c8961036d87a1c987f102fc7a21af407f2568e1901acc2a22140370b09c25007c07e01a80d60078f8a18380360a9984606597f100dc07e007806aa0a8d6e18382868e38e5202f803608c8f8a1f0a76a0368846906907a1a68c06389823d036d16a6179ba6036879a1e387a673184561a68df603ba4da5cf8169036c23a11e86ad02fc03601a801e08c807e1838f8a3948df2115a82a8e3828635b823a1ab8c328b189b6321a76a5659a7a58e403701f806a007860e15f8b75007c07e01a803600780be8e380da1f0a75226c9f8902fdfa635a80d656380bd00dc01e01f806a18980369d480db0a78f4a1f0829e3d2843a82c950215a403701f806a007863a00d80da93f9ed249940db023a4c2035988a41188a500dc01e023a4c201f806a03590461cf401f01f806a00780d65638265007c07e01a864210e862618e801e4f18036241825e735988a52b8d9e61780da09c845605080f6602427301a807e18e801e4f1803619089060979cd603694ae3678eda62284a610e8df683c918e1e387c23c08f120fe926a3a0425f00d801e01a8dee37c81be036c20a1ae403700793c601f806a18e8626035843a95aa3da3318ce252b861e45a919a37c8a3e11580da1749595007c2721ef830e09c807e01a864224186269d484a600d8eda622863a735876a167843a811a4c281b853237da0f20289856399878e1f0834e1dd91aa0979dde79a9b0679e9e767939e6e0518da61fa8d4a250801d097c25e62343fb03b824e684434f3678f023c480ee2c598e2684430f09c87be01a821209c807e1908906189a75212980363b6988a035843a811a0f21e387a63988d9e3c08f12267a8423a040370c3803616e430f34d807e10e878e1ef98fe37ea04509cc06a01f80d68f682671908e61097d7d2097827a13a9b41097da1a65799c268381463e58579094c02e0259145093d8e2615422b731834d01ac07e01a80ca0c383fa61197f2563819735b87c204d8272049406b0c383fa065806a094858a1a7406b01f819608a83fa0c3846a01a928a413a1463ce8e5a24d843a1a793d214c857e83c992e16a9e26680406b396824e094826687493c6162825e55b992e01aa43612e847f3318881097dba60a4826e65c424f3968ca24dd869e14c856615f8af268084e616a419708a893611a830e0fe807e10e81969c1825e09385b687490a2558425f08a807e10e89360fe830e11a81969c1928a4f490a212487d652b87c22094197097893610e8ca24dd90a236d849260b94ae3578d22563a3fa8c58196356803a037957e14b8efe4bf422b394807e0c3a3920fe87c208a9362102447b26da2c5099dbb268682667c8422b3eb8e4a01f8d6636a846a0c383fa523985e08a9896678984a79d422b617807e10e8df6573a0f26158776638a4da08a446b0fe8dee37c81be37c830e0fe869e0c3807e11a958e8e184b911acdf2009803a16e8dbe9d4430f01f847e18285fa11e830e11aa1a617b87c22fc8bf6212989111ac47e01f847a0c38692115819217e83fa8b1859a17b9d590c3c47e01f847a11a843a0c3a1a67428bbe1f08dee46681c63f1430f11f847a064807e184893617e846a))) (q (q (ReplayFast.packedGroup 6 0x1ac41a01a446b5be886e5a8413b3f6968d02ccade4d2406b31f80b201a813a00880da3f5a78a510886e37c945904ecc7e37c91b502cc41a31f873e02c87be50f92aa4a9806a25394361a6a84e5178df651293365e8944d02cc0b237c806902cc41a51694421ef80b2a12813902cd44250f943622e886e01a80223098c7e317873e1a68df6512813a3f9915a6469e82513857227c80b104ec86e229945d01ac02204e806a3f592de115802231f806a0368866954406b008845604ea84aa138fe601a841a510947a50d413b10681390c3d8224a6413b0088c7e11a80da0c384564a992aa46d813a37b86ca514944a2ee8182511893e2aa8a22461882a0f1a1dd1b0c8ee1b0446b0c3894e11a46cb3fc8eb21b288f280d446b0c387be0eb802211a8ff23ac8f361b28dee3788ede909841a3738ff24aa9436517943e512a03647d88d63b2a4b636288f25138b524908d728e38a8d11ac41a11a481b58b88d65a2446b1ef845650d945e50f945a2358f1e2064337199a6990c3c41a24b889211580223098c7e4a9944251788663c980da11a945a3fc8eb24668de225c94523738dee5548b8647d944a50f830e5758eca0cd8aaa511446b0088c7e115944221980da309873e96b846924bc41a115802231f9436510945e219892e3c988ca036974e49b8fa28c28e0651391521cf49732fb9251258d12a24b48af21f88ad253cc7e4f2873d22bc8665aa46c30eb802222b98ca1b0a1b9252c3ca6b04943036887e11544cb13384c924ecfe24b8446714d846524dcfae89a49333eba26d24bcf269e545030928501242c5324f5455f008855d233c53627447773b3877522cc29e3d248af0089055016cb720164767008876522ac02222c48a300888a1227c02222a4897290918d224ccfe24c47333cb8731121c8c212148430d895891cbe1a21cb47b72d889f91d3cd8a53a40b321b80b1128c93612846130ef947d16ecad253945670ef87b5058cb6a05843ab3ec8fb5088c22e01182210cecbc66a2401f0079e81036cfd60074023008924603694d5081c9f608199ae0ea83a6253805d008c7c60ce802222580da49196a60e7889e115933a4cf88565158dee5b685ba5bd856622f96c516ec0223f89246036933a4cf8ec23788dce16e433b1f180da49187be3069fee515802203692465a1833e5c188965a988c20e7889e115933a4cf88563ac8dee5b686121a5820a0ce84865b1905e159a29277296f5184d7065a99686230845658a891643292a213c8611190caaa4fc41971a58c72998a58a92582122d78be630182ba47ea5a5036d246759924603687c61cf40db0088642036a5ae76887c652e94de3b2941e0cf802203686964ae92c222788963ac833a06594c653388421d394d1210d00a209cdee53246431f1841a00880da1909da25174643106802203692461cf88965108f260e792a64aa8c2622784563ac86960ce8196511944e2a786421d3d9f62c446435148ac2190472737b9449190cdee51281829ff433b1a58ff238740db1f180da1ef9246008873e30688960ce841a53792c24aea14a381923e37b88be1c990650cec0222278456225945e50d944250f8fde19084f248f8dee513944a3b9942a2a5848a74d40db0088896227924630687be3e489164a8873e608833a10692ba27194aa2c994ba820802612c80da520433b00888962278f9224592a260884560c394364a9944250f84f2820802612c942a036c48a74c402300892465c087c68e680230368022491833a5c140db1f1833a036861d184d7c274c43771a5a83e94e419796282127bf91fa2658131036d246036833a7fb40db4918c1a491833a51587be5a18f1e03696a63b293ca58a88d6065971a3ea41973818e0a45496e9036d2460ce94561ef81960e780da30f8f1e00892462158e863af91aa66c882a4968f65036c7ce22b869a491968623094560cf933e4ce8fd6008885645a874e0828a1212196da45c90520368d9e5738841036d2465b18b9a03e80da0dd8ba60b98b1642c893a2f9a57e184474f1a687ce5a18eca4cf933a58a8916993a08248081a649c894a9db96e9065c8260ce874e4918c3e21587be0659685209c33a4919fee14c88ae491833a306924651592461ef984e5a1433b1f18339124caaa54a433b17487c60ce87c624287c6209849252f941e1ef94ba3f693ca52a88d684f927248088cd124c8263c78fda4918492106943e51088924f2845650d88d6206c81a84f48271f19246306833a209890b491873d209c7be3f6a1fe3c887ce308802221588a62e5841a37194ba3b2950a0cd927249e92024298826531890a082a5e228494ce2a594c9242d4ba52a88cf9939481229cfda1f38c2211ad43211a48278bd8aaa53394ca0838a111faccaa32b8b451e4c6961dace6236294691d3d24611588925a94493306881e955433b00894de106945d008c7c600842f797592d50bccb868dd42eb548848a54541db10fa1c248841439518451008d2463068142) (ReplayFast.packedGroup 6 0x9c8a38e072958631f856a1be871e38287229e48a9e260959a0cd8a6d1c8c6fa5ae9596321a22e0cdd1a6436833655d471f5af96d256781ce24f848a76a46fb588961a571961d15ad67e59d961291396790e9c7c65918df220a420727483d201a8c7a2f082060e9955e561830e4f493fe4f882fe1be881e4f98ff2367821a28d8ad20e1856a4eb848a6fc46fb0bf806a561892e4fc43a70f4820601a83a69fd93fa4ff93d23828dee4fd8a964cda702a0093e50e9c3a601183d2081806a274837604886e737ba1350e9c3d2274820601a8bc20d287c29c89a429fd86de07288b61be83a61b99286595967e567848a3fc8df28119c7e11284551b9d62258295622a78ff237ca046115844a74543a758696be59d95963828eca3e9927637c88bd0ddcbc20d2a7226908e3a17083921ff882200b82a60a786e5081c06a2f089d20f485820d293164fb96a259187c20bfa7fa59c8bee3008c0e0e985c20cca2960dd894e081969683096990ddc3a64c5969e1c796969dc969a4cd8376585471f8308dee5a646fb20789b915cd6ae56194090f4c3d2a0d871e31f89d29ea83d25c2887a03688aa4d186ca01a8c261f0a72269095869fd895237d916a5a381ca22d98de596a63a615848a0bf8e8a2a589f287d8aee46b8a664458b422cf87850f4c71e3f69dd21c78fda274a7aa4d18c7e1b2806a1f0a722561a7f6254916a206968a07298de5968c8698e82fe2e18e0a3b2848a01a8c2631f911e1dea6762d08a6e46591a64678aee1818d8643692761be8aea0cd85721158bd637d83d2960824d1c7c41e1c7806a9fd858201a8e6e4fb471f274806a2f085820d28c260c3871e5ab970a502966658c87c29c89a42561895221e95ae1b7968e07288b65bc96fe12282fe2c38e8a2f3a1f62bba30647096ce44481221c8a4a6112a55d1c7c9d201a8582309871e200899e56193e250193d221e87c243593e5265caaa8bc4803160806a2e1880256193e286d94051c7c30e274806a1608996267899601a8bc20d28c7a3099a4220788b626e8ac625494064f493fa4f98f1e9c38eca4fda10a4fc83f21c749bb26e9625254c3ae254834a3ff9a4a69080e68b9981e4b1805e0e182a648387fe20886e526ed68211493365b9499f0c393ee5a887c22459325265c5822e1880201a834a6909a4a20788b6072899e58b96ee5a28e0a4cd8eca56a8fa65b7899649d48bf43488bd267c06a0d29a4a0729a4222d881e2e18f1e86d960a5959642382a30a4cd957a49d9652265d0d237d88bf0cd8455200d6aa86d9645086cbc23678a360478112017821a281a0f91d3cbc241d8ed29a5874e3c5458331f858220087ce2748df21b248031f388a296d80d9160c41e160471f2c28e9e51a4583160806a0d28c7a1c793fe27e87c6200471f16089fa2e192964a6899601a87c64f8871e44288be5014997274858201a834a31e899627e841e200c7ce4f893e62178802502979e3f9979a3b493d207593ae2279391265c9d2160841e0bc93e24fc93fe44282fe501892f83085bb37b93f5039dfba0c58122914834a8b98baa3ff80e5160c06a16e85821f1892d039d32639b80e61e686dd24bc34a8b981227ee8ffe5e38d9e5cd97f6278a0d698f930224a88024d2458301a85ba0489fba91489a209287ce0db87c21f18d9e39089e239b80a681ba08224588be3f9889e24b9a227cc858204045bb01a85ba1f18356011834a8b98baa1f38c7a1f089ba265a0825ea806a1f38e6e24549970108ce698f930226788021c68ed24d245bb27e89d2287885e01a835601182f21f38c262f0899628885ba05096825b084525b98c8a20091e65bf9192956946116ec06a2f0835601187ce4428a8616e909e2a3a0c259d96ca2008dba5b34a8f59e96de2008dba5b845bb16e85c12a1d31a8309321288c2e60bf85ba4cc85c1265c06a2f08356011834a31e8a0e37d845222882fe2888e4239b8a863b494623f9899632e4a87390a7fa2458bee30283a6820a2969b74a232f080460d28c7a16e9c3e0e497d61708ef2339838d287c06a274835627e834a31e8c264c19302590964e2f0965655ea2f64798d0654296663b4a65e5188fe69f9960a265848a61b8b81284cf0a48449fb1f080691c7cc7e10792361c79409274c7c601a40e70178e8e03949970d28ffe29e83ea0e9911a170a2960ac494f083a80d24bc86e21787c659846df31ea38e530a4c516ec34a31e83a648383ea1b7820e3378e7a16e43cb0f183ca6a043f33b595ed01acc7e1cf806a1f283f201a830a3f983b90fcc06a0fc87c9229c20a23d86550fcc41a0fc48933f696f120ac456228872721c80d91b2c89e03690f221e869b21796a90fcc3f22078c7e46d806a50e944221780da37c88a10fcc41a20783f201a94425178f260d5a5ae513943638283061c943f351794420e7806a51694423c9835696b944e50d8e0a2328fa20c1926e512974e37da71211543571a68b7a0d583f11a6c20e3ff970d15cceca235a77d)) (q (ReplayFast.packedGroup 6 0x26e82651a3c9ba1a3407f26e807d11ec9ba11e47af26e87ad29fc9ba29f4ea726ea04124ec9ba24e4e9726e98f93a3c9ba6284e6726e9869390c9ba8a34e3f26e915d387c9ba6264bb726e8bb5386c9ba43845c326e85c137fc9ba3bb4dfb26e974137cc9ba4044ddb26ea51d36ec9ba9ed4da326e95cd1edc9ba1ed4d8726e930d35fc9ba96f4d6b26e9469356c9ba38f4d3f26e91f503fc9ba03f45cf26e85cd345c9ba83c4d0326ea6ad33fc9ba80d4cf726ea7f1338c9ba82e4ccb26e97b132fc9ba9e94c8326e8c8132ec9ba7e14caf26ea16132ac9ba86a4ca326ea5ed324c9ba5554c8b26e9b810d9c9ba0d94c5b26ea0d130ac9ba3cc4c0b26e90612f9c9ba44646ab26e86a92f5c9ba5764bd326e9fb12e6c9ba7ed4b8b26e8df92ddc9ba340405f26e805d2daca2a7879afe1569c9d2d2c53a6624b475c89ed52d0d0fa72948c726e838677e487721d94d90d3c34e23195412bccaf2207a3012cdd5fe632a3011cfc73e7fb4b2f34ba1712c9d482491a32d2c6c64e16c95612c3e5721f94aff62d91be5f24af380887fe4834aef726855a6bd4a2b2bb854228a4aef73c854a6ac4adf2c08c590bdcade0bd8aeb00c92b90bdc2f62b7d2464ce4a2f70a8efa6f2467b10f843628b86792b2c9ba10fa1c12a1ca865974a8f31fa6552a1c0329954a6f3cda671299c0da7c34a231569c95176ddf67b085da7a449fb27e94f526ed24626e4a1f3faa76126ed33e26e98228f34a132e4a285282c9a668b49fb412a6026c749d30c2975926ed29a4b09246107933d267dca272f87066f1495315da00d253e382585492f28483bd22fcc2291f485b14593c120ac0e2079481b597885e5a9480321c885a52f47f75ed9a3a80a9995061c03206147a33368cf6282476f52a94de23794711d8c53a69b8ae26ba474f155854a6fd8ae2779472f1999caa72085ca71947233c783051c7c15e3729f7a30446fb7fa87611b9cb968bb46c73a792fd1a9c2125c545bb0e6a5490cdc6a616e939623583351a9d3ea4e888d24f746132ada2f1181cbba0fc45f74b18659177c5de23588da54645df58f954d157c85615745bb236833516dcc222e587a1160c0da7cc45737789e8a1779ba115ac6f679945670c385665ac885e59b456721e886e59244ef029a1810f4c7522c643bf0f483be7b686a5114c4b68fea4c63318ed699a8f150f4c3be66884c666e43bf67f9eda73043a733386e10ddc4b612c8cde00f86e10cdd3ce23793990c3c0da06142f399388d6873a13d0b9c3423e1974906fc87a0c841435fca6c5039c1f60ae40af2e18fda86d406b0e182c1011c0221b140331078032160806a31f804603983ae02b9c522c483be7e780a60c5934a1db940902bcc7e01a858200c8046039834a02b40e72f0834a4fb96ae1f087c699786de59c979a1b2964656496165aa889e21e848a3f99d99011c06a2f080320d2858201180e67e7934e4d2940a15c96fe9c8881e9fd87c61b7968e58c96660dd95ae0bf848a05080b25b3414356b966607296f22a7814257196e1050cdfe115a4ce1129c71039c04601a803216093125ab87c63f7874d011c06a00c834a1608c7e01180af55680324d283d1011cbc20d296aa5a893ee5ab889e1f087c699786de59c86ca59195925858e8a21e848a7658efa766403301a8582011803210780ae03986124a58565039d31203993ed02bcb120c797a500cc41e31f806a160803201183a60d2a3de01a804631f858200c83a602b80b24ff87c64f882fe4a692961f081422838bbe3f5834a4f481be3a18eaa0b993fa527821a00ba0a90b9cb8687e91ae4648a96382a0ce69241bf4f493e628388f237c84b611581be4eb869e06086662d24143011806a16e80b304886e67ee40af02b82f201a804630987c602c93f24ff93e22aa893e0bf8aea46e91c2462907255d8182844a5c902ccc7e01a85823e4803201183a61f180ae05095864c693320c3930216d932902bcf9202b93f64c8814102bcdee011c0323e480b20f44033107803201a80460b984520ef833628380ae4a590e1114c03201182e63e4806a0f492960c3881e56181224c2932a4cd97364c840af31480ae2b1812257e872d0cdcc5202b8ac62c4a6320c5872e4fd430f9fd92f500cc41e00c420714c81bd00cc0463e4806a081803201592961fd9fb9011c41e0b98f9201a834a01195860c392960f48206692806a56183ae4a5a5063148baa0d2a46a46c40470b9806a0d28c2601183363cd845200c80564ca931a5d78a9e8bda7224bd91e60729351114c3360118f9243882050cdc2e63e4806a0f4932a4c693422a78982690a7229fd8f1e22d81ca83292f50b9c41e16093123e483d201a93ee08193122c4831e03997a5050c06a16087c631f83d208183a656180460dd82e669088b69c881ca9fd87c20eb8dee9f6833611496825b996c205096265689bbe1fe8eca382911e1228bd646591a61de860643686a297185f613b90910cdc06a69088b61f0a7f6) (ReplayFast.packedGroup 6 0xbd8a8e55d8dea09c82363928e323938f7639d8e7a0a191de2a3924661587763c58bba93698e27129d061c59f5108dc58611882721e282363378022141909e1cd90551e2c78e1e2864d224c7fe227450709c823639fa62e39d8cde224841216385862a391a61ff905508dc27237a95762248412118858e16180220bd8a8e34585063559042195918a12a8d6e98687ca75386e29948bc201282da0038bde31c8236578a04a2cb924360997de1c59939469c25e2469f4a710871673e50bb60a9c153e1d57622746b3469865509cc2720a1c89249192522248596161924600d4273104858e1618a8e09c926a72c4273163841255d889e1f39242167846216582726a89c926f681461ac91e109cc4122a387ce167846216582863e186fe77f91e242e9fe63c082713e1c7ce104859e11885862159bfe47890ba7f98f023e1526b79586fe70342731618a8e21597da09c8f85499ce4a0bd92461119169496cda23628d163a08f4622752530e18c19490c4122248a8e16388a616592463069c260e18fad475d1d67ab523f1e687c948dde328d09e4548bcba62f08329355cd56357864d488d22273f870673252231c586fe7b7521f7079bd21c09c45480d2461ae51ff9fd91f74f2873d229c8a67449cce1c19bd9470d1c21c09b267b984ca75c51c36dc9f5e1329db9229d1c27ba86fe7154893229820a55d9246224873d229d57622951df7459f661c59c59475c70279551c31c0871670848a74e9889d224e7f6227464337a979234544132299246104889270e8ab2190489310488922298dea3759576161901a47082f649194d622788fa15751c34918ab22a593fa7dd9c25104d2462298df65b693f61af8aa65b49f76104952d229d24622991c237d96d9470c5961619246470a4aa07351c322988921618022491885655d901a3678e623f991c1406cfd632d48a71618462224957622788a6165901a2a5a4aa31894cd406cdf642448fb2f588f9224ce3638c8df655d8daa11880220bd9246215889e38a8dea3928d163938bd2224901a470c322535501b00888564068a965328186424501b00888565338186318c40654c489322782f649197966158d3e1dd81ce46a8bba2b08f163a18e764068c622a58891318cc3a49188565ba97063c78f664938c620e5839a21488f654e51bf0b093a946ec58616582b546cd2465b651af00892465798c19469c79a19451978178d3238043170c5805d463ddd671f870275f4a8f49180222a3965d116c45a3019759462c6920bd846297d8d15461cdf23204a8f0088a8e461803252c4a8f0f58a8d0b8c2e20174a8f0088a8d461c02254740ef3f680ed172de8675585ca77a50d797694d522bc8ae435515f53596a621b9701451d0fa536514334f8f1544ecf3e226512b0eb88f688745c32f085c1448d4d200c96f5206c032206830d447cd3e1c6511b52e94de50794b248794bd444c1920ac4e6b0268e69442cd722dd50fb00c9701438cd363438df5436d79600c89425c050d752f886a53650d331ea23610d805e36180aa29250c701787521ca920d42cc0da647509395e952d41fd52e491a57a5b6501b49197961d1d70200c874514cc5324064a6f14c8a6d120c532120471f14c871d0cec5320ce46fb14c86f9148c532148445788684551b0c5321b0447f14c847d065c532065494314c894141ec532448468f1a3845511ec47a115443314c84313a4c5323a4461b14c861941cc532903506714c9411418c532933505f14ca10d38fc53238f505b14c914115bc53215b50575518455368cda21154dbf14c8dbd414c53253f504f14ca5a5412c53244e4f1b14c8f19013c532013504714c90c5056c53205643b714c83b540dc5324c7502314c9605054c532054501f14c92ad2f1c5322f1501314c92f1345cd16115500b14ca325400c5328fc4feb14c95113f7c5327dc4fcf14ca6a13f1c53299c4fbf14ca6b9372c5323724fbb14ca1d93ede49a1154fb39378455257c95e1154faf93884553eac53292b44a31288455322cc8a1154fa714ca3f53e8d7561154f8b14ca2a53e1dc321154f6f14c98793d2c53283d4f3f14ca0453ccc532770401714c80153bfc5327fa4eef14c9f79377cdde115458f1638455164c592115457f15f8455161c58611545971658455226c89a115457715d8455144c512115450f143845511dc53211d447314c84711a7c5321a7451f14c851d375cdd611546931a4845537dcdf61154e0314c8e01070c532070452b14c8529149c5321494deb37a845522ac53222a48a314c88a1142c50a115419b0668455069c1a61154eeb3f5a7612e2cb8a11540ef03b950906bc1ae1154ee70369e1d279ca9a4008b3e2794ec39ca805d3adc07a3ad853a14d980d3add8aa15097fd1d8c7521d58b151d3cf3e1d39c2e41f853e6fe8ae2782474f1d387627e449bb4ef80324de44ff81e84fd216c9ba216421f26e821d38ec9ba38e421b26e8219076c9ba076479326e87911dac9ba1da4267)))) (q (q (q (ReplayFast.packedGroup 6 0x35f84c26158da22208f168808bba6388491125c07235d816a16585864918e6212592523eb44973f5957611883bb008885622787f206194810cbc0721389576227824a01d8d120bd8da21e28d461a28d79062c28a2aa93b501dcefa0ee807605a8df68358072344859616184b2062909a4768dd608d858635e8d46352832e12598c631c8e4512cc3ba01d816a37da0d601c8d12118859612c85063518d6635e9206482a00a422a31a7db9aea7be9b5d141c3ba008816a08d82f63458e9e12e84b61f095dd0cbc022829823631d832d0b1c2c602d44b301d8072344842642691da4038076109909a47683ba05a807234482f635e8d463458d822688df6375957608d92463a7849631d8c72391824e6534497008a0a608d832f12e84b60cb8829113dc868bf9999000cd12481920a81e908a109a31a7db818a6b19aea0008d4e12543bb01d807255d85964918efa0ee8c7645a987213297890eec0760ee8f8655d816a1e98efa3c1a0a637a8df608d84620bd92462b79562113a04e0df838605885a61bf9169058cb8237d82361658586201880a30492462c985060588a7607c8db1113d56249187c2113916a251880a16943bb01d816a37da0d601c8d121658586062909a4768d7a3608d4e75489a6755418b109a31a6c3407700887a605a8df6835a0a601c8d7655d8236118858e165858649184e2133807675492125419d266ad8f060e1808a05187ca3be9f7e75881264ac824a285818a615844e1b240771388f0600681422fc8bf61e688528b298b101cc16a08d8462161807629e807212ca0a61c683b912cca8e151870263c98ee796801a13784b2681454764f9eb665084de0069a4e12cc08a151407301d8a7a2a384b201c87027d7807629e859612c8a8e01c87026de85867ad8462791816a37d82f60a28b2a8c79f5a7daa2023938d661dd8d1501cc4b201d8a7a05a8dea37d846216585860bd9ef66ca9e5a7808d1a01c81467db908680280b67bc8e4e2be9fde36894b52bedee66ca9ee22ca9e591e9c2f6368432f00f80262be8bc20cb44b301d8a7a12c81691c6cc7a31d8bf22fda33e214a2ca64a44b38298dea55d823600882f64918d5632984ba12c8cde35b879a1e9a6223be871a1bf8d1d355cb562db8019329c0de038957608d80220bd92463298d1698884ae2be8efa1c6a7e6347d16a6514ca703280d637da0d608d8cde12d879a37d8236118859616191ba3299b9a09a91bd329c9e27a99b167a6940e67c4a7b0bd8d5e345957608d84b63c092fe22740771048075251c89e17483ae23b8851124de9e1c09e51104d5760bd8f024964077124816a37d846216585862a392461049e5a6c59dee1c080720519eb68359e9a3478a1601d842645b9096268903a5b686be06340771618df68359e9a1659b161189dee05198c262f957616380220bd924648483861f28efa3688f067df9eba4d69856268844e1b28075104c49205a8df6118858e165858600882f62a38412618986675d9ace74e870201c828a0519dc68359dae3478a162ca818e48490320e191621f289463688f067df89a24d64413124816a37a8df61188a8e1318a7a0a28b2a32985a219f90e64379fe68028411329de021c092352cac28a01c8d1e48e4a7b13184621659af2267c5a2267449312485862a38a7a2ca9d721c08f0276e4b2b3958e4a05a8df655d84621638a8e13192666b69f62790a0d613f9f56421a1f129eca8e3c091d5124c5867a9846276d84c6124899f08d95610d3cfe60d344931689e390d3d5760d3416b55d816a3f984920d3e78a22742ef484916905ac34e008957605aa62239c82f61248e8637d8236118858e1618a8e491889e0eb885222d88ee3be8f060bb979642e98ea38e87c90bbca8e0089246215818600c82ee61591aa5c097065a182fe3c78f6649392624459a3e4328b2a87e416b1248c7a0d38dea37585860bd8e9e3458d8a05a834a4478d62818494f37d8aa62ac96d105ac23655d8492008816a1f248df4cd94cd1c8d4de53694ca5358722533413b5a2813a5a1416b31e836205a88ee22748a708d876e55d92462298813204953d229d576491823659688de8f4481354e8fda55046ff3f985cd124d24630687c24919c260d3a0a608d858e16585860bd8da23be8f023c18e620b0a3920e081220ae8b2629e95062e0434f2a3858616386fe204834e12487372f0957622780220bd8c823688236215878a63a88f23f58185124c60e0d3c2f62048bc23208a8e16387c23688dea08d8e3a0d389221e2873623c8fd6229876e1578df616584064248fb2124491f19b988d204d57646b889d1e2cdea3458bd23a0434f0bd834e35f8fe61738c8211189121e68e650d3ca8e247834e1cd46ff26786fe701870270446ff1bf90e91cdd222487434f0d3894d1b6c78e0dd43bb3c180190c2c30a0ee45070ab9a4a70944c37309ec61c09e65104cca68c642df70d84c10a1c6ce227423737d823509cc02220482de1b64237104858e) (ReplayFast.packedGroup 6 0x369814a94c418b316884d058c3ae2284143200964621994b1019c066056412b5a1803252e407f500807300c937d019cc52412401b8b185fe6d44003000816200880728c082da012803e01982f637a807e55d86fe39d8d162cb801a3758236118858e16192460dd8b26541911e3be8d62264824604a965a22985720509b9904ad24604aa3a5019c06655d800205880222bc889d019d57637580020588e7600882f637a807e1bf80663458b2e2e9873a8298df608da6ce9328b024808c7a16a83622108c1207c87a1058c07e0088f86058818a69087c9062cf862078163161801a163802208d80021b68f860bd8dd637a807e0588b2648492b21838df649181d606296e25c194de2aa841a5b3812251741d7491962a45d94aa106812250d418b55d8f860bd8dd637a807e0588b26491818a5e5947253682e652e87c246b418b161801a163802208d80021b695763e182f63758dea01f81622c9921254192b21838df64918856062832254e8fd60ff8da261d80e1062c0220bd8a8e101952e54f8aaa2a580ae54a953254d8122046a47a26187ca0d9911d058cbd6058416b1f080e1058e51617341431359c6d038d9363c540d72688131006c00208d801a03587fe6b840d700882f63628d16000957608d82860dd85861188e4a3958596163823655d8df637a800200682f63628d1603880d60a18b1904ac5a617640d7008812a0358e762a392460a184b6367892e0e19176477412b16c85da1e385a5038ce762b38e4a2a3924659692664068f121df80e21f0814204a9fce46a824e3a2968a5c2848a2359d9d04ad2461f082723c4985e615965a39d889e1b581622c5838601a891e04a837e0fb4163491985e615965a0bd9fde8b899c603d988e170812a13784d271e85ae718412b1729a462aa85de5a140e300880d70a187c901fd5762248001019c8163d3401b3958e4a37a8dd655d82f601f889d000c0660008236118858e035801a31e8c762fc8bf68cf88528b29819035c0d6019800205a846216385960bd8ace01e874a5c79766345827a3598d5e60c86468c7401b019816a08d802248b8019035c066000823616385865ff98020359cc23c38019035c0660358d66000858e16198025ff816a08d80220068d568d5805a0e281d657740d716180021638462720806605a8dea55d823672e98025ff80220bd9246006838a48f86fe7989ca9019c066000816a55d84621638596161889e1f3841272d9c766a99c961688282478a00a437867e484838646b407f2f5a659019c06601cc7c249189b23e14067008816a35d807248b806501cc022161858e05a80763c1807101dd2120e187c901ce0a605a8dea37d957608d80220bd92463be807231d85ce0d3891220288065d68ade37c8c122f68db101cc16a3bea0a637d95764918ade55d889e00882f6368800205a858e49187ca45a8b260df8386690983e05840670bd8da235d816a16585863c58c823f5806601aa04d019cd7605a957608d8462163859616180221f2838648483ba01993ad000c16a08d858e165858600882f601c8d7601d832e04a80d6484849200087ca1cd838a4eb8c82019c9221f98275000c32e49187c20008362102400305a858e01c8d76161812a03592123448dea37d84621658066351936e35e920a000908a8809fde2bda31a2b197120fc406705a858e01c8d76161812a03592460cb849248495a601d8d1237d957616582f62a38d1644f82ee0388e4e470818a0198d7a360900e35389b666d4067491858e35d858648495a63448dea37d846216582f64828002422a2027f7807e0199f6e253996a6558006872418b5f6818a9e340e346384ca6cc40d708d82c643f816a0b1838a0df812a0cb807601c859616182f603580e209a83361ea84aea108e82345433708d85860bd84b68e486de32f8d4624883364eb936e13899e50b1c16a00884f6008923e04a832e01d807208d84621618a8e8d584ba351936e67182c667e870267742c74918236138a76504ac32e05a808a0e1973205a8386022832e01c84621658a8e12484e2109870212582c635384ca6cb9ade369846610a89a204a9a610b1dd7a74a82c66ae449701c8492138807635d816a37d85960bd8e4e1259aba75c8b2a36888828809d6d125c07212484e2118859612c899e6b7442701c8492138816a01d8dea37d84621658426393849612c899e6be44b31328071125c07212484e201d8d7605a8df616582f66b49dba2ca8da2220a20276c44271099d3e6b49dce0b1c1460b197d9109c4e23448496109a31a6d89afa7f789a21194497353a41d124c07601c8d1211885961618a8e12484b21c09df26c69ebe1259d5d12ccd127519e5e6c09dda125c4ce13f90868c6432f01d807235d816a08d858e1618a8e0cb849212584e613384b23c384c21d285060069d5e1c09d45141d8ce1c098a5130d2125c8972e00644b30cb849201c8d761618e61124c07601c8d7605a8dea37d957616385860bd8a8e4918e4e)) (q (ReplayFast.packedGroup 6 0x6f87c64f8407f491807d05fc53e1e2401b1a4801a34d84761ef8f3d04bc21e53b401b04b8876006412f1f0812d05dcf363f3412f2168702006ce5e491801903cd06e4df817e532401b20286961a48e5a394825a036823a03c846a05d84ce006860218586fa769812d133c5fa182878e1be812e6a4883e3e587d25ab417705d817e20997950b1c7be165401b20286920b19b6e6a89aca6da865e006423b08e86910b1c7e61a5869203c846a0b1844a16584731ee873d0b1c26e695425b396880a1a58692172860217e82c620584720969b7e6ac84ce6b5425b1569b8e096868911cdd161569b750b1c5826d39cf27ca9bba766825a13393ad08ec90695d886622b40f313e888a03c88822fba52103cc47634d80f104dce3608b8a8903cc88a1a58e5e03c8c9e04d40f311d8d32396888a83986921a584fa081886620289e215ba2c611c82c67f0885222b84e603c9cc608e860a3719e2e4fc42c783986960b1456f13e869217f856d222c85a22284fa219880a1a490da22781d61f185961128e5e73c489f219869213788931f18595222c6961cf869213e834a0e4cbc21f190123d28391220c34a0fa86167f2487711d86921a58de6081486711d8cc63338cd633f48632ee8f169228c09201d2461cf447749184751c0e0e621846bf1d68f1511dc4761f1885911dc80a1a5869216584761af870211288667388872137937e5358dee08188065324867165880a1a586928398206219937e532817e6a8486721c906e6a547031a59d421a48696839820620293ae520817621c9b3d1afc6be1c047e71a595a64eb8aa62ad87e6567a45a56547031f2979e21991a22028696036807e06194d62a9870253348675e7880a1a58866491830e535486731f9c251c0e8067dd87011afc5960bd880a1a5869221c886617994d64df8ab22a98dee5b485a61af4867137869103cd06e03c995d0b1c2c64eb48631a582061a4485b1a5873d214c8f689c484f00a8d0d205c696750480b13e8692228816200895529fd87c9201c17e2ac9aa11fccaa22ada5fd1f9df0656947b70bd8e1a22a44fb1a5860d01cc072502416b0bd8d3e05a41d707595a5139c4fa13984ce66a46f31bc97ce1c298051bcc6f61bc97bd1d2c74a580855615697fd1ead8f60ad455f218887a52f40731ea807215747ab4e7a3ee157d24611a8f92157938911aceea1a241933cf857d01bc06e81b87c62b1806e1eaa13901bc7e61d487e61d593c62d78b4e27787e6064846a2058afe202806e5e1446b1f9819221487b60088c022ff8ac6201880a5b5884e1fc842e7928469214c022616484f1f9819200888062028ac62f88bfe3e38ff6210d122526480b2bf806e202482b1f1873d205cac6534480b5d88ae25e047f32b181825be887e5de47e71f987f1201d7ea5e183ce64547f32d38b5e27747e72d78b4e9af89d91edcbfa2d78be22d38a4a27789da3e985911eacc022ff8bfa2d98be2675873e3068ffe0fa81fe43447a749189b222841533008b66709873e0fa8152917814e417477f150976504bc12e723855a1df474b1d296011e8c6461569b8504bc12e152877d14fd08e14f8556782478b423853a6ba477f04b9ae61509a991dccfde3ea8bc60578fc91d2d77215397651cede721569cb11cdc0da7ce471b1539a9d06ede0e06e9e711c0c7025388ab64e147032ac8aaa4e046fb30c8aee15286f9172ca2a1729c9e1568ee51bec5426aa46df100854e1b746db60e854e63446d31d99bca16543731b686d21b283721b7cb4a66346db1b686de0dc90bd1b7cd0a14d99c11b6dbce0dc99911b4c54e150a2551b2dbc614e9bc11abc086884896d1a2c07e709467f57c8052338456f180a23a15b45df3f38c110c0c30219144731ab847215285dd191da5a695854269945df1509aa5176cdca20b851d173cdb634d8e01172ca2a6bf451f3728fc6453851d11cca226bc43a711c847600b83a516cc54e72345af36f802a99245ab3cfa751169d5b23678bba28d80924668dee963442b169842a3628e2a8e28521169ce9a3aa8cfe3dd9745168ce0653b4597491858f2a194b1162c15e36f442b10a8f8d161c24a08144935d68c063f98e2e86688e212445739708fb50cbccfa0cb45471548b29148ced64ba45072e9918513fc43e21644f73f688bd094c09a09444df21c8875130c6fa148437f39f837d12cc44239d8b7512bcf2a3f890768518ed212644973338e950e8cc6a0e842531bb8251124ca7e39044672db87b5118c93e45f8a19095c28e095442b3cb8cfd095d7260958589109e5de2788d963244413397a74d102cbea44c4403342998d0fcc87e21c96610eece5e6a241bf1bb81bd0e2c87a56a40f303c8c2d0dfc83a1dc4377532887a5b7434f531887a5b243370308ac90cbcc0a2964323918805d0bbc0f651d42c75658aae56642873fe85e68398e6236d8d223804283057843e2b283661b44277100888909cc6ea1d942472f1842d08dc15e3ee8fbd075c032520414b) (ReplayFast.packedGroup 6 0xc94a9056caea4ce40bb52c8032597401749180020058f9e01690263a483be08194f202e9421054e4622f940170008f9e40994f236d843e05598d601681523488d5e05680162dd86961b3910d054c002409843239840173808b760058cd1016c0021098df63e79026635a0e617281520168695109c00237d8f9e40994f22918a3a5088de637480023e7902610f98d683985ca20b81561098c9241e83b22f985e9109ce2a363a38a17d41531ce878902ed3ca275405b0008df63e7902653c8a3a31b8a4629094223798dd201681520008c6e409843e3e7815602e83b21a686a606c40bb000859e409843e8398a0e32a8c921098e2a8e286861539f2a73c9a227c79f3602e9d991a1dea267f9cc27ac9d6202e9ec1153c54e6689d1e7459c7e1fc8685172c0021b690b1054e0e606a815220b85c9016c00237d8f9e40994f2508a0e60ef900a8e2805a188a1061a681aa709469b00090263e781560af81b11a5c0021658f3e48c803670a467319c869626a99da14e99fd1a5dea214e9e3519cdeb214e9e4114cccc200c812a58a88ba5a9452f00080da610801d131c0028af9e761319ce5137c00252944cf00084ce72984d266444cf00084c6640442b14b8bd643d43330008fd680980d9019c8fa14a4047000804674040370008f3201980363be8f9d00dc0023cc80669d48db634b8036380a0e603684de1d68595096c00283980da137859622b8fd619e8cba4369c263028ea238a879100dcdee00d4047000825a15385566a840373df8f7200d875a68d87dd00dc002011808a3cc80669d4976a3df874a1868f6a40885160cc8db230483ae00d43330cc92827094333000912a23d822e1d08b35011c0023cc80669d48db61d2976a3df8f6a408867a18686aa0cc842a264a58a709912a23d804608b8b3510ac0020cc8f32019a75236d976a3df874a186867a3da90221aa8e2a1458db23d68c120b48c5a0eba30e13386590cccf7e3dc8c99019c2f60194073000934225092b9019c00234b8f3201c815a3be80960cc97fa0198dae3738dd241381c22b78b028d4a2c1019c75a000859634b8f323be90260198e0283984de03640670008d2e01c8b7639c8f325fe815a37b80650ccc0965db8331056c0022b38eb610f8db62dd40730008efa3cc8ce614c8f7e01c8eb610aa1d101cc07214c8f6a3be8f325d1800237b8e2a87497fa019407314c8f6a37b8f7e0258f3201c800231b8eb605645330008efa0cc8f32409875a000847e83983f2036433334b8db68748e0228e8a463be800210f8532839809619c8dda3a78c0a16583320ec84de32480da648467310f8cde38a8769187cb621c045b3000a2b614e85b1185c0027459f2a1509e41170c2fe43c459b21f90f9157c7be419451f0008b9a20f83ae24844b747c8a1111dcce269243f70aa84690e9d7ba40143934a483f618c8d3901cc15637b81c1008d1f6306400301c80221f287a600042ff157869a53641d72d5a16d060c04a372851e3bb83b2304416b3979249058c7c240a407311d8f8201c8475038c7e609740b353794ba236947101cc0e205880b200882f62f084ae1a588f21f0889a3868dee3738de233f816a1cc86d63928e5a20387fe6d587ea081904a41185c212f8b0e01c872d058c02244e80e3228800102cc00249187b637b80e202c82fe058966a7094163491859902cc6961f082f62f084ae1ed8dee0e4818223c92460d28162075807211a801a59aa72e12d80b10e4d2465b6803241f40b32a3844a49180b20bf834a0c783926a140b358696c659d96ce12288d600c89226b040732a3844a37b82f62f084ae1f080b201c820603c86720e940b32288dee1ed924602c82fe59a859b96195290bfd07e5fb88a218581822aa94862a388560bf893e166a1dd185ca8e491953a5bd91b20e682fe249a5c502cca8e491803256180b25bd96ea5b681ce5b182fe2b640e31a580220bd8bc223c87c218780e23b38cfd0e9ca8e0089a8e0e99062185461f2a3800200894821128dee1ed8fea3679fce20294c618794d11cbca8e112872e19394a9187c61e41f8c8624f9d05202c6962288ef60bd8bc223c81627f287fe35647e7371803204a970623096a5177cb9213d41ef07b9a2a7cf89ae7d141ef07b9a2626d9f4107bc9aa28241eb20b85dd004c1ea00481ed1f4ceca13d47bb77a854a6c4478b53c883a2b5473b3038bf63008bee20d90211c1c71670247032d78ace44246b704a94aa23794dd1a7ca0601746973de84751a4c4fa8f89425197c03253446176c09b1a1c19a71182d62a62096a5180e3a251b45ff17e86b5172dc26690873d15bc7c65e7453f28796a513ed41e00c94550c7c1d6432803213e43170c7831513fd5a652081d68da42eb43284fa10182e913ed4ba12294a9139d52e95e9fc25b6404700883ae23d804613f88490fcc3f213794b1133c202709447722a800111ac01a1a7427736b8f4d096c73a6c4423b287821f1a2807e09d85e631f937e11a9406))) (q (q (ReplayFast.packedGroup 6 0x1683f203640079d8800636482f6362801a00b80f62368db62dd8d9e165818e00780da041869a1a1885a151889e7f384ee3a781a720387161cd418f00b801a03d88da0638006367859653294c65358aaa011957614282fd063c59621c887a217957614296a903dc00600b801a16580f604f9246041887221e95761d14107036810504fd24613f4107299852e20586463c0910e1e388dd03dc0063678d2635d802e006807616582f652094ca53180f649182061128016036979638694d2412893e6f581961c4810503dd4ca04f8bc20018d9e5318076537948200b801a16582f655d94da06380ea03d821e8d481a606694d65e58a120ef91e63c08ef61f08d0623794ba071a13e9868e1e02c418f0019576532813e2f08d9e531801a39285760bb84528a081b68f5a3da15c818d0bbc00a2aaa352535418f17094c6532a3520cc94d6058caaa1a1413f0018d9e531948235d802e006807650780fa04f8d9e531948250780fa0068e4a05882ee002821e2aa8a925358c465334163114808699f413f01d85960bd924600594d65e58aaa386857a23994d1001c02e00685960bd8006491801603687260fc94823868dee112813e15e832a1b29bde6f1855613a9a6a3a4997904fc2f60019246006802e00580da0fc8dce3788bc23a980a338a8e61001d24655d8076058979600185c237d85960dd94d653694de30780a21f094ba1e091fe51c40a301d816255d979600185c21428dea375801a04f80a1058d576165800621e8745040c38a520400737d802e00692460078582036885a13881021b680062198e367a38685051c50a170413f00b85960bd8e2a3dd87760ca894212c80b70e38309001cd124039206482a00a42280b6001a031040cd1215d869a5f684ca4268646476862a403886500bd2463cf957601d859600b80da5e5887a5c0806300c8406204402f3cf810200b8061028c8ea1f2406355d85021708076560821d00bcf3e040a4c2028808e00b801a165813e051828e018414770584d61c481627b1413f660856a1c4816269440633cf957637d859210b810217087ce93080a2023806281b859e165a60e04f9b766d989aa0d3413f04f9c0278d9e420f3925d04fc14647890c240ea68a0639c4e2859c59040e4c2023806281b842e164801a007869a292889e17d814609e86f20db810239288661a180b6285813d040c5f61608a4613a81011bce4c2006873e306820a39a4697267870e1c48a361559a6915ada0a66086f617d44d715a801d126c89e17d89aa1a1445315d92c6194438f1c3870a717430b748885a1c49be501dcfe65188aa63b4849a2878fe63c080761608aae00780da0bd8aa612b8df20c2979e2748c762cb868611486961918df61359e8d01dc2f62a984ae28785c2a138c1a0bd8aa612b8aae3f98df21708b2ea1385960c28f025188e16388979e2748ed22878c761149c262758aca48480761bc838d2b2ce8e65f82c12abce52518430b28787c20c24aa72878bc23f9973a3064aa324a8e223858c092a3cace3378b464844a7f53280325b64a7b0368a3a9e288ad0cbc32e13484ea76d432f7a984da755430b0c28c190b8cc5a0b8422b34f832d000c00208a46fb00086f91cdc0021cd458300085810b2c0020b2440300084011b7c0021b7474b000874929cc00229c41bb00081b90dcc0020dc417f000817d1b4c0021b445a700085a529dc0022da42370008235102c002102418b000818916ac00216a43bb00083b9104c0021044a6700090b1292c0023b9474f000874d291c00232c481b000881928ec0024364a370008b4128bc00228b4a2b0008a6519ec00219e433b0008339007c00200745670008565115c002115472700087250c3c0020c349730008971036c00203642530008251288c0023b741fb00081f9286c00252b4a0b00090a1281c00262449fb00089f926cc0023e7499f0009105264c00240943ab00083a925bc00244d41e300081e1253c00240b49470008d51250c00270a4927000a591247c00290948eb00088e9244c0025da4907000a2cd23ec0028b448e3000a2c5237c00248c48db000a751230c00271a48bf0009d8d22ec00273948ab0008f8d229c00276048a30009b39227c0027c7489b0009e09222c00279b48830009e7921dc0027cb48670009f35216c00273c48570009ce9214c002722484b0009cdd20fc0027364837000999120bc00262a482700098ad205c002648480f0009c3d202c0027c847ff0009e751fcc00275247eb0009ca51f9c00279c47df0009b3d1edc00265747a70009ce11e8c002685479f0009b051dfc002678475b0009bb11d0c0026e2472f0009e0d1c1c00278446db0009e1d1b5c00277746cf00099c11aac0026e7469b0009b4d1a1c0027ca46470009d9917dc00268845eb0009bb9172c0027a0456b15a9c15153d6c600c94c5152c0325ba430300086460c0854a00087a109ccf2e3da827110cc0022d0910242b870501ec00201e879e152877d109d62a) (ReplayFast.packedGroup 6 0x3fb815a040cd9e3f9892a3b48bba9f98aa23ae8cee21840e70408fee4ce80e5040cc7e05680e701d892a3ae86fd034e55e4df40a710086de20d85361b3407b10e843601cd21204f400f839800e2fb8c022fd8c0e01c80362908d323748dee3bf88da05981021ce90220ed83b27098c1a2f98ca202986d20968efa26c40370068036003a0e62908dd237b8e5e3bf8bf63008c0e2fb83b629d80d20364073839843610f806637b8a42397807229d403700d800e3038e5290640370198efe0038a4234c8dd200d88d9019ca4219e40373038bf63008bee0ed816638c8065003ca423bf800e01e8e5e00d407b244874a223406b21f874500de0e63bf800e37b813e01a8c6e00d843e0068d323748e5a394888e34f855e1c0406b16583f211280da216403737b8a42839807a29d888e0368c6e0fc400f3bf8a428398dee0038e5e00d8a76036806a3d080d328e9d660fc406b37b88ad00dc00e397846a0068e5a37b8d322ff8bf22faa05e3bf843e36f8faa176818200e802a2f48f4620ea0e634f801e23c803601aa78616583f2036894101ac01e23ca15e3b1a06a18181221ef950e0da40371af8b063b1401f2eea731003ca422fc8bfe2fa8efe83988da01a800e1c78035003c06a2908efe0f388da19e8d323018bf22ff8bea039833a07a8e3e32a883a1198e2a00780ee05b80a63c3805e0b3800e196a02203440e7236a0e605780377099ffa00d406b2908efe0f3806a03943cf2368e5600740e73bf8a422368bf22ff8bea1c782b901aca420398efe29088da19e8d323018bf22ff8bea839833a07a8e3e20e846638a801e03b816e0298f0e01a805e0b3800e4718c1901bcac601ba0150cbcd9e2ee82f63868dee3738de23a9898a3f4432b29f832a07e41b7459a309058dd6651c9c2630681b60588ff27098c1a07883ce07e832e04f43cf1d18c1a07895423c7953a06d8c3a3f58996211887a224432f06d87c23f5832e4ae94d6537947252e897a0bb933639b94a90cbcfd60cb953a1f18ff20ebd14606f80b90cbc1b604887c23f58032550952225e95322a59336367978e180800a071801a0cb438f53780325c141b75b68a7e424416316581b621c9576058438b3148eae22a432727c8a2506dc1629d88a0e036832600c84060e281fa06d9c5213b8b110e2c0da0bd86862a585a654c41b706d95350c9e7620c9437f04881f9058e762165874621e81620c9c0760c341639d885961d18032101816201d9541058c40600c887a03680ae54d832605881fa1a18a9654c8d9e89e416321e81610c9c0da048816207e40f703d831f27881f909dc2da0b3816d097d54a01f40fb67581f901fca1e09780320c991463088c5e01d822204a813e09d87ce07e8ed2078a84a3f984fa14c831e0cf80fa108807e45682ee2a7837e0368a7a37d94ca27c838a45c846227094d235d88850e2d1161e1877a2cc87e10dfc25e07e83264518c2200c92ba07884fa088812a04f833e108807e45682ee2a7898203ea84a0c782761f385322e486e616d91e647a91ee4458a3245e877a26f86a214192da24f8ae229f8f5e22b8df5097c13e088832609d87ce07e915e03681e2a128fe613e831e09743770738a7d0d3cd6a081433338ba1210cad06a24f865d0c9ca1e9a99da23f88f2a09d87ce0bd842604aa14655d8f8a13c8b3a383813d0bfc0da22742ef15294cd09de84e14fa84e09cc03252f425f03e86465fc85f5094cb7a55f4237122813d088c7be01d41fb49181f9087c7c600141fb5b1854e1e541e31f1807506dc9a2283893e936889d063ce5612641871f9877e26a888905dc4c61fc84e223041032fb83ae4084037303874a24488da19e8036005877228e8e1a29b81763cd800655481868b0827100dcbea2368db63fc8fe60df816e00d8f0e040948a42a84828b082760088525040cff22368fe60df816e3bc8f0e3958c0e2fa874a244919602981020638faa176823688e418f00d874a24488da19e81860c982222c281fa11382b628689b9061cc0e3018bea01281ea808416f3be86d1040c8ae20c843e029867d007c10237ba0e600580da0078a3a5e587c621fa429041ca3a7094103379843e3ce97c63f9876903dc94e23e89b61b7800103bc99a12a8d7100bc01a00b850a0018e4e23a8f0e3be841237d8ffa3f585961f2a7f603ba2820e183821948a2e071a3aa9868a8a337800e1b892422ae81222f781ce13940ef006802e142800639388ea1f28f0e3be82f63688e561048ffa3fc8fd616580f6040892e2a397220949c260af868e18e8ad20d1864100bc0063fe8ff200680ee04180ee00b80063fc85c23fe801a01d8efa1f083861b489d6246825e281816e18b81e1041c5c23c280f728689d503bcdf600b80760018ff21708fd60618ffa16582f639b94d653794ca08794da52f8ab29b080ee5348bb652e402f0018df63fe82f600b873e082a2660068e4e47e82be0ae89528f58c8900bc0063fe8c19001c01a00b8006007e0e637d8dee)) (q (ReplayFast.packedGroup 6 0x4f407b00180422648dea02580823678d8e32b8442249807a10288f60489fc230640830018042264895e37a805a02588da07e88960628cae110843a4d09322249840a22d88f67f0933a2658aaa4799eb27459f5676f82424ae92d64c2808219d85b9062c992236a38a38a813e11483bd026c0321c84043025800601081fa4958d9e3638cb62ee8e3202681333029141026e762325404323689a20108e4a04f809a03d843a13791569d8a19e32540f73928d8a348800631b8096302844634f8b762968ace1ef910e194864e0828919026c006021a3d64b9404323689a222580060258e6238a8e3238d806a021a76203680f61f1813e04c92b2010809a61581ae3798d6a08a88ad03dcc6e17ba67d01ace3238a809601c80f601e863e1ef813e3688d16302806a2968a8e2ec80e105ad15e029c41a5e5409709480960758daa33a8cf233688da3758d6a373904604f84be19483aa07984ce029807225b83721348e561b29cc20f197968d48169025ccf233688da08c825a00f809636b82d606282ce07b81d636a826a246a57109ac20a0ec425b3368cf233a88da08c82d22b48dae31d8ad63c68d15094cdae98b42333748daa236809633c81ee1a986520758cda375904612f41ef2368cea33c8cda0d38dd5075cdaa23681d61ac81e78a0903637741d736a88ea33a8cda33c87be075800234541d733a8cf233681422e285c1064c9e209641871018161026c9a20734053397805101ac1ee0c7405301a8dee4918052058a55e00680520269246064818621c9d6616541c31019685061c09a0068052061892252a94ba23480524918c1a957806a37b94ca4ae813e386832e1f194d207ea4da1658f3e24f844a73d41874ae8b3a01ad246014818601a419754f887e51c419304f800203697f20ba864501ad246026813e014801a957892201a80020368a2a0a997f217a83de191a3a6122952101ac09a0068052491a55e01a813e53794da51c94aa52e97960b941870788c1905ad41e21f9459026d2461f08c1a014d246957816a0fd80020a8805239491523978e5a026801a061803210982ee05681921858a7a24e838e3829e3e1509d0d064ca9e2a581fa532800e2784187899800204f8c7a4ce90d66329a4a2d68b662de835e93189ea36183761fd416b0148e524548e5e026801a95788e229d86fa32192464ce8a7a58a96ea24e8e0a0e34053026801a957858a87482b24918051026e55e0268d3641c41671ad94c9026c1921ca91121ef97e60a9a55e3bf8e5a278807e07e8d3608c8e5e3948436006a38e491852214780e224581ed014c2a60aa8e524548c7a0068e5e396a55e0618b5a2d98b7a0d2816a0658a7636d8dca36f8faa00a816601498f620c8c12276a50202699a6380419729e8eb256e41873ff8dbe1be88e20c08a520bb416b0068e5e957859605a82a64858ffe6928dbe20081e505ac0020ac887208c8a762388c86535414b0bf80da1a68a161a1409b0038df500dde9626b9ea5000c0360008e5a0ed403702680020068e5e00d8e5a09a845e052a4da963819684e802629d80da2eba06a12e414b3968e5e09a801a05a80da16088161a185f626d81fa0758ba209489e9026c0020268e5a4b4409b2258002263898a272801a39784ba09a400309e80020278a420708205000c14a09e8002839818602681c352481c1061c0020ed8e4a0a381fa0a18186029894e0a289aa14d88490a3c0020ed8e563274003036800298381f9052c14a060428b22689aa1cb427f0ad8f6e398427b0b081820a2827a1f9827e1e7427b0a5827a1f7428b1df87a20a287b509bc7560f4426b04f83b60b2826a839914909ac0da16085f61368645079c0da29c4197963802a36f41570ab815505dc5fe189815709a8181053c34a0ec414b052814d054c4c605d88bd053c7e60a4877d052c29a0a387a1004d3c63958e5e004814a0a78a1a04f414b004814e3978e564f18182052829a0a4882e20987fe1df808622c80c24b18bbe04f817610e83825a48abe37fa132079414b397814a1f940133938e563978012052c14a04f40134f187ea20b88261f986aa1ff826e06091fa0af813e05d843a032801287494f215d81563a493a6316878a83988c630640131aa826e2208a521b58a0a0e98e121129226165903e00483d64919d65052ce5639393c61988a1a05284e2202829a0548181052c66239593c628684c639387a621588c20a681820a787421718e4e4f188561e98742294818239588ba05288520658575052c742384921a489a03e40f814a00487ce0f583de20f879a3f98919065d3c61d0a1d253c86224f2883e0f7819654c41534f182aa04f84c60a7824a13888761d688be10e840211288fa165a1d253c81563a481524f2a0e63064403171868215d90de8ed8705063c7e61ff89a6222400306380010f3cae607e43b7278800207e43b38998ec1096c9ae07e423b23689121d2861907ac98607e418308e868905bcbae07e40e701f80e62438076) (ReplayFast.packedGroup 6 0x1fc39a070803e039840601288d207783420f8908249f807e078970501fce0a788404b01f81fa03b823208a80e601283d6056404b039823a012815b261978e183404b039813e122898600f8bbe167815a0e381623b288d6060866e0698a7e05e8d9e56ca76a08680925fc804a2b48aba3878ef26b541a700fa16a0698e0617c423301f81fa116823108ec12a548423303b96ea152823103bc07e44b81f901fd24603b807e08dc1e2039423310195324b5849101fc9a2a0e807e0e340ef49180ee08a419701387c60eb40ef3e480ee00c803e01380a606f85961f180e5058c05234040ef03b80f254888d63e4859e248816227d8df638981960b7823622940ef039840600f8f9201380a606f80ed08ad6ea1528c61039c0e6087d24600f42073c781ef03c80a5073ca9a92c40e749181ce17480e60e341cf49181ce079c04e02941d724c893673441cf174924604a81ce13e41d330f8f521668f61073c2f204f41bb23588d255041a707281d27e582ed064c87e000418b25288a505fc0f2065800105ac0aa350a13a669826e81b41430ad818104ec1ba1ee855614e9aed04cc672000401700f8015041d9ce26989b6672410378e9e3226a99d100dc9e207e8102041803667b410726989b667a4103278810207e408304180821c69b0d041c8a2212855222241037a999f226a9e9903ddffa13e40f3179804d03bc7c616340e35328ab253540db34d900102ddb5a65981926da40a753692461d140a30fc8001025c5120254083155855a72b407300f830a02d81a5013d57637b8072081807255d846a01c8ff255d803e00589fa20a804d01ccff2378957600f805200593c627e87ae400827d013c00616b403f3f580da00f80ee0148072020804e37b8f360e295763738de2028897223c891e3c68cae8a58596001a1e621ca1d210c813e19994a9028c0da00f95763ac859621c8e863f5804e3cd838a37b808205c832e53594d20f394c9013c03e03695760138eb2050404f00f9576036814201c8fd623c803e0208de255d87be41c808253c803e37b8de2373957601c80ee01480da3f5804e12b8ea603880f624585b1020c07203b805200f80da3f5957619e8dce378808234f80a223c95d630a8cfe05084961f188da0ce8c1a40787a9020c03e03b805219e8e1a55d80720368fd63738de234f80a23c580823fa85aa165800636f8bda1a540a300f80ee014867a3868fd655d8dee0368f7e3ac8596001887208e832e53494ca84e85ae07e893e05f407300f8dee2ee8ba69368de255d8bc22d480ee01480a63ac80f202890463c6905a41c86d21ef8f121ab807212f8cde00886e9028cbc20408c1a03c803e3f580a63ac89723788dce55d8bba2f08b5a03b80528f783ee14a80a218898f63c48071040c03e37b8bba2e9a4da55d8bc203b80520368c1a0ca817d03cc0f200f813e37b8bba2e9a4da55d8bc203b80523068376109832a1999e9503ccfd600f80a63ac8a222f08b5203b87ee2a040a700f8dee55d8bba07e8bc22e980ee0368fd6165807600188720be94de52a94d2532a44e02994cd03bc03e55d803e20a82f63868fd6001859606080da21c8dee08194aa03c94d2532832e19a81fa936893e11a9b0d029c356306409b56f954101ac24a70940432ef81f900fc03e01d87be01080e6306406301da84a040807d010c1e200fc0625e587be00f965a010970604e97020368f56018806a46a916a7b399b23f0a64d01ac0424ce80da3f58ba63af979645788f25c0887e37a8dd632b406301080da165970221e9795010c04220480325e54043101979500fcfd608791b602980da457933a00f8fd6001801a37d985601081fa37a8dd63638cad010d70228389a23f5806200f850a010824e006a4da01a933a00180da3d58e627d48e2a3a88cf5010c0060068ba6010a01a1d8406b018803e3f580060068e623758df637a8e2a38d8cae3e69855018c0da5e5806a018915d01ac03e3f58006006850a0108dd601e403f3f58006036816a10f8db600f808222b403f3f5816a10f800636d80ee30287c601a802656e803e00e8bc603f8c1901acfd605a843e00180ee45a87be026801a03684be398863618c806a22b40ef05a843e3f58cde38a810611f409b05a8db610f8fd6001801a04c87ae34d8cae34f8e2a03b809905ac01a062816a3bf93c640491261d391a9062cfd6006804105acfd61d58005041c79204141333f580061f191b605a80d9028c246213842d01ec43634a8079026c5161468fd600180a210d8c0a32b87521ca95ba11b82e1020cd2201ecd8a32b406b3f58006192865a1468e2a38d8cae3928de649592b20739855010c00601087c6201404302588da010899237a80061bb807a02081fa225806a10e915617286da191885a12688ce0a785e901ac042025899237a807a020818a2368896001805a30287c603d8d3e04f901639887be01a8f169628e0638ca3aa2ec8152457809a30640830018d9e3638bba04c843a4558152))))) (q (q (ReplayFast.packedGroup 6 0xa4417728f88d905ac1762364107088882248340ab10381bd01bc2ae2a782b100ae06e1f1806e35080aa43b8436041820200a8502306815605a81e600f80a604f84361ef812a0bc806207d402b140802905bc8fe09a4157061820a066a26608e810e01740fb23d80f9041c06e84e8c4209b40fb08ca3de082a0220d7847901bc0aa350806e05b80f901bc57e1f18c1a04181ae02a8d4210d81b608f81f2338806e31b81ae02a8d42007815610d827e431415778a81fe05541b73778d3d041c7c614040fb03e81b6928a4d642d41031f18125034c31e041810100ac02a034416700a8165038c02a03840b300a80b10b1c02a1c842c300a91190afc02a1db42bb00a8dc50adc02a27142b300a94cd0abc02a53542a700a94b909cc02a532424f00a94d1080c02a50741f700a94dd079c02a52a41bf00a9471064c162093416f05b8b9e06d40733c28f12323807102bc11e02b40073fe8005061c232082823d02bc112017404b142826900ad24600a4033207826900ac032012802900cc0f2029802a061803210181be55080ae06441bf0788029064c7c62a1402b00a8691061c02a1a48186012c7c6597804a00f80f215b81be029418700c81862ea9485061c032101953603c81e609a80320618c4e10192d6107804a029886e0148192130820207d819e08f420309c8339064c966012803e06b820204282a60c599763be81910a9c1ae0a5c1f608f420357e820205581f601741e700c818610192d610780520128c4e37d8296000810a13081e609cc01200541e72368516003831631541930f2880e0f08699012c04a10981e500ac41a10583fe54e82a603c80a600a819209c812a0cf836e008915e0ab42730ff953a0a9836e140827100ac0f20ff953a0a9836e0ac82ba5a1890220795528088c0200a82b50aec2b20db82ba00ac08e021802a0a9802200683390aec0f202982b20a78c3e0ff953a0a9933a0db803e0088bca09a96b60e390ce54242b73b683620a9890231e933a1ef8dba1598a5e3c39e290acc3fe54e82a6105820a03c80a68dc93a604a915e0cf82af09a839e04a82a6082823230f933a00f80620e38486493a61d0a5c0f221f80a5001c0060068bb20588e6236a8e2a3028f16405829634f412f38d812d0aacb5a2de81950a9d62a01294d50a8c232084823d0a7c87e535429b08382390a5cd32065429329088d90a3ce5683980150a2de2a035428702183520d98126066426b49196a61f5826909cc20a8dc426b09a92465a9426b51094be1078269091de2a2e0824605e425b058825909ac26a5a9828609c95250a1c26a8f1427b074800109ae52231280a68d48fd63058bee28787c25ab967209a95261e082790a0c20e0ec411704281160d2820a0ec427f07c83b1080c232080815509ec7c6591426b0d29fca0fa820a245425b07a8195094c212050424f02e81ea069424b07a8a81091c24a4d741b309281b1049c24a04942430928469060c2c2060423f0ae818108ec2be060411b0468181043c10e06042370df818106bc1ae0604233970818106ac1aa06042130848181082c20a06041ff07f8181080c202060420f083818107cc1f2060419b0668181067c19e060410b0428181045c11606041f707d8181014c052060422b10f8429018d22a018417717e8175088c43e19f41bf3d481bd086c5ce10b41fb0ee8411079c04a8e840a303c80a1077c0f20fc41d303c88ad070c0f211f41bb268896906dc9a225d41a727a81f9065c9da07e418b27781f905fc95607e411b04681f905ec9ce07e416336781f9056c95a07e412336681f9043c10e07e411304481f9047c11e07e40ef2e881f9039c98a07e40bb2ee81f9026c2f62dd407f3b88281012c04a1f092463069246012809a9a9804a01f847200c80ba03b407f01f80325ba804a08398ca05696a502ec03202e885e0c3409b029807e00c96ea00f804a0cc812101fc0e6491817a22d809a0e3807e060803e00c804a23b96a63c989e629f8e0a9eb816249b417b01f9246709817a890804905ed246026859e01f8a4e08f838e3828032012818200f881e5a9860a3c9a7ae279926e29f81635d3a46e37d415b1f387be20640e749186ba012407f01f809b088804901fc07e0568c2602681fa491803e8bd91e634191922a780522938e0a29a8a622f380e606d415b491804a1ae92465c1803e012859e05696da03c80a606f8df63c7859607486c249389625a9415b491970602681fa00f804a0fe80ef20796a5026d24602681e5039c5be17585e27aa9dea3709d55026d246039838e02640e749180ee2108f5200f804a039812306f82c5039cf1e382924600f803210183064b580e61238c1903bd246012807e03b8b8e2e1987503bcf1e491803e01289ee0b140e729f952d01fd2460e3a839012d24604f80ee00c9c2601f823a122807e03b8032309823a00f804a039859e078892206e95423b29336842952e07e81225e3817e7e081ae06240ef01f803e039953a08d8195) (ReplayFast.packedGroup 6 0x49e8b1e2c8919e47483da80e4027000801249182ae00c82a60bd827200b804e124802602981f602c8aaa2e487d100bc0120bd80320d2820e011802e045a089004d2460048c1900dc00209c93365428039004c00249182ae00f801205c82f609c803200d80520ac820e011802e899808604b81d5014ca1247a91822aa8c1e0c9403700092460ab82022e58272307803e004817200d82b200589f285591ea4608a2500dc0120bd820e011824a8998086043869d004d246000801200c82a609c80520ab818208f8036072804e029807607d8eca01882b20a8820e0af805a2aa85dd018c00207d82ae00f82a609c804a4cd8236046805a07980b6032403b01781e5004c052004924600dc0020ab8272060823e00380162aa820e0164013491800200d80620ab803e0ac81a20bd8272014818208f81ca012805a00483e600e40630149246018823d00dc05208f803649180630839d65016c2363064037014803637588da37a803249180020ac823e05781ca06082f609c803e0ab804a08d811a3068336338818603380be08a8165012c4b61fe403701480f202988da00c82a6060823e02283360c4831a0b382020938ac200d804a491820e02a82ad012c002012824e05781ca03a82720aca34e5c9803900dc002072827230d8f22027820a08481be0ac89f20e8403349186ba00082720bd92460ab803200d803e014836201881f600e8a124799192341805a0ac89fe0838046024823e899a7ae02185a1016c00209c83fa1fea43e0794047014829900ec0020bd806207d924600f804e0148046064823a0ac82c60828039011c00207d803e0bd810e046828205582b20b1803b38281e500dc002491804e029803e01480c621a875e08d811a05881c2036813e0548c1a611879a099403349180321ae4017000801500bc20e097402708d8191008c0ba096401709c8a960ac400f00080f204e821a011400337d8002090802600380720c780d28398016044800200882f601a814e40d90e207e8cca162402707ba0e600f800e01c800200981de00b818d009c1ee839803e0038072000802600e8036063829e21a8ab618482f601a808e14091e60d2805a341806e079809a04a822607d806605b81d900ec1ee839803e000802f24282ae184806a47a8a3203081ee83982ae308803e92140270038002009803a06c8072438802d023c08e021804501cc072000822214040731f180720288df501cc3861f18f02224a6be01c40d3839850200040cf0418269032c0fa09a40c71f38279030d1fe09a40bf1f3839102dc7ce0b0409f1f38455026c6c209a40971f382b9024c7ce0ad4083528826901fe0e209a407b9e8826901bc0fe09a40672518269017d3a609a405b9188269015e05209a402b1409ffa01a40230478501000c052000401303081f2808805d000c02a00480228398df60038056395802e03681421628001015c03e27e8016162814100acdf60148012008802a236858a08f402b0048dd2379a0e600f802241489fa395802a4384013004805201581ae04890720a34057014801206b8022839800e015803e395a1d204c40573e9828d004c1ae0088052003a1d2000903606b800e008819e83981aa0044003000803614e80d1004c05204f801200d86660794013014801600481d207782f611d8c1a0428321008c05237d8056839800e008805a0c780020948065016c05a0088df6003a0e601580da241804602089a60aa8236158405b0088df60a5827a0368339008d3c6839803e37d805a01b8022074801101bc0121f181dd019c03601b855602d40170368015015cdf6014828e3e9827a0288dd201e402f0118082269890500ac11a05f831d007c01a00a813e06e801e024809e484401f00a801e31b802d007c1ba34c802a02580ca007845e019861d007c1ba05a807e34c801e78a805501fcef23984057015813e06e802a032815205a80f234c801e0338b8203990ee03582921f18145015c02a06e80ca05a8d3200780962de8b7e031838235c828a04980de015809a03b80be236807e19640570e080c61f2837a0da80560b68c0a1d940df0829a5e05540cb06e816a34c801e00a809610e80ca34f817a0378cde12981765a481a62368e6209d805e066810200b41a70078176032969200a809610e8d3e1438fa238783460a2800630640df34c801e05a802a025843a34f817a0328b7612f8ace2e080de06d836505ecb7a2d78d6e033416b34c81ba04f802a0258a1a484843a05a8a3e4b48d6e0718b761b187be1e38732170417700a8ad22b18fa205d40cf2e0824605e80ce43b821297c40ef00a81ba04f92125418d322908a3e15d90ee19380ee05e80bd037cd3282a90ee03b802a025843a2dd8ace06e8b722de8b7e0379ed606987b20a1835a236833612841bb37d81ba34c90ee05841bb06e803e04f802a024809e24b41bb34c802a0858006088849e06e42232ec8f0a323421710f81763c29249027c09e024816907fc216143865506dc50e)) (q (ReplayFast.packedGroup 4 0x46790a600982ae307a1560308b1e2c88f26472a03a0e581ca00a400b00c802e07d821e002a52201e8bee54295520a9400b00c802e087800e479801e3818009007c002293801b03c82c5003c2ae00b81f60bd821e88280c2093950a2ed82a5002c02e07d821e00282a654280c1002d1ea004801a003801e24081fe030800246482720ab8c1e27c80320058042006802e07d8c660bd821e0048f2600281ca80e897e2c88b3e295818a065a23e8a087da3958149002c90257d95fe0e580ae473800a5eb826262e40170008012006800e09c821e49182ae01a8a124799192341803a0ac89f2298801600d403b00b81f60878e3601f822e542a26224082a500dc002087827249182ae28491e6341801201a801a00c802e07d82f60128036072824e020950a0a98dfa57d8beea114037095a775003c002161800d00cc012491850100bc1e2287850200440270bd8005005ce060074013000803209c82a6491803e0ab8c5e30780120db80260ac801627c802e06f803a07d8eca4cd81e6082805e03d80360258f260e5926e4b3a23d00ec1e2004402f00982b249182ae005801200c81e200083d609c89f20ab8c1e317803e0a981f602c8eca01380a63c7974a13d9276) (ReplayFast.packedGroup 3 0x1800200492460384007000802e07d821e00c8006079800a0ac8e0a0068002079827200b81f600481ce467927608782068c288b623280560af400b0008006079803200b81f609c821e49182ae0028a124798d06003400b000821e49182ae09c8032004806a0d281ea280800a8a291e63418006079802e07d800f01387c202982260a9400b07a92460ab8c720bd8b860938022056911d001c01200580060ac924607a813601a400700580120bd800a0018069002c00209c89f2005802e07d8c660878012002926e49d927a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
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
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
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
  have Z362:=zu 7 0 [6,15,39] (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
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
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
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
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1373:=zu 26 0 [24,30,58] (by decide)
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
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1478:=zu 28 0 [30,24,12] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1854:=zu 35 0 [39,43,51] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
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
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  intro h16 h32 h78 h84 h92 h96 h104 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33195 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u16 Z779 16),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1494,(zp false [17,23] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z166,(zb 24 4 (by decide)),Z166,Z166⟩,⟨Z1067,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1067,Z1067⟩,⟨Z1615,(zp false [29,30] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨(R u113 Z2521 113),(zp false [17,30,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,(zb 48 2 (by decide)),Z332,Z332⟩,⟨Z1177,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1177,Z1177⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u118 Z2785 118),(zp false [20,24,51] [] 0 0 (by decide)),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z480,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),Z480,Z480⟩,⟨Z1316,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96),Z1316,Z1316⟩,⟨Z2200,(zp false [5,23,24] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (zp false [29,30,39] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 9 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1514,(zp false [18,20] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.2.1.1.1,(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 29 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1100,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1100,Z1100⟩,⟨Z1748,(zp false [51,57] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk113.1.2.1.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z351,(m.conC 8 (by decide)),Z351,Z351⟩,⟨Z1193,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1193,Z1193⟩,⟨(R u118 Z1988 118),(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2833,(R (zp false [20,39,63] [] 0 0 (by decide)) u104 104),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1343,(zp false [3,30] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 14 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z934,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),Z934,Z934⟩,⟨(R Z1540 u32 32),(zp false [20,29] [40] 1 0 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u16 Z2454 16),(zp false [17,20,23] [] 0 0 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z267,(zb 37 1 (by decide)),Z267,Z267⟩,⟨Z1135,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1135,Z1135⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,9,63] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2653 u56 56) u60 60),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,11] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1225 u32 32) u56 56),(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R Z2044 u104 104),(zp false [5,9,63] [] 0 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2942,(zp false [23,29,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1383 u28 28),(zp false [5,33] [40] 1 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),(zp false [5,57,63] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u118 (zu 61 1 [57,53,29] (by decide)) 118)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 20 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z988,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1585,(zp false [23,51] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨(R u49 Z2505 49),(zp false [17,23,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z298 u78 78),(zb 41 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1157,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Z1157,Z1157⟩,⟨Z1862,(zp false [3,20,29] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1281,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1281,Z1281⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,18,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2991,(zp false [23,54,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp false [9,18] [40] 1 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [9,17,20] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(zl 62 1 [63,60,58,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u16 Z786 16),(zp true [7,35,47] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1498,(zp false [17,29] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨(R u109 Z2328 109),(zp false [9,23,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z176,(zb 25 5 (by decide)),Z176,Z176⟩,⟨Z1072,(zp true [14,22,25] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨(R Z1619 u96 96),(zp false [29,54] [40] 1 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,39,57] [] 0 0 (by decide)) u104 104),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z336,(zb 51 5 (by decide)),Z336,Z336⟩,⟨Z1181,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1181,Z1181⟩,⟨Z1950,(zp false [3,29,33] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R Z2810 u56 56),(zp false [20,29,51] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z488,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),Z488,Z488⟩,⟨Z1326,(zp false [3,5] [46] 0 1 (by decide)),Z1326,Z1326⟩,⟨Z2204,(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),Z2204,Z2204⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z904,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z904,Z904⟩,⟨Z1518,(zp false [18,29] [46] 0 1 (by decide)),Z1518,Z1518⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [9,39,51] [] 0 0 (by decide)) u104 104),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 30 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1107,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1107,Z1107⟩,⟨Z1768,(zp false [3,5,6] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,23,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zb 61 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1197,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1197,Z1197⟩,⟨Z2006,(zp false [3,57,63] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 (R u118 Z2870 118) 120),(zp false [23,24,33] [] 0 0 (by decide)),(R u120 (R u118 Z2870 118) 120),(R u120 (R u118 Z2870 118) 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1347 92),(zp false [3,51] [40] 1 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3158,(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 17 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z958,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1550,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1550,Z1550⟩,⟨(R (R Z2483 u80 80) u104 104),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z272,(zb 38 0 (by decide)),Z272,Z272⟩,⟨(R u118 Z1140 118),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u124 (R u120 Z2665 120) 124),(zp false [18,29,54] [] 0 0 (by decide)),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,28] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u120 Z1231 120),(zp true [26,47,62] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2050,(zp false [5,17,24] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2970 u60 60),(zp false [23,30,63] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,14,21] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1389 92),(zp false [6,17] [40] 1 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 22 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z995,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z995,Z995⟩,⟨Z1589,(zp false [23,63] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z310,(zb 44 0 (by decide)),Z310,Z310⟩,⟨Z1161,(zp true [21,22,25] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1877,(zp false [3,20,51] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u120 (R u118 Z2763 118) 120),(zp false [18,54,63] [] 0 0 (by decide)),(R u120 (R u118 Z2763 118) 120),(R u120 (R u118 Z2763 118) 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1296,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z1296,Z1296⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,18,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [24,29,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z696,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z696,Z696⟩,⟨Z1467,(zp false [9,29] [40] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.1.2.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 10 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z795 16),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1503,(R (zp false [17,39] [40] 1 0 (by decide)) u104 104),Z1503,Z1503⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z185,(zb 26 4 (by decide)),Z185,Z185⟩,⟨Z1090,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z1623 u96 96),(zp false [29,63] [46] 0 1 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [17,57,63] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z343,(m.conC 3 (by decide)),Z343,Z343⟩,⟨Z1185,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1185,Z1185⟩,⟨(R Z1966 u54 54),(zp false [3,29,63] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u120 Z2818 120),(zp false [20,30,51] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1333 u28 28),(zp false [3,17] [46] 0 1 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,24,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z35,(zb 13 1 (by decide)),Z35,Z35⟩,⟨Z908,(zp true [11,35,41] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1526,(zp false [18,51] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,18,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1124,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1124,Z1124⟩,⟨Z1774,(zp false [3,5,30] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.1.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z359,(zb 61 4 (by decide)),Z359,Z359⟩,⟨Z1201,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1201,Z1201⟩,⟨Z2017,(zp false [5,6,24] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 (R Z2891 u104 104) 120),(zp false [23,24,57] [] 0 0 (by decide)),(R u120 (R Z2891 u104 104) 120),(R u120 (R Z2891 u104 104) 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [47,61] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1353,(zp false [5,9] [40] 1 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,33,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3182 u54 54),(R (zp false [39,54,63] [] 0 0 (by decide)) u104 104),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 18 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z979,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [20,63] [40] 1 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z283,(zb 38 4 (by decide)),Z283,Z283⟩,⟨Z1149,(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1149,Z1149⟩,⟨Z1837,(zp false [3,17,63] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2681,(R (zp false [18,30,39] [] 0 0 (by decide)) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z382,(zp true [11,26] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1254,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1254,Z1254⟩,⟨Z2056,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),Z2056,Z2056⟩,⟨(R u124 Z2976 124),(zp false [23,33,63] [] 0 0 (by decide)),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,14,62] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1393 92),(zp false [6,29] [40] 1 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 23 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1002,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R Z1593 u32 32),(zp false [24,29] [46] 0 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z321,(m.conC 4 (by decide)),Z321,Z321⟩,⟨Z1165,(zp true [21,26,28] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R Z1886 u104 104),(zp false [3,23,29] [] 0 0 (by decide)),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 (R u118 Z2771 118) 120),(zp false [20,23,30] [] 0 0 (by decide)),(R u120 (R u118 Z2771 118) 120),(R u120 (R u118 Z2771 118) 120)⟩⟩,⟨⟨Z455,(R (R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84) u96 96),Z455,Z455⟩,⟨Z1304,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1304,Z1304⟩,⟨Z2175,(zp false [5,20,29] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.2,(zp false [24,33,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z750,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z750,Z750⟩,⟨Z1472,(zp false [9,51] [40] 1 0 (by decide)),Z1472,Z1472⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 5 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1507,(zp false [17,54] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,29,39] [] 0 0 (by decide)) u104 104),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 28 2 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1095,Z1095⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [30,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [18,20,30] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z347,(zb 57 3 (by decide)),Z347,Z347⟩,⟨Z1189,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1189,Z1189⟩,⟨(R u118 Z1975 118),(zp false [3,30,54] [] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u120 Z2822 120),(zp false [20,33,51] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1337 92),(zp false [3,23] [46] 0 1 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.1.2.2.1.2.2,(zp false [5,24,63] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [29,51,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 13 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z930 u84 84),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1536,(zp false [18,63] [46] 0 1 (by decide)),Z1536,Z1536⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z247,(zb 35 0 (by decide)),Z247,Z247⟩,⟨(R u118 Z1130 118),(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1780,(zp false [3,6,29] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2626,(R (zp false [18,24,39] [] 0 0 (by decide)) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z363,(zb 62 2 (by decide)),Z363,Z363⟩,⟨Z1213,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1213,Z1213⟩,⟨Z2022,(zp false [5,9,23] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u104 104),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,11,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1372,(zp false [5,23] [40] 1 0 (by decide)),Z1372,Z1372⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,39,57] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u118 (zu 61 1 [63,57,53] (by decide)) 118)⟩⟩,⟨⟨⟨Z88,(zb 20 0 (by decide)),Z88,Z88⟩,⟨(R Z983 u84 84),(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [23,30] [46] 0 1 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 41 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1153,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1153,Z1153⟩,⟨Z1854,(zp false [3,18,51] [] 0 0 (by decide)),Z1854,Z1854⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [18,33,57] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1276,(zp true [28,47,61] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2064,(zp false [5,17,63] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u124 Z2985 124),(R (zp false [23,39,63] [] 0 0 (by decide)) u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1403,(zp false [6,51] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [6,29,51] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 24 0 (by decide)),Z159,Z159⟩,⟨Z1044,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1044,Z1044⟩,⟨Z1611,(zp false [24,51] [46] 0 1 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 47 3 (by decide)),Z328,Z328⟩,⟨Z1173,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1173,Z1173⟩,⟨bk45.1.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 (R u118 Z2775 118) 120),(zp false [20,23,57] [] 0 0 (by decide)),(R u120 (R u118 Z2775 118) 120),(R u120 (R u118 Z2775 118) 120)⟩⟩,⟨⟨Z472,(zp true [22,26] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1312,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z1312,Z1312⟩,⟨Z2180,(zp false [5,20,51] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [24,51,54] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1479,(zp false [17,18] [46] 0 1 (by decide)),Z1479,Z1479⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,18,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u124 (R u120 (zu 63 1 [61,59,55] (by decide)) 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u16 Z781 16),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1495,(zp false [17,24] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨bk109.1.2.1.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z167,(zb 24 5 (by decide)),Z167,Z167⟩,⟨Z1068,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1068,Z1068⟩,⟨Z1616,(zp false [29,33] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨Z2522,(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),Z2522,Z2522⟩⟩,⟨⟨Z333,(zb 51 0 (by decide)),Z333,Z333⟩,⟨Z1178,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1178,Z1178⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,24,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2787,(zp false [20,29,30] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z483,(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),Z483,Z483⟩,⟨Z1317,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96),Z1317,Z1317⟩,⟨Z2201,(zp false [5,23,29] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [29,30,51] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 9 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z883,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z883,Z883⟩,⟨Z1515,(zp false [18,23] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.2.2.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 29 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1101,(zp true [14,38,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1754,(zp false [51,63] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨Z2575,(zp false [18,23,24] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z352,(m.conC 0 (by decide)),Z352,Z352⟩,⟨Z1194,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1194,Z1194⟩,⟨(R u118 Z1989 118),(R (zp false [3,39,63] [] 0 0 (by decide)) u104 104),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2839,(zp false [20,51,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1344 92),(zp false [3,33] [40] 1 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z936,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z936,Z936⟩,⟨(R Z1541 u32 32),(zp false [20,29] [46] 0 1 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u16 Z2455 16),(zp false [17,20,24] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z268,(zb 37 2 (by decide)),Z268,Z268⟩,⟨(R u118 Z1136 118),(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2654 u56 56) u60 60),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1226 u32 32) u56 56),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R Z2046 u104 104),(zp false [5,17,18] [] 0 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2946,(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1385 u28 28),(zp false [5,57] [40] 1 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 20 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z990,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z990,Z990⟩,⟨Z1586,(zp false [23,54] [46] 0 1 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 42 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1158,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1158,Z1158⟩,⟨Z1863,(zp false [3,20,30] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,51,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z406,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z406,Z406⟩,⟨Z1286,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),Z1286,Z1286⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,18,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2997,(zp false [23,57,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp false [9,20] [40] 1 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk45.1.2.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 0 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u16 Z788 16),(zp true [7,35,62] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1499,(zp false [17,30] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨Z2329,(zp false [9,23,63] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z178,(zb 26 0 (by decide)),Z178,Z178⟩,⟨Z1082,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z1620 u96 96),(zp false [29,57] [40] 1 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u104 104),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z340,(zb 54 0 (by decide)),Z340,Z340⟩,⟨Z1182,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1182,Z1182⟩,⟨Z1956,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),Z1956,Z1956⟩,⟨(R u120 Z2815 120),(zp false [20,29,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z489,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),Z489,Z489⟩,⟨Z1327,(zp false [3,6] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨Z2205,(zp false [5,23,51] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u124 Z3099 124),(zp false [29,33,51] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 11 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z905,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z905,Z905⟩,⟨Z1519,(zp false [18,30] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.2.1.2.1.2,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1109,(R (zp true [19,21,62] [] 0 0 (by decide)) u84 84),Z1109,Z1109⟩,⟨Z1770,(zp false [3,5,20] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z356,(m.conC 7 (by decide)),Z356,Z356⟩,⟨Z1198,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1198,Z1198⟩,⟨Z2008,(zp false [5,6,17] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨(R u120 (R u118 Z2877 118) 120),(R (zp false [23,24,39] [] 0 0 (by decide)) u104 104),(R u120 (R u118 Z2877 118) 120),(R u120 (R u118 Z2877 118) 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,61] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1348 92),(zp false [3,51] [46] 0 1 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.1.1.1.1,(zp false [5,30,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3171,(R (zp false [33,39,63] [] 0 0 (by decide)) u104 104),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 17 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z959,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1552,(zp false [20,51] [40] 1 0 (by decide)),Z1552,Z1552⟩,⟨(R Z2484 u80 80),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z273,(zb 38 1 (by decide)),Z273,Z273⟩,⟨(R u118 Z1141 118),(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2666 120),(zp false [18,29,57] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z372,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),Z372,Z372⟩,⟨(R u120 Z1237 120),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2051,(zp false [5,17,29] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2971,(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z618,(zp true [7,14,22] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u92 Z1390 92),(zp false [6,18] [40] 1 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,20,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 62 0 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 22 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z996,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z996,Z996⟩,⟨Z1590,(zp false [23,63] [46] 0 1 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z316,(zb 44 1 (by decide)),Z316,Z316⟩,⟨Z1162,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z1162,Z1162⟩,⟨Z1879,(zp false [3,20,54] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 (R u118 Z2764 118) 120),(zp false [18,57,63] [] 0 0 (by decide)),(R u120 (R u118 Z2764 118) 120),(R u120 (R u118 Z2764 118) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1299,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1299,Z1299⟩,⟨Z2155,(zp false [5,18,63] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [24,29,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z724,(zp true [7,22,47] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1468,(zp false [9,29] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.sepC 63 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1504,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),Z1504,Z1504⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 26 5 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1091,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1091,Z1091⟩,⟨Z1624,(zp false [30,51] [40] 1 0 (by decide)),Z1624,Z1624⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z344,(zb 54 4 (by decide)),Z344,Z344⟩,⟨Z1186,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z1967 u54 54),(zp false [3,30,33] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u120 Z2819 120),(zp false [20,30,57] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1334 92),(zp false [3,18] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u104 104),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u104 104),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 13 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z926,(zp true [11,35,47] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1527,(zp false [18,51] [46] 0 1 (by decide)),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,18,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u118 Z1125 118),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1775,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z1775,Z1775⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z360,(zb 62 0 (by decide)),Z360,Z360⟩,⟨Z1202,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1202,Z1202⟩,⟨Z2018,(zp false [5,6,29] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2893,(zp false [23,24,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1358,(zp false [5,17] [40] 1 0 (by decide)),Z1358,Z1358⟩,⟨bk107.1.2.2.1.1,(zp false [5,33,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3183 u54 54),(R (zp false [39,57,63] [] 0 0 (by decide)) u104 104),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 18 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z980,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨(R Z1567 u96 96),(zp false [23,24] [46] 0 1 (by decide)),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨bk49.1.1.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z285,(zb 38 5 (by decide)),Z285,Z285⟩,⟨Z1150,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1150,Z1150⟩,⟨Z1849,(zp false [3,18,23] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.2.1.2.1,(zp false [18,30,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z385,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),Z385,Z385⟩,⟨Z1255,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1255,Z1255⟩,⟨Z2058,(zp false [5,17,51] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2979,(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),Z2979,Z2979⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1394 92),(zp false [6,30] [40] 1 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [6,24,29] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 23 2 (by decide)),Z139,Z139⟩,⟨Z1005,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R Z1596 u32 32),(zp false [24,30] [40] 1 0 (by decide)),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk113.1.1.2.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z323,(zb 47 0 (by decide)),Z323,Z323⟩,⟨Z1166,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1166,Z1166⟩,⟨Z1887,(zp false [3,23,30] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 (R u118 Z2772 118) 120),(zp false [20,23,33] [] 0 0 (by decide)),(R u120 (R u118 Z2772 118) 120),(R u120 (R u118 Z2772 118) 120)⟩⟩,⟨⟨Z459,(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96),Z459,Z459⟩,⟨Z1305,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1305,Z1305⟩,⟨Z2176,(zp false [5,20,30] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [24,39,51] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z767,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z767,Z767⟩,⟨Z1473,(zp false [9,54] [40] 1 0 (by decide)),Z1473,Z1473⟩,⟨bk109.1.2.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u124 (R u120 (zu 63 1 [62,59,55] (by decide)) 120) 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 5 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1509,(zp false [17,57] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 28 4 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1096,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [33,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [18,20,39] [] 0 0 (by decide)) u104 104),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z348,(zb 57 4 (by decide)),Z348,Z348⟩,⟨Z1190,(zp true [22,35,38] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1976,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z1976,Z1976⟩,⟨(R u120 Z2823 120),(zp false [20,33,63] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1339,(zp false [3,24] [40] 1 0 (by decide)),Z1339,Z1339⟩,⟨bk43.1.2.2.1.1,(zp false [5,29,30] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [29,54,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 14 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z931 u84 84),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1537,(zp false [20,23] [40] 1 0 (by decide)),Z1537,Z1537⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z261,(zb 35 1 (by decide)),Z261,Z261⟩,⟨(R u118 Z1131 118),(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1781,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z1781,Z1781⟩,⟨Z2628,(zp false [18,24,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),(zb 62 3 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1222 u32 32),(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2035,(zp false [5,9,29] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z589 u28 28),(zp true [7,11,62] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1373,(zp false [5,23] [46] 0 1 (by decide)),Z1373,Z1373⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u104 104),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z984 u84 84),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1572,(zp false [23,33] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 41 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1154,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1154,Z1154⟩,⟨Z1856,(zp false [3,18,54] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨(R Z402 u104 104),(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1278,(zp true [28,47,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2067,(zp false [5,18,23] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u124 Z2986 124),(zp false [23,51,57] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1412,(zp false [6,54] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 24 1 (by decide)),Z160,Z160⟩,⟨Z1063,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1063,Z1063⟩,⟨Z1612,(zp false [24,54] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,30,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z329,(zb 47 4 (by decide)),Z329,Z329⟩,⟨Z1174,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1174,Z1174⟩,⟨bk109.1.1.2.1.1,(zp false [3,23,54] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 (R u118 Z2776 118) 120),(zp false [20,23,63] [] 0 0 (by decide)),(R u120 (R u118 Z2776 118) 120),(R u120 (R u118 Z2776 118) 120)⟩⟩,⟨⟨Z474,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),Z474,Z474⟩,⟨Z1313,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),Z1313,Z1313⟩,⟨Z2196,(zp false [5,20,54] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [24,51,57] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1489,(zp false [17,20] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.1.1.2,(zp false [9,20,23] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u124 (zu 63 1 [61,59,47] (by decide)) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 0 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u16 Z782 16),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1496,(zp false [17,29] [40] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk109.1.2.1.1.2,(zp false [9,23,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z172,(zb 25 2 (by decide)),Z172,Z172⟩,⟨Z1070,(zp true [14,21,25] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1617,(R (zp false [29,39] [40] 1 0 (by decide)) u104 104),Z1617,Z1617⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z334,(zb 51 1 (by decide)),Z334,Z334⟩,⟨Z1179,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1179,Z1179⟩,⟨Z1939,(zp false [3,24,63] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2807,(zp false [20,29,33] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z484,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),Z484,Z484⟩,⟨Z1324,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),Z1324,Z1324⟩,⟨Z2202,(zp false [5,23,30] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [29,30,57] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 9 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z894,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z894,Z894⟩,⟨Z1516,(zp false [18,24] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk109.2.2.1.1.2,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 30 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1103,(zp true [14,41,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1755,(zp false [54,57] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z353,(m.conC 1 (by decide)),Z353,Z353⟩,⟨Z1195,(zp true [25,28,47] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R Z1991 u104 104),(zp false [3,51,54] [] 0 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 (R u118 Z2867 118) 120),(zp false [20,54,57] [] 0 0 (by decide)),(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1345 92),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2225 43),(zp false [5,29,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.1,(R (zp false [30,39,57] [] 0 0 (by decide)) u104 104),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z941,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z941,Z941⟩,⟨Z1544,(zp false [20,30] [40] 1 0 (by decide)),Z1544,Z1544⟩,⟨Z2456,(zp false [17,20,29] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨Z269,(zb 37 3 (by decide)),Z269,Z269⟩,⟨(R u118 Z1137 118),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z369,(zp true [7,14] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R (R Z1227 u32 32) u56 56),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R Z2047 u104 104),(zp false [5,17,20] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2965,(zp false [23,30,54] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1387 92),(zp false [5,63] [46] 0 1 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u118 (zu 61 1 [53,45,29] (by decide)) 118)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 21 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z992,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z992,Z992⟩,⟨Z1587,(zp false [23,57] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z300,(zb 42 1 (by decide)),Z300,Z300⟩,⟨Z1159,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1159,Z1159⟩,⟨Z1866,(zp false [3,20,33] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1287,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),Z1287,Z1287⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,18,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [9,23] [40] 1 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u16 Z790 16),(zp true [7,38,62] [] 0 0 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1500,(zp false [17,30] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z180,(zb 26 1 (by decide)),Z180,Z180⟩,⟨Z1083,(zp true [14,22,47] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R Z1621 u96 96),(zp false [29,63] [40] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z341,(zb 54 1 (by decide)),Z341,Z341⟩,⟨Z1183,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1183,Z1183⟩,⟨(R Z1964 u54 54),(zp false [3,29,51] [] 0 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u120 Z2816 120),(zp false [20,29,57] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z495,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),Z495,Z495⟩,⟨(R Z1329 u28 28),(zp false [3,9] [40] 1 0 (by decide)),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2206,(zp false [5,23,57] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3105,(zp false [29,33,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 11 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z906,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z906,Z906⟩,⟨Z1524,(zp false [18,33] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨(R Z2381 u78 78),(R (zp false [9,39,63] [] 0 0 (by decide)) u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 11 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1112,(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),Z1112,Z1112⟩,⟨Z1771,(zp false [3,5,23] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z357,(zb 61 2 (by decide)),Z357,Z357⟩,⟨Z1199,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1199,Z1199⟩,⟨Z2012,(zp false [5,6,20] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R u120 (R u118 Z2879 118) 120),(zp false [23,24,51] [] 0 0 (by decide)),(R u120 (R u118 Z2879 118) 120),(R u120 (R u118 Z2879 118) 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [38,47] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1349 92),(zp false [3,54] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3179 u54 54),(zp false [33,51,57] [] 0 0 (by decide)),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 17 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z960,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1554,(zp false [20,54] [40] 1 0 (by decide)),Z1554,Z1554⟩,⟨(R (R Z2485 u80 80) u104 104),(zp false [17,20,54] [] 0 0 (by decide)),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z276,(zb 38 2 (by decide)),Z276,Z276⟩,⟨Z1142,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1142,Z1142⟩,⟨bk107.1.2.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u124 Z2668 124),(zp false [18,29,63] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u120 Z1243 120),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2053,(zp false [5,17,30] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u124 Z2973 124),(zp false [23,33,51] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,14,26] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1391 92),(zp false [6,20] [40] 1 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 22 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z999,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z999,Z999⟩,⟨Z1591,(zp false [24,29] [40] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z319,(zb 44 2 (by decide)),Z319,Z319⟩,⟨Z1163,(zp true [21,22,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R Z1884 u104 104),(zp false [3,20,63] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u118 Z2769 118),(zp false [20,23,24] [] 0 0 (by decide)),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1301,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96),Z1301,Z1301⟩,⟨Z2171,(zp false [5,20,23] [] 0 0 (by decide)),Z2171,Z2171⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [24,29,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u16 Z726 16),(zp true [7,22,61] [] 0 0 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1469,(zp false [9,30] [40] 1 0 (by decide)),Z1469,Z1469⟩,⟨(R u45 Z2312 45),(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 63 0 [62,61,47] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1505,(zp false [17,51] [40] 1 0 (by decide)),Z1505,Z1505⟩,⟨bk45.2.1.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z189,(zb 28 0 (by decide)),Z189,Z189⟩,⟨Z1093,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1093,Z1093⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [30,51] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z345,(zb 54 5 (by decide)),Z345,Z345⟩,⟨Z1187,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1187,Z1187⟩,⟨(R Z1968 u54 54),(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u120 Z2820 120),(zp false [20,30,63] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1335 92),(zp false [3,20] [40] 1 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,24,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u104 104),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 13 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z927,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1528,(zp false [18,57] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,18,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 33 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u118 Z1128 118),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1778,(zp false [3,5,54] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z361 16),(m.conC 6 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1204,(zp true [25,37,41] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2020,(zp false [5,9,17] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk49.2.2.2.1.1,(zp false [23,29,30] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z559,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),Z559,Z559⟩,⟨Z1360,(zp false [5,17] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u118 Z3189 118),(zp false [51,54,57] [] 0 0 (by decide)),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 18 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z981,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z981,Z981⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [23,29] [40] 1 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z286,(zb 39 4 (by decide)),Z286,Z286⟩,⟨Z1151,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1151,Z1151⟩,⟨Z1850,(zp false [3,18,29] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (zp false [18,33,39] [] 0 0 (by decide)) u104 104),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z391,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),Z391,Z391⟩,⟨Z1260,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1260,Z1260⟩,⟨Z2060,(zp false [5,17,54] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u124 Z2983 124),(R (zp false [23,39,54] [] 0 0 (by decide)) u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1395 92),(zp false [6,33] [40] 1 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.2.1.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 23 4 (by decide)),Z141,Z141⟩,⟨Z1008,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1609,(R (zp false [24,39] [40] 1 0 (by decide)) u104 104),Z1609,Z1609⟩,⟨bk113.1.2.1.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z324,(zb 47 1 (by decide)),Z324,Z324⟩,⟨Z1167,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z1888 u104 104),(zp false [3,23,33] [] 0 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 (R u118 Z2773 118) 120),(R (zp false [20,23,39] [] 0 0 (by decide)) u104 104),(R u120 (R u118 Z2773 118) 120),(R u120 (R u118 Z2773 118) 120)⟩⟩,⟨⟨Z463,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),Z463,Z463⟩,⟨Z1306,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),Z1306,Z1306⟩,⟨Z2177,(zp false [5,20,33] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [24,39,57] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,26,62] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1477,(zp false [9,57] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.1.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 5 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1510,(zp false [17,63] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨bk45.2.1.2.1.1,(zp false [9,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 29 0 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1097,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1097,Z1097⟩,⟨Z1731,(R (zp false [39,57] [46] 0 1 (by decide)) u104 104),Z1731,Z1731⟩,⟨bk113.2.1.1.1.1,(zp false [18,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z349,(zb 57 5 (by decide)),Z349,Z349⟩,⟨Z1191,(zp true [22,35,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R u118 Z1979 118),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2828,(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z512,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96),Z512,Z512⟩,⟨Z1340,(zp false [3,29] [40] 1 0 (by decide)),Z1340,Z1340⟩,⟨bk43.2.1.1.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [29,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 14 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z932 u84 84),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1538,(zp false [20,23] [46] 0 1 (by decide)),Z1538,Z1538⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,18,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z262,(zb 35 2 (by decide)),Z262,Z262⟩,⟨Z1132,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1132,Z1132⟩,⟨Z1782,(zp false [3,9,17] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R (R Z2650 u56 56) u60 60),(zp false [18,24,54] [] 0 0 (by decide)),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z365,(zb 62 4 (by decide)),Z365,Z365⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2041,(zp false [5,9,30] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,29,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z593,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z593,Z593⟩,⟨(R Z1381 u28 28),(zp false [5,29] [40] 1 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u118 (zu 61 1 [63,53,29] (by decide)) 118)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z985 u84 84),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1583,(R (zp false [23,39] [40] 0 0 (by decide)) u104 104),Z1583,Z1583⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,23,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z296,(zb 41 3 (by decide)),Z296,Z296⟩,⟨Z1155,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1155,Z1155⟩,⟨Z1858,(zp false [3,18,63] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,39,57] [] 0 0 (by decide)) u104 104),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1279,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),Z1279,Z1279⟩,⟨(R Z2072 u56 56),(zp false [5,18,24] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u124 Z2987 124),(zp false [23,51,63] [] 0 0 (by decide)),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1442 92),(zp false [6,57] [40] 1 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [6,29,63] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 24 2 (by decide)),Z161,Z161⟩,⟨Z1064,(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1064,Z1064⟩,⟨Z1613,(zp false [24,57] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [17,30,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z330,(m.conC 10 (by decide)),Z330,Z330⟩,⟨Z1175,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1175,Z1175⟩,⟨bk109.1.1.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u118 Z2778 118),(zp false [20,24,29] [] 0 0 (by decide)),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z475,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),Z475,Z475⟩,⟨Z1314,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),Z1314,Z1314⟩,⟨Z2197,(zp false [5,20,57] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [24,57,63] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z776,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z776,Z776⟩,⟨Z1490,(zp false [17,20] [46] 0 1 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u124 (R u120 (zu 63 1 [59,55,47] (by decide)) 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(m.conC 2 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u16 Z784 16),(zp true [7,35,37] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1497,(zp false [17,29] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z174,(zb 25 4 (by decide)),Z174,Z174⟩,⟨Z1071,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z1071,Z1071⟩,⟨Z1618,(zp false [29,51] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,39,54] [] 0 0 (by decide)) u104 104),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z335,(zb 51 4 (by decide)),Z335,Z335⟩,⟨Z1180,(zp true [22,25,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1943,(zp false [3,29,30] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2809 u56 56),(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z485,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),Z485,Z485⟩,⟨Z1325,(zp false [17] [40,46] 1 0 (by decide)),Z1325,Z1325⟩,⟨Z2203,(zp false [5,23,33] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [29,30,63] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 9 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z898,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z898,Z898⟩,⟨Z1517,(zp false [18,29] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.2.1.2.2.1,(zp false [9,33,63] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 30 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1106,(zp true [14,47,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1756,(zp false [54,63] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,23,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z354,(zb 61 0 (by decide)),Z354,Z354⟩,⟨Z1196,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1196,Z1196⟩,⟨Z1996,(zp false [3,51,57] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 (R u118 Z2868 118) 120),(zp false [23,24,29] [] 0 0 (by decide)),(R u120 (R u118 Z2868 118) 120),(R u120 (R u118 Z2868 118) 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1346 92),(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,29,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3153,(zp false [30,54,57] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 17 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z957,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z957,Z957⟩,⟨(R Z1545 u32 32),(zp false [20,33] [40] 1 0 (by decide)),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R Z2482 u104 104),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z270,(zb 37 4 (by decide)),Z270,Z270⟩,⟨(R u118 Z1139 118),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2660 120),(zp false [18,29,51] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1230,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1230,Z1230⟩,⟨Z2048,(zp false [5,17,23] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2968 u60 60),(zp false [23,30,57] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1388 92),(zp false [6,9] [40] 1 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.2.1.1,(zp false [6,17,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 22 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z993,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z993,Z993⟩,⟨Z1588,(zp false [23,57] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z307,(zb 42 2 (by decide)),Z307,Z307⟩,⟨Z1160,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1160,Z1160⟩,⟨Z1867,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z1867,Z1867⟩,⟨(R u120 (R u118 Z2762 118) 120),(zp false [18,54,57] [] 0 0 (by decide)),(R u120 (R u118 Z2762 118) 120),(R u120 (R u118 Z2762 118) 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1293,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,18,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [24,29,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z688,(zp true [7,22,26] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1466,(zp false [9,24] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(m.conC 5 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u16 Z792 16),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1501,(zp false [17,33] [40] 1 0 (by decide)),Z1501,Z1501⟩,⟨bk45.2.2.1.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z182,(zb 26 2 (by decide)),Z182,Z182⟩,⟨Z1089,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1089,Z1089⟩,⟨(R Z1622 u96 96),(zp false [29,63] [40] 1 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,54,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z342,(zb 54 2 (by decide)),Z342,Z342⟩,⟨Z1184,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1184,Z1184⟩,⟨Z1965,(zp false [3,29,54] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 Z2817 120),(zp false [20,29,63] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z500,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),Z500,Z500⟩,⟨(R Z1330 u28 28),(zp false [3,17] [40] 1 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.1.2.2.2.2.1,(zp false [5,23,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [29,33,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 13 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z907,Z907⟩,⟨Z1525,(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),Z1525,Z1525⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,57,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1121 u54 54),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1772,(zp false [3,5,29] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.1.1,(zp false [18,23,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 61 3 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1200,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1200,Z1200⟩,⟨Z2015,(zp false [5,6,23] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R u120 (R u118 Z2881 118) 120),(zp false [23,24,54] [] 0 0 (by decide)),(R u120 (R u118 Z2881 118) 120),(R u120 (R u118 Z2881 118) 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [41,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1352,(zp false [3,57] [40] 1 0 (by decide)),Z1352,Z1352⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,33,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3181,(R (zp false [39,51,57] [] 0 0 (by decide)) u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z962,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z962,Z962⟩,⟨Z1563,(zp false [20,57] [40] 1 0 (by decide)),Z1563,Z1563⟩,⟨(R (R Z2486 u80 80) u104 104),(zp false [17,20,63] [] 0 0 (by decide)),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z277,(zb 38 3 (by decide)),Z277,Z277⟩,⟨Z1148,(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1148,Z1148⟩,⟨Z1833,(zp false [3,17,54] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u124 (R u120 Z2671 120) 124),(zp false [18,30,33] [] 0 0 (by decide)),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z380,(zp true [11,22] [32] 0 1 (by decide)),Z380,Z380⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2054,(zp false [5,17,33] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u124 Z2975 124),(zp false [23,33,57] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1392 92),(zp false [6,24] [40] 1 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.2.1.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 23 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1001,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1001,Z1001⟩,⟨Z1592,(zp false [24,29] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z320,(zb 44 4 (by decide)),Z320,Z320⟩,⟨Z1164,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z1885 u104 104),(zp false [3,23,24] [] 0 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u118 Z2770 118),(zp false [20,23,29] [] 0 0 (by decide)),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [19,22] [32] 0 0 (by decide)) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1302,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),Z1302,Z1302⟩,⟨Z2174,(zp false [5,20,24] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨bk107.2.2.2.1.1,(zp false [24,30,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,22,62] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,(R (zp false [9,39] [46] 0 1 (by decide)) u104 104),Z1471,Z1471⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,17,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u124 (zu 63 1 [62,61,59] (by decide)) 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 5 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1506,(zp false [17,51] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 28 1 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1094,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1094,Z1094⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [30,54] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [18,20,29] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z346,(m.conC 9 (by decide)),Z346,Z346⟩,⟨Z1188,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1188,Z1188⟩,⟨(R Z1969 u54 54),(zp false [3,30,51] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u120 Z2821 120),(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z509,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),Z509,Z509⟩,⟨(R u92 Z1336 92),(zp false [3,23] [40] 1 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,24,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 13 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z929,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1529,(zp false [18,63] [40] 1 0 (by decide)),Z1529,Z1529⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,18,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z244,(zb 33 5 (by decide)),Z244,Z244⟩,⟨Z1129,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1129,Z1129⟩,⟨Z1779,(zp false [3,6,23] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,24,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zb 62 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1207,(zp true [25,47,61] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2021,(zp false [5,9,20] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.1.2.2,(zp false [23,29,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z565,(zp true [7,11,47] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1371,(zp false [5,20] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u104 104),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u118 (zu 61 1 [60,53,29] (by decide)) 118)⟩⟩,⟨⟨⟨Z87,(zb 18 4 (by decide)),Z87,Z87⟩,⟨Z982,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [23,29] [46] 0 1 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk49.1.1.1.1.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z289,(zb 41 0 (by decide)),Z289,Z289⟩,⟨Z1152,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1152,Z1152⟩,⟨Z1853,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z1853,Z1853⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [18,33,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [11,35] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1275,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1275,Z1275⟩,⟨Z2062,(zp false [5,17,57] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u124 Z2984 124),(R (zp false [23,39,57] [] 0 0 (by decide)) u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1397,(R (zp false [6,39] [40] 0 0 (by decide)) u104 104),Z1397,Z1397⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 23 5 (by decide)),Z158,Z158⟩,⟨Z1042,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1042,Z1042⟩,⟨Z1610,(zp false [24,51] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z325,(zb 47 2 (by decide)),Z325,Z325⟩,⟨Z1168,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1168,Z1168⟩,⟨(R Z1889 u104 104),(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 (R u118 Z2774 118) 120),(zp false [20,23,51] [] 0 0 (by decide)),(R u120 (R u118 Z2774 118) 120),(R u120 (R u118 Z2774 118) 120)⟩⟩,⟨⟨Z471,(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),Z471,Z471⟩,⟨Z1307,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96),Z1307,Z1307⟩,⟨Z2178,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [24,39,63] [] 0 0 (by decide)) u104 104),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1478,(zp false [17,18] [40] 1 0 (by decide)),Z1478,Z1478⟩,⟨bk109.1.2.2.1.2,(zp false [9,18,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u120 (zu 63 1 [62,55,47] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 6 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1513,(zp false [17,63] [46] 0 1 (by decide)),Z1513,Z1513⟩,⟨bk45.2.2.1.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 29 2 (by decide)),Z194,Z194⟩,⟨Z1098,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1098,Z1098⟩,⟨Z1742,(zp false [51,57] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,20,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z350,(m.conC 2 (by decide)),Z350,Z350⟩,⟨Z1192,(zp true [22,47,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R u118 Z1986 118),(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2831,(R (zp false [20,39,54] [] 0 0 (by decide)) u104 104),Z2831,Z2831⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1342,(zp false [3,29] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 14 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z933 u84 84),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1539,(zp false [20,24] [40] 1 0 (by decide)),Z1539,Z1539⟩,⟨Z2435,(zp false [17,18,63] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z263,(zb 37 0 (by decide)),Z263,Z263⟩,⟨(R u118 Z1134 118),(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1784,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z1784,Z1784⟩,⟨(R Z2651 u56 56),(zp false [18,24,63] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,(zb 62 5 (by decide)),Z366,Z366⟩,⟨(R Z1224 u56 56),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z2043 u104 104),(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1382 u28 28),(zp false [5,29] [46] 0 1 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,51,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u118 (zu 61 1 [57,53,45] (by decide)) 118)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 20 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z986 u84 84),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1584,(zp false [23,51] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 41 4 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1156,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1156,Z1156⟩,⟨Z1859,(zp false [3,20,23] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,39,63] [] 0 0 (by decide)) u104 104),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1280,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z1280,Z1280⟩,⟨Z2102,(zp false [5,18,29] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R u124 Z2988 124),(zp false [23,54,57] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z676,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z676,Z676⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp false [9,17] [40] 1 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 24 3 (by decide)),Z164,Z164⟩,⟨Z1065,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1065,Z1065⟩,⟨Z1614,(zp false [29,30] [40] 1 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.1.1.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z331,(zb 48 1 (by decide)),Z331,Z331⟩,⟨Z1176,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1176,Z1176⟩,⟨bk109.1.1.2.1.2,(zp false [3,23,63] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u118 Z2780 118),(R (zp false [20,24,39] [] 0 0 (by decide)) u104 104),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z478,(zp true [22,35] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1315,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),Z1315,Z1315⟩,⟨Z2199,(zp false [5,20,63] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨(R u124 Z3092 124),(zp false [29,30,33] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1493,(zp false [17,23] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,20,39] [] 0 0 (by decide)) u104 104),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
