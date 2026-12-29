import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33327 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220441) (lf 9020142172272688) (lf 3589)) (node (lf 25440785) (lf 10878088920088) (lf 25440785) (lf 25440785)) (node (lf 16793237021) (lf 14522126978062) (lf 16793237021) (lf 16793237021)) (node (lf 118501) (lf 9018488072980492) (lf 118501) (lf 118501))) (node (node (lf 4758337233296296964) (lf 205117) (lf 17624968783980) (lf 4758337233296296964)) (node (lf 8200149547) (lf 17344721098780) (lf 8200149547) (lf 8200149547)) (node (lf 54366919) (lf 14523743888422) (lf 54366919) (lf 54366919)) (node (lf 65920747) (lf 9020275047824398) (lf 65920747) (lf 65920747))) (node (node (lf 4865508142411944966) (lf 209263) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589010449) (lf 28499290156) (lf 6589010449) (lf 6589010449)) (node (lf 54365839) (lf 16385215355964) (lf 54365839) (lf 54365839)) (node (lf 34021435061) (lf 8385310030842916) (lf 34021435061) (lf 34021435061))) (node (node (lf 12389946041476) (lf 99886) (lf 12389946041476) (lf 12389946041476)) (node (lf 64318101) (lf 33875359816) (lf 64318101) (lf 64318101)) (node (lf 23368217) (lf 9018487536109576) (lf 23368217) (lf 23368217)) (node (lf 34560404157) (lf 8175028698899494) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 99979) (lf 197927) (lf 8386823738390578) (lf 99979)) (node (lf 5263726381305709572) (lf 34131213336) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33872505004) (lf 17620543275022) (lf 33872505004) (lf 33872505004)) (node (lf 30724709) (lf 11701129860108) (lf 30724709) (lf 30724709))) (node (node (lf 3938827) (lf 206155) (lf 3938827) (lf 3938827)) (node (lf 14645746213) (lf 41442334) (lf 14645746213) (lf 14645746213)) (node (lf 61182663) (lf 14523476500522) (lf 61182663) (lf 61182663)) (node (lf 122479) (lf 6626089265810452) (lf 122479) (lf 122479))) (node (node (lf 2285640201) (lf 213919) (lf 2285640201) (lf 2285640201)) (node (lf 90768) (lf 54041646) (lf 90768) (lf 90768)) (node (lf 109267) (lf 28371376196) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 12116667949092) (lf 66973427) (lf 66973427))) (node (node (lf 48049799) (lf 55658068) (lf 48049799) (lf 48049799)) (node (lf 48064167) (lf 66649184) (lf 48064167) (lf 48064167)) (node (lf 113363) (lf 6626774849970184) (lf 113363) (lf 113363)) (node (lf 34560931519) (lf 8598478117701670) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 39129733) (lf 219437) (lf 9020281221839932) (lf 39129733)) (node (lf 15829951136902) (lf 33855393820) (lf 15829951136902) (lf 15829951136902)) (node (lf 25684438174) (lf 16385204870164) (lf 25684438174) (lf 25684438174)) (node (lf 118375) (lf 6909074999375884) (lf 118375) (lf 118375))) (node (node (lf 72205) (lf 221525) (lf 72205) (lf 72205)) (node (lf 12942929384612) (lf 45111336) (lf 12942929384612) (lf 12942929384612)) (node (lf 54368971) (lf 14525088692272) (lf 54368971) (lf 54368971)) (node (lf 15195757161) (lf 8597101312237588) (lf 15195757161) (lf 15195757161))) (node (node (lf 46473871) (lf 42803216) (lf 46473871) (lf 46473871)) (node (lf 8527149196461202) (lf 26890768436) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8599858840176788) (lf 16799551514734) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17625267687640) (lf 13078740630564) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 41760403) (lf 10464695169040) (lf 41760403) (lf 41760403)) (node (lf 8471737899) (lf 14523467587592) (lf 8471737899) (lf 8471737899)) (node (lf 25475669) (lf 8597924335351816) (lf 25475669) (lf 25475669)) (node (lf 199939) (lf 8385998030921770) (lf 199939) (lf 199939)))) (node (node (node (lf 39654023) (lf 211253) (lf 9023167708319806) (lf 39654023)) (node (lf 7931188747) (lf 47737884) (lf 7931188747) (lf 7931188747)) (node (lf 28642218693) (lf 14526159292452) (lf 28642218693) (lf 28642218693)) (node (lf 15194181161) (lf 6625951021549582) (lf 15194181161) (lf 15194181161))) (node (node (lf 27552717451) (lf 197987) (lf 27552717451) (lf 27552717451)) (node (lf 6319525391) (lf 49192) (lf 6319525391) (lf 6319525391)) (node (lf 53843597) (lf 14526162962482) (lf 53843597) (lf 53843597)) (node (lf 32303731) (lf 9020688169994260) (lf 32303731) (lf 32303731))) (node (node (lf 11422411283) (lf 28505319452) (lf 11422411283) (lf 11422411283)) (node (lf 5552520258378024980) (lf 47759414) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 108231) (lf 6624438387743752) (lf 108231) (lf 108231)) (node (lf 8954181570909370) (lf 8174478943081510) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 21381328527) (lf 23123220496) (lf 21381328527) (lf 21381328527)) (node (lf 25684694683) (lf 15346491738124) (lf 25684694683) (lf 25684694683)) (node (lf 65119) (lf 6202638773266444) (lf 65119) (lf 65119)) (node (lf 203021) (lf 16790399801386) (lf 203021) (lf 203021))))) (node (node (node (node (lf 4650039322884967428) (lf 217373) (lf 9020279611227184) (lf 4650039322884967428)) (node (lf 22051) (lf 23125317656) (lf 22051) (lf 22051)) (node (lf 16793229853) (lf 15348102881294) (lf 16793229853) (lf 16793229853)) (node (lf 117411) (lf 6626088192068620) (lf 117411) (lf 117411))) (node (node (lf 27015844487) (lf 222127) (lf 27015844487) (lf 27015844487)) (node (lf 6051088909) (lf 29409308) (lf 6051088909) (lf 6051088909)) (node (lf 54365831) (lf 14525354507302) (lf 54365831) (lf 54365831)) (node (lf 61707947) (lf 5992633124538388) (lf 61707947) (lf 61707947))) (node (node (lf 27821153931) (lf 216433) (lf 27821153931) (lf 27821153931)) (node (lf 15179471401) (lf 34136456236) (lf 15179471401) (lf 15179471401)) (node (lf 32132402831) (lf 17620555333692) (lf 32132402831) (lf 32132402831)) (node (lf 64342741) (lf 6274522567693348) (lf 64342741) (lf 64342741))) (node (node (lf 14592727393412) (lf 51210292) (lf 14592727393412) (lf 14592727393412)) (node (lf 32930876053) (lf 33876408396) (lf 32930876053) (lf 32930876053)) (node (lf 111305) (lf 6626087655197704) (lf 111305) (lf 111305)) (node (lf 17626208790716) (lf 6697972254930982) (lf 17626208790716) (lf 17626208790716)))) (node (node (node (lf 68101) (lf 208167) (lf 13080619678770) (lf 68101)) (node (lf 15692245060258) (lf 21216902172) (lf 15692245060258) (lf 15692245060258)) (node (lf 17062196791) (lf 14522128550932) (lf 17062196791) (lf 17062196791)) (node (lf 28625477) (lf 6626775386841100) (lf 28625477) (lf 28625477))) (node (node (lf 11279883) (lf 218445) (lf 11279883) (lf 11279883)) (node (lf 5408123594653059084) (lf 6556821374921758) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 61182661) (lf 15349720840234) (lf 61182661) (lf 61182661)) (node (lf 15195741743) (lf 8596414117465108) (lf 15195741743) (lf 15195741743))) (node (node (lf 6581132809) (lf 210303) (lf 6581132809) (lf 6581132809)) (node (lf 7932765715) (lf 66123822) (lf 7932765715) (lf 7932765715)) (node (lf 109141) (lf 17622168043588) (lf 109141) (lf 109141)) (node (lf 64875241) (lf 6697284791723044) (lf 64875241) (lf 64875241))) (node (node (lf 20574972553) (lf 49219) (lf 20574972553) (lf 20574972553)) (node (lf 50163351) (lf 14596207323214) (lf 50163351) (lf 50163351)) (node (lf 114387) (lf 8385993467518984) (lf 114387) (lf 114387)) (node (lf 9024756340350174) (lf 8600952018882598) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 43326085) (lf 219439) (lf 9020693538703420) (lf 43326085)) (node (lf 6587436553) (lf 14041878648860) (lf 6587436553) (lf 6587436553)) (node (lf 34141465758) (lf 14522132745252) (lf 34141465758) (lf 34141465758)) (node (lf 31247911) (lf 9020137340434444) (lf 31247911) (lf 31247911))) (node (node (lf 6047408653) (lf 210267) (lf 6047408653) (lf 6047408653)) (node (lf 12942929381516) (lf 34124356648) (lf 12942929381516) (lf 12942929381516)) (node (lf 8247326714725514) (lf 15971284734000) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 15195755057) (lf 12251959419924) (lf 15195755057) (lf 15195755057))) (node (node (lf 46473865) (lf 13424765463576) (lf 46473865) (lf 46473865)) (node (lf 8201201189) (lf 47235124) (lf 8201201189) (lf 8201201189)) (node (lf 61017) (lf 17624993693812) (lf 61017) (lf 61017)) (node (lf 32831035) (lf 15964958674980) (lf 32831035) (lf 32831035))) (node (node (lf 49100427) (lf 12388846811152) (lf 49100427) (lf 49100427)) (node (lf 5658706694147429402) (lf 14525346642952) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 24422989) (lf 9020274242518024) (lf 24422989) (lf 24422989)) (node (lf 206083) (lf 12254912209962) (lf 206083) (lf 206083)))) (node (node (node (lf 43851399) (lf 210231) (lf 15969253642308) (lf 43851399)) (node (lf 5372023466279846922) (lf 14593515615260) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 30791801541) (lf 29973600292) (lf 30791801541) (lf 30791801541)) (node (lf 12674084653025320) (lf 9018625780370446) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 27560059533) (lf 199017) (lf 27560059533) (lf 27560059533)) (node (lf 14910510607) (lf 14595394670632) (lf 14910510607) (lf 14910510607)) (node (lf 58038925) (lf 16795918985266) (lf 58038925) (lf 58038925)) (node (lf 64874163) (lf 9023162071175188) (lf 64874163) (lf 64874163))) (node (node (lf 11416119813) (lf 33874049052) (lf 11416119813) (lf 11416119813)) (node (lf 47539861) (lf 26892341306) (lf 47539861) (lf 47539861)) (node (lf 126687) (lf 6624850704607240) (lf 126687) (lf 126687)) (node (lf 17346914877) (lf 6274935152992294) (lf 17346914877) (lf 17346914877))) (node (node (lf 15281266963606) (lf 24465402896) (lf 15281266963606) (lf 15281266963606)) (node (lf 6697975103968410) (lf 14525079255052) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114335) (lf 10189301360652) (lf 114335) (lf 114335)) (node (lf 197903) (lf 6697286402335792) (lf 197903) (lf 197903))))) (node (node (node (node (lf 83589) (lf 218399) (lf 8600953361059888) (lf 83589)) (node (lf 87715) (lf 25004373016) (lf 87715) (lf 87715)) (node (lf 11126790996121628) (lf 14525348215822) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 124651) (lf 8596413043723276) (lf 124651) (lf 124651))) (node (node (lf 27017941637) (lf 204101) (lf 27017941637) (lf 27017941637)) (node (lf 14641550861) (lf 34124390428) (lf 14641550861) (lf 14641550861)) (node (lf 14112034313) (lf 15972892725286) (lf 14112034313) (lf 14112034313)) (node (lf 16806894157) (lf 6696320571557908) (lf 16806894157) (lf 16806894157))) (node (node (lf 27824823943) (lf 205173) (lf 27824823943) (lf 27824823943)) (node (lf 10703752285149224) (lf 12806265531438) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 54366865) (lf 15971288404030) (lf 54366865) (lf 54366865)) (node (lf 34021419701) (lf 11704351085604) (lf 34021419701) (lf 34021419701))) (node (node (lf 40185491) (lf 48842298) (lf 40185491) (lf 40185491)) (node (lf 7395364375) (lf 54059086) (lf 7395364375) (lf 7395364375)) (node (lf 63069) (lf 8385306272746504) (lf 63069) (lf 63069)) (node (lf 17626207205564) (lf 8386822127777830) (lf 17626207205564) (lf 17626207205564)))) (node (node (node (lf 18092549) (lf 220457) (lf 9020692196526130) (lf 18092549)) (node (lf 7394316839) (lf 12079132) (lf 7394316839) (lf 7394316839)) (node (lf 8470158879) (lf 14523739169812) (lf 8470158879) (lf 8470158879)) (node (lf 26511909) (lf 8385994004389900) (lf 26511909) (lf 26511909))) (node (node (lf 40704651) (lf 216399) (lf 40704651) (lf 40704651)) (node (lf 25412589221) (lf 26885001246) (lf 25412589221) (lf 25412589221)) (node (lf 61190857) (lf 15971283161130) (lf 61190857) (lf 61190857)) (node (lf 34288293583) (lf 11702203601940) (lf 34288293583) (lf 34288293583))) (node (node (lf 12853773) (lf 217471) (lf 12853773) (lf 12853773)) (node (lf 5514450355327091730) (lf 28479367214) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6128983214411523092) (lf 16798746208360) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 67496681) (lf 9019453366887460) (lf 67496681) (lf 67496681))) (node (node (lf 29165431433) (lf 66143868) (lf 29165431433) (lf 29165431433)) (node (lf 8668436843023510) (lf 15343269451784) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108235) (lf 8175024672367624) (lf 108235) (lf 108235)) (node (lf 131713) (lf 9023576803957798) (lf 131713) (lf 131713)))) (node (node (node (lf 51726981) (lf 203057) (lf 9023167439884348) (lf 51726981)) (node (lf 14105727525) (lf 27400363036) (lf 14105727525) (lf 14105727525)) (node (lf 101059) (lf 14523474927652) (lf 101059) (lf 101059)) (node (lf 61198023) (lf 9020687096252428) (lf 61198023) (lf 61198023))) (node (node (lf 10346576397) (lf 207763) (lf 10346576397) (lf 10346576397)) (node (lf 14911036971) (lf 47737896) (lf 14911036971) (lf 14911036971)) (node (lf 14649952781) (lf 16385212210224) (lf 14649952781) (lf 14649952781)) (node (lf 17343765041) (lf 8175713477752852) (lf 17343765041) (lf 17343765041))) (node (node (lf 39660179) (lf 51195928) (lf 39660179) (lf 39660179)) (node (lf 15717393957) (lf 7473129837336628) (lf 15717393957) (lf 15717393957)) (node (lf 36375) (lf 6202088480577544) (lf 36375) (lf 36375)) (node (lf 66451187) (lf 16789594495012) (lf 66451187) (lf 66451187))) (node (node (lf 16005653) (lf 14038120544272) (lf 16005653) (lf 16005653)) (node (lf 25685227187) (lf 15972884860936) (lf 25685227187) (lf 25685227187)) (node (lf 24418845) (lf 16785836398600) (lf 24418845) (lf 24418845)) (node (lf 220075) (lf 12942106982442) (lf 220075) (lf 220075)))) (node (node (node (lf 6977933276680327) (lf 219447) (lf 16793889462340) (lf 6977933276680327)) (node (lf 31586604683) (lf 54041628) (lf 31586604683) (lf 31586604683)) (node (lf 8036632798268098) (lf 16797525927972) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 31333140680) (lf 12113715159054) (lf 31333140680) (lf 31333140680))) (node (node (lf 7189451020506244) (lf 209257) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14914706959) (lf 17482429013032) (lf 14914706959) (lf 14914706959)) (node (lf 11759152057324614) (lf 15349993995324) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 16807945813) (lf 9023574388038676) (lf 16807945813) (lf 16807945813))) (node (node (lf 4974933052512019460) (lf 24201947176) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 24340417173) (lf 48807994) (lf 24340417173) (lf 24340417173)) (node (lf 126615) (lf 6203737748031496) (lf 126615) (lf 126615)) (node (lf 6849983639570143292) (lf 8174891259944998) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 8141337) (lf 27686640656) (lf 8141337) (lf 8141337)) (node (lf 8809037429298330) (lf 15971275296780) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58981) (lf 6203738284902412) (lf 58981) (lf 58981)) (node (lf 198933) (lf 8597242509288496) (lf 198933) (lf 198933))))) (node (node (node (node (lf 83591) (lf 202021) (lf 9023578146135088) (lf 83591)) (node (lf 7124306437) (lf 28494047256) (lf 7124306437) (lf 7124306437)) (node (lf 34006723245) (lf 28357220366) (lf 34006723245) (lf 34006723245)) (node (lf 100003) (lf 6626363069977612) (lf 100003) (lf 100003))) (node (node (lf 13764332424324) (lf 213321) (lf 13764332424324) (lf 13764332424324)) (node (lf 8200149517) (lf 21231587358) (lf 8200149517) (lf 8200149517)) (node (lf 11547632701049864) (lf 16385209588774) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 6561611630829422636) (lf 8596276678510612) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 14177456430730) (lf 199555) (lf 14177456430730) (lf 14177456430730)) (node (lf 46487696) (lf 17342305170478) (lf 46487696) (lf 46487696)) (node (lf 54106256) (lf 16795922131006) (lf 54106256) (lf 54106256)) (node (lf 126707) (lf 6626778608066596) (lf 126707) (lf 126707))) (node (node (lf 41758355) (lf 53560908) (lf 41758355) (lf 41758355)) (node (lf 10915272581735446) (lf 33878505556) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 38427) (lf 6626362533106696) (lf 38427) (lf 38427)) (node (lf 6886012574026480702) (lf 8175853332626470) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 9710085) (lf 204075) (lf 9023990731434034) (lf 9710085)) (node (lf 24471487622) (lf 27400359964) (lf 24471487622) (lf 24471487622)) (node (lf 25684700831) (lf 14526155098132) (lf 25684700831) (lf 25684700831)) (node (lf 64342725) (lf 8175025209238540) (lf 64342725) (lf 64342725))) (node (node (lf 53288587) (lf 212309) (lf 53288587) (lf 53288587)) (node (lf 23801973389) (lf 41467934) (lf 23801973389) (lf 23801973389)) (node (lf 8177644761352328) (lf 16385210637354) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32139496654) (lf 6908251439390740) (lf 32139496654) (lf 32139496654))) (node (node (lf 23794622093) (lf 19344930832) (lf 23794622093) (lf 23794622093)) (node (lf 25146780339) (lf 33855430702) (lf 25146780339) (lf 25146780339)) (node (lf 32939281045) (lf 32804497516) (lf 32939281045) (lf 32939281045)) (node (lf 125657) (lf 8386821859342372) (lf 125657) (lf 125657))) (node (node (lf 79387) (lf 14595423774792) (lf 79387) (lf 79387)) (node (lf 92825) (lf 15346490689544) (lf 92825) (lf 92825)) (node (lf 104091) (lf 6909074462504968) (lf 104091) (lf 104091)) (node (lf 17346912865) (lf 6697148158074922) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 10228231) (lf 199987) (lf 9023579756747836) (lf 10228231)) (node (lf 10421727417093128) (lf 33855396892) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 11428729413) (lf 14525085546532) (lf 11428729413) (lf 11428729413)) (node (lf 62770855) (lf 17611010136076) (lf 62770855) (lf 62770855))) (node (node (lf 4830535840239196682) (lf 217441) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 8468585999) (lf 52465704) (lf 8468585999) (lf 8468585999)) (node (lf 11688645605233676) (lf 12943174170674) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 12956660217206832) (lf 8175850916707348) (lf 12956660217206832) (lf 12956660217206832))) (node (node (lf 47003283) (lf 83484) (lf 47003283) (lf 47003283)) (node (lf 15719492117) (lf 26891292726) (lf 15719492117) (lf 15719492117)) (node (lf 114393) (lf 9016838268655624) (lf 114393) (lf 114393)) (node (lf 66975467) (lf 6204154091426854) (lf 66975467) (lf 66975467))) (node (node (lf 5119330265992800268) (lf 10877015178256) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25416263339) (lf 17620541702152) (lf 25416263339) (lf 25416263339)) (node (lf 66435789) (lf 6202226456402956) (lf 66435789) (lf 66435789)) (node (lf 206089) (lf 9020278805920810) (lf 206089) (lf 206089)))) (node (node (node (lf 9808654857) (lf 215355) (lf 17623358167144) (lf 9808654857)) (node (lf 8245948021818506) (lf 66123804) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8036632797480068) (lf 17622159654948) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28628523) (lf 8175712672446478) (lf 28628523) (lf 28628523))) (node (node (lf 73231) (lf 207213) (lf 73231) (lf 73231)) (node (lf 90673) (lf 24472742956) (lf 90673) (lf 90673)) (node (lf 6020685853350202382) (lf 15972898492476) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6705727163172169780) (lf 6626091413294116) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 28628560531) (lf 51206188) (lf 28628560531) (lf 28628560531)) (node (lf 49638037) (lf 8881055292500026) (lf 49638037) (lf 49638037)) (node (lf 23374409) (lf 8174062599686152) (lf 23374409) (lf 23374409)) (node (lf 34560407285) (lf 9019316196368422) (lf 34560407285) (lf 34560407285))) (node (node (lf 25443857) (lf 33860679696) (lf 25443857) (lf 25443857)) (node (lf 8202775069) (lf 17620542750732) (lf 8202775069) (lf 8202775069)) (node (lf 52803) (lf 6907425731921932) (lf 52803) (lf 52803)) (node (lf 211225) (lf 8175717235849264) (lf 211225) (lf 211225)))))) (node (node (node (node (node (lf 5639) (lf 211229) (lf 8175854674803760) (lf 5639)) (node (lf 19795243184144) (lf 21246262296) (lf 19795243184144) (lf 19795243184144)) (node (lf 8201198109) (lf 15346760698894) (lf 8201198109) (lf 8201198109)) (node (lf 120549) (lf 5992769489751052) (lf 120549) (lf 120549))) (node (node (lf 4758337233298133510) (lf 207165) (lf 9023998784497774) (lf 4758337233298133510)) (node (lf 6588487181) (lf 27678252060) (lf 6588487181) (lf 6588487181)) (node (lf 60658375) (lf 15348377609254) (lf 60658375) (lf 60658375)) (node (lf 62772939) (lf 15962005884942) (lf 62772939) (lf 62772939))) (node (node (lf 4866634042318787590) (lf 211313) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 15179472425) (lf 45137964) (lf 15179472425) (lf 15179472425)) (node (lf 62758543) (lf 16795921606716) (lf 62758543) (lf 62758543)) (node (lf 66448101) (lf 8596416264948772) (lf 66448101) (lf 66448101))) (node (node (lf 14588969297028) (lf 51175470) (lf 14588969297028) (lf 14588969297028)) (node (lf 25414683285) (lf 28507678796) (lf 25414683285) (lf 25414683285)) (node (lf 56994505) (lf 5992768952880136) (lf 56994505) (lf 56994505)) (node (lf 34560391869) (lf 12254375339046) (lf 34560391869) (lf 34560391869)))) (node (node (node (lf 83603) (lf 200999) (lf 8597929972496434) (lf 83603)) (node (lf 24338844293) (lf 7472851201331224) (lf 24338844293) (lf 24338844293)) (node (lf 97855) (lf 17622153887758) (lf 97855) (lf 97855)) (node (lf 27576901) (lf 8596687921632268) (lf 27576901) (lf 27576901))) (node (node (lf 11278859) (lf 211277) (lf 11278859) (lf 11278859)) (node (lf 14641547789) (lf 14589757512734) (lf 14641547789) (lf 14641547789)) (node (lf 52792969) (lf 15348110221354) (lf 52792969) (lf 52792969)) (node (lf 15195754031) (lf 6696458010512404) (lf 15195754031) (lf 15195754031))) (node (node (lf 4464141) (lf 215421) (lf 4464141) (lf 4464141)) (node (lf 46487696) (lf 55617582) (lf 46487696) (lf 46487696)) (node (lf 108227) (lf 16383606840388) (lf 108227) (lf 108227)) (node (lf 66973415) (lf 8597103459721252) (lf 66973415) (lf 66973415))) (node (node (lf 78361) (lf 55674452) (lf 78361) (lf 78361)) (node (lf 48064151) (lf 66123888) (lf 48064151) (lf 48064151)) (node (lf 113355) (lf 6697143594672136) (lf 113355) (lf 113355)) (node (lf 34560925375) (lf 9020690585913382) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 43324037) (lf 210223) (lf 8176268602279996) (lf 43324037)) (node (lf 6587436581) (lf 23097530396) (lf 6587436581) (lf 6587436581)) (node (lf 34141467830) (lf 16795911120916) (lf 34141467830) (lf 34141467830)) (node (lf 29151847) (lf 8175712404011020) (lf 29151847) (lf 29151847))) (node (node (lf 6047406603) (lf 210263) (lf 6047406603) (lf 6047406603)) (node (lf 12117892221068) (lf 23592) (lf 12117892221068) (lf 12117892221068)) (node (lf 61709003) (lf 15349722413104) (lf 61709003) (lf 61709003)) (node (lf 17343766125) (lf 9019313780449300) (lf 17343766125) (lf 17343766125))) (node (node (lf 23794621065) (lf 37783056) (lf 23794621065) (lf 23794621065)) (node (lf 8527424074368146) (lf 27427641396) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8600133718083732) (lf 17624185241710) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128635) (lf 8598065532402724) (lf 128635) (lf 128635))) (node (node (lf 41760395) (lf 20438855696) (lf 41760395) (lf 41760395)) (node (lf 8202774059) (lf 15348101308424) (lf 8202774059) (lf 8202774059)) (node (lf 25475661) (lf 9020136803563528) (lf 25475661) (lf 25475661)) (node (lf 201987) (lf 8597104265027626) (lf 201987) (lf 201987)))) (node (node (node (lf 43848327) (lf 212277) (lf 16793084155966) (lf 43848327)) (node (lf 14376787499) (lf 24452819996) (lf 14376787499) (lf 14376787499)) (node (lf 27567426181) (lf 15971281588260) (lf 27567426181) (lf 27567426181)) (node (lf 15194180137) (lf 8174063404992526) (lf 15194180137) (lf 15194180137))) (node (node (lf 27560057483) (lf 202083) (lf 27560057483) (lf 27560057483)) (node (lf 14910510631) (lf 57384) (lf 14910510631) (lf 14910510631)) (node (lf 27567950477) (lf 15971285258290) (lf 27567950477) (lf 27567950477)) (node (lf 30729779) (lf 15962811191316) (lf 30729779) (lf 30729779))) (node (node (lf 7121154581) (lf 51167260) (lf 7121154581) (lf 7121154581)) (node (lf 10844766129637396) (lf 47767606) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 126675) (lf 8172550771186696) (lf 126675) (lf 126675)) (node (lf 129661) (lf 11704619521062) (lf 129661) (lf 129661))) (node (node (lf 25677346447) (lf 37772304) (lf 25677346447) (lf 25677346447)) (node (lf 33738815147) (lf 14522126453772) (lf 33738815147) (lf 33738815147)) (node (lf 48671) (lf 6624851241478156) (lf 48671) (lf 48671)) (node (lf 204045) (lf 17615036667946) (lf 204045) (lf 204045))))) (node (node (node (node (lf 69253) (lf 218397) (lf 13492668106800) (lf 69253)) (node (lf 26147) (lf 39869464) (lf 26147) (lf 26147)) (node (lf 11122461266434076) (lf 14523737596942) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 120551) (lf 6696456936770572) (lf 120551) (lf 120551))) (node (node (lf 27017941639) (lf 198981) (lf 27017941639) (lf 27017941639)) (node (lf 14641550885) (lf 33855422492) (lf 14641550885) (lf 14641550885)) (node (lf 60657287) (lf 15349988228134) (lf 60657287) (lf 60657287)) (node (lf 17211874710698) (lf 6203739358644244) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 21378702983) (lf 218023) (lf 21378702983) (lf 21378702983)) (node (lf 15179471377) (lf 7191378906877996) (lf 15179471377) (lf 15179471377)) (node (lf 8389164117101710) (lf 17617452580412) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64342709) (lf 6626366291203108) (lf 64342709) (lf 64342709))) (node (node (lf 14592728181380) (lf 47737891) (lf 14592728181380) (lf 14592728181380)) (node (lf 8597930391455892) (lf 34144844876) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 56988313) (lf 6696456399899656) (lf 56988313) (lf 56988313)) (node (lf 9024618900863164) (lf 6909078489036838) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 3412485) (lf 211241) (lf 8598067411450930) (lf 3412485)) (node (lf 15691169481860) (lf 21218475036) (lf 15691169481860) (lf 15691169481860)) (node (lf 8471207455) (lf 15346762271764) (lf 8471207455) (lf 8471207455)) (node (lf 28625445) (lf 6908250365648908) (lf 28625445) (lf 28625445))) (node (node (lf 19668491) (lf 210255) (lf 19668491) (lf 19668491)) (node (lf 23801976485) (lf 24469072926) (lf 23801976485) (lf 23801976485)) (node (lf 52791945) (lf 14525355555882) (lf 52791945) (lf 52791945)) (node (lf 17074789935) (lf 9018626585676820) (lf 17074789935) (lf 17074789935))) (node (node (lf 12853775) (lf 211867) (lf 12853775) (lf 12853775)) (node (lf 15450532403) (lf 66649134) (lf 15450532403) (lf 15450532403)) (node (lf 15726848581) (lf 31193880680) (lf 15726848581) (lf 15726848581)) (node (lf 126709) (lf 8175028430464036) (lf 126709) (lf 126709))) (node (node (lf 40185493) (lf 99936) (lf 40185493) (lf 40185493)) (node (lf 48058007) (lf 8951426721556558) (lf 48058007) (lf 48058007)) (node (lf 114379) (lf 8597099701624840) (lf 114379) (lf 114379)) (node (lf 9024756340341950) (lf 9023164487094310) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 51714693) (lf 220463) (lf 15968179900476) (lf 51714693)) (node (lf 14105727527) (lf 14591636559900) (lf 14105727527) (lf 14105727527)) (node (lf 17480431529118) (lf 15346766466084) (lf 17480431529118) (lf 17480431529118)) (node (lf 27037223) (lf 13075519405068) (lf 27037223) (lf 27037223))) (node (node (lf 10342375949) (lf 212315) (lf 10342375949) (lf 10342375949)) (node (lf 6589011495) (lf 47212584) (lf 6589011495) (lf 6589011495)) (node (lf 105037) (lf 15972895346736) (lf 105037) (lf 105037)) (node (lf 17343766065) (lf 8597238751192084) (lf 17343766065) (lf 17343766065))) (node (node (lf 12114126772360) (lf 39863832) (lf 12114126772360) (lf 12114126772360)) (node (lf 8201201173) (lf 47243316) (lf 8201201173) (lf 8201201173)) (node (lf 45591) (lf 5005819820644360) (lf 45591) (lf 45591)) (node (lf 33355323) (lf 8389845516341284) (lf 33355323) (lf 33355323))) (node (node (lf 12803069781130) (lf 12526286288912) (lf 12803069781130) (lf 12803069781130)) (node (lf 5660817894048293930) (lf 15349980363784) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 32815701) (lf 8389841758244872) (lf 32815701) (lf 32815701)) (node (lf 207763) (lf 9019454172193834) (lf 207763) (lf 207763)))) (node (node (node (lf 52240007) (lf 213303) (lf 8389849811308612) (lf 52240007)) (node (lf 5372024290913567754) (lf 24989692956) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 28642216581) (lf 16383598451748) (lf 28642216581) (lf 28642216581)) (node (lf 6489131342348980264) (lf 6204150870201358) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27560057477) (lf 201065) (lf 27560057477) (lf 27560057477)) (node (lf 8468057615) (lf 14595931543592) (lf 8468057615) (lf 8468057615)) (node (lf 15145852569740) (lf 17620552712242) (lf 15145852569740) (lf 15145852569740)) (node (lf 65922739) (lf 16375128578068) (lf 65922739) (lf 65922739))) (node (node (lf 11422415381) (lf 42810398) (lf 11422415381) (lf 11422415381)) (node (lf 64318131) (lf 27429214266) (lf 64318131) (lf 64318131)) (node (lf 114327) (lf 8172963088050184) (lf 114327) (lf 114327)) (node (lf 17346910781) (lf 6626778876502054) (lf 17346910781) (lf 17346910781))) (node (node (lf 15281266963598) (lf 25002275856) (lf 15281266963598) (lf 15281266963598)) (node (lf 8809175004832938) (lf 14525347691532) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 12393708112099416) (lf 9017388561344524) (lf 12393708112099416) (lf 12393708112099416)) (node (lf 203023) (lf 8175030041076784) (lf 203023) (lf 203023))))) (node (node (node (node (lf 99973) (lf 200993) (lf 9023165829271600) (lf 99973)) (node (lf 91811) (lf 26883428376) (lf 91811) (lf 91811)) (node (lf 25416264365) (lf 15349981936654) (lf 25416264365) (lf 25416264365)) (node (lf 120515) (lf 9018625511934988) (lf 120515) (lf 120515))) (node (node (lf 27017945737) (lf 206149) (lf 27017945737) (lf 27017945737)) (node (lf 8200149541) (lf 12528165343262) (lf 8200149541) (lf 8200149541)) (node (lf 14112033289) (lf 28363511846) (lf 14112033289) (lf 14112033289)) (node (lf 16806894125) (lf 6907426805663764) (lf 16806894125) (lf 16806894125))) (node (node (lf 10877042234502) (lf 207221) (lf 10877042234502) (lf 10877042234502)) (node (lf 5480321169996402704) (lf 47737902) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 53842577) (lf 15972899016766) (lf 53842577) (lf 53842577)) (node (lf 8883330578753716) (lf 8596691142857764) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 41759383) (lf 51213370) (lf 41759383) (lf 41759383)) (node (lf 8470154775) (lf 34145369166) (lf 8470154775) (lf 8470154775)) (node (lf 47643) (lf 8596412506852360) (lf 47643) (lf 47643)) (node (lf 130687) (lf 8597928361883686) (lf 130687) (lf 130687)))) (node (node (node (lf 5511685) (lf 197931) (lf 15966837723186) (lf 5511685)) (node (lf 5298136284355380230) (lf 24441802780) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062194735) (lf 14525081352212) (lf 17062194735) (lf 17062194735)) (node (lf 64344805) (lf 8597100238495756) (lf 64344805) (lf 64344805))) (node (node (lf 44898955) (lf 218447) (lf 44898955) (lf 44898955)) (node (lf 23264578189) (lf 27421874206) (lf 23264578189) (lf 23264578189)) (node (lf 56988297) (lf 28364560426) (lf 56988297) (lf 56988297)) (node (lf 34288291535) (lf 9018901463585812) (lf 34288291535) (lf 34288291535))) (node (node (lf 12853769) (lf 219519) (lf 12853769) (lf 12853769)) (node (lf 5516420955310679586) (lf 28483561518) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 29181184661) (lf 17623379935336) (lf 29181184661) (lf 29181184661)) (node (lf 67496665) (lf 6697971986495524) (lf 67496665) (lf 67496665))) (node (node (lf 56963733) (lf 66160252) (lf 56963733) (lf 56963733)) (node (lf 48065177) (lf 14518904167432) (lf 48065177) (lf 48065177)) (node (lf 128723) (lf 8597237140579336) (lf 128723) (lf 128723)) (node (lf 17347443313) (lf 9023989120821286) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 6907426824589445) (lf 207153) (lf 16380497287228) (lf 6907426824589445)) (node (lf 14103628297) (lf 28476202012) (lf 14103628297) (lf 14103628297)) (node (lf 102083) (lf 15348108648484) (lf 102083) (lf 102083)) (node (lf 61197991) (lf 15961737449484) (lf 61197991) (lf 61197991))) (node (node (lf 4829408839209325572) (lf 211297) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8468586023) (lf 24452820008) (lf 8468586023) (lf 8468586023)) (node (lf 11688645605233732) (lf 16795918460976) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 17343762993) (lf 12939154192404) (lf 17343762993) (lf 17343762993))) (node (node (lf 40708755) (lf 17587228) (lf 40708755) (lf 40708755)) (node (lf 15717393941) (lf 8881054487193652) (lf 15717393941) (lf 15717393941)) (node (lf 60951) (lf 6624300948789256) (lf 60951) (lf 60951)) (node (lf 66451179) (lf 17614231361572) (lf 66451179) (lf 66451179))) (node (node (lf 16005645) (lf 19352533008) (lf 16005645) (lf 16005645)) (node (lf 25685227179) (lf 28355647496) (lf 25685227179) (lf 25685227179)) (node (lf 32815645) (lf 17610473265160) (lf 32815645) (lf 32815645)) (node (lf 222127) (lf 8386822664648746) (lf 222127) (lf 222127)))) (node (node (node (lf 70153) (lf 220471) (lf 17618526328900) (lf 70153)) (node (lf 12804953031818) (lf 55617564) (lf 12804953031818) (lf 12804953031818)) (node (lf 7473132551373956) (lf 17614231348772) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120427) (lf 9019312975142926) (lf 120427) (lf 120427))) (node (node (lf 14041896524426) (lf 199021) (lf 14041896524426) (lf 14041896524426)) (node (lf 5444222897855681574) (lf 34124390440) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 11758050531118094) (lf 14526165583932) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 16807930421) (lf 9023986704902164) (lf 16807930421) (lf 16807930421))) (node (node (lf 4974933053048890372) (lf 83496) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32930883237) (lf 48816186) (lf 32930883237) (lf 32930883237)) (node (lf 8670640303869078) (lf 6274106492733448) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6849983639570135100) (lf 12116936384550) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 8141329) (lf 28491950096) (lf 8141329) (lf 8141329)) (node (lf 8809174868251802) (lf 28356696076) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 51779) (lf 6274107029604364) (lf 51779) (lf 51779)) (node (lf 202005) (lf 9019454977500208) (lf 202005) (lf 202005))))) (node (node (node (node (lf 99975) (lf 204069) (lf 9023990462998576) (lf 99975)) (node (lf 13569905189) (lf 39895064) (lf 13569905189) (lf 13569905189)) (node (lf 25416001708) (lf 16383592684558) (lf 25416001708) (lf 25416001708)) (node (lf 8530729332999330) (lf 6696731814679564) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13764334260870) (lf 214345) (lf 13764334260870) (lf 13764334260870)) (node (lf 14645748269) (lf 23126890526) (lf 14645748269) (lf 14645748269)) (node (lf 11547632701048840) (lf 16795915839526) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 6561189211801688108) (lf 9018489146722324) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 14177456430726) (lf 201607) (lf 14177456430726) (lf 14177456430726)) (node (lf 90796) (lf 17479744648238) (lf 90796) (lf 90796)) (node (lf 54104208) (lf 16797532743742) (lf 54104208) (lf 54104208)) (node (lf 130807) (lf 6697147352768548) (lf 130807) (lf 130807))) (node (node (lf 48049811) (lf 53577292) (lf 48049811) (lf 48049811)) (node (lf 10915271640894486) (lf 34146942036) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 63003) (lf 6696731277808648) (lf 63003) (lf 63003)) (node (lf 6886012573489609790) (lf 13079009066022) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 18098693) (lf 207147) (lf 6909218880781372) (lf 18098693)) (node (lf 30917873314) (lf 28476198940) (lf 30917873314) (lf 30917873314)) (node (lf 34275686071) (lf 15971277393940) (lf 34275686071) (lf 34275686071)) (node (lf 64342693) (lf 12250885678092) (lf 64342693) (lf 64342693))) (node (node (lf 44906123) (lf 214357) (lf 44906123) (lf 44906123)) (node (lf 25413638797) (lf 41476126) (lf 25413638797) (lf 25413638797)) (node (lf 104011) (lf 16795916888106) (lf 104011) (lf 104011)) (node (lf 34154075342) (lf 8174888844025876) (lf 34154075342) (lf 34154075342))) (node (node (lf 38084237) (lf 26210220048) (lf 38084237) (lf 38084237)) (node (lf 25146254995) (lf 17488603052078) (lf 25146254995) (lf 25146254995)) (node (lf 8600134121530564) (lf 32807643244) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 131817) (lf 8597928093448228) (lf 131817) (lf 131817))) (node (node (lf 8141339) (lf 17344202864712) (lf 8141339) (lf 8141339)) (node (lf 47802520) (lf 14522125405192) (lf 47802520) (lf 47802520)) (node (lf 128667) (lf 8175711867140104) (lf 128667) (lf 128667)) (node (lf 67501821) (lf 6908254392180778) (lf 67501821) (lf 67501821)))) (node (node (node (lf 10231303) (lf 202035) (lf 9023992073611324) (lf 10231303)) (node (lf 10421727417092104) (lf 34124356636) (lf 10421727417092104) (lf 10421727417092104)) (node (lf 5840188786643076100) (lf 15349719267364) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64868007) (lf 9023573314296844) (lf 64868007) (lf 64868007))) (node (node (lf 4830535840238408708) (lf 218465) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14914708015) (lf 53516328) (lf 14914708015) (lf 14914708015)) (node (lf 5984586549879670796) (lf 14525089216562) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 12956660217204784) (lf 8598063384919060) (lf 12956660217204784) (lf 12956660217204784))) (node (node (lf 7400970914441363) (lf 34332) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717386773) (lf 27428165686) (lf 15717386773) (lf 15717386773)) (node (lf 111303) (lf 5780013451320328) (lf 111303) (lf 111303)) (node (lf 66975419) (lf 6274522836128806) (lf 66975419) (lf 66975419))) (node (node (lf 81439) (lf 21244165136) (lf 81439) (lf 81439)) (node (lf 25416263323) (lf 17622152314888) (lf 25416263323) (lf 25416263323)) (node (lf 33880910028) (lf 9016976244481036) (lf 33880910028) (lf 33880910028)) (node (lf 208137) (lf 13491862800426) (lf 208137) (lf 208137)))) (node (node (node (lf 4757210232804084740) (lf 219451) (lf 9023997979191400) (lf 4757210232804084740)) (node (lf 16105366963338) (lf 66649116) (lf 16105366963338) (lf 16105366963338)) (node (lf 101959) (lf 14522670142502) (lf 101959) (lf 101959)) (node (lf 29152843) (lf 12938348886030) (lf 29152843) (lf 29152843))) (node (node (lf 10615529999) (lf 209261) (lf 10615529999) (lf 10615529999)) (node (lf 6589012521) (lf 25009615916) (lf 6589012521) (lf 6589012521)) (node (lf 62758603) (lf 28369279036) (lf 62758603) (lf 62758603)) (node (lf 66448115) (lf 6696460157996068) (lf 66448115) (lf 66448115))) (node (node (lf 28628560517) (lf 26220194862) (lf 28628560517) (lf 28628560517)) (node (lf 64322229) (lf 28506630216) (lf 64322229) (lf 64322229)) (node (lf 23374361) (lf 11288276125704) (lf 23374361) (lf 23374361)) (node (lf 34560407229) (lf 6626916315456550) (lf 34560407229) (lf 34560407229))) (node (node (lf 7614993) (lf 34129116176) (lf 7614993) (lf 7614993)) (node (lf 16793237045) (lf 17622153363468) (lf 16793237045) (lf 16793237045)) (node (lf 58987) (lf 8174063136557068) (lf 58987) (lf 58987)) (node (lf 213273) (lf 12942912288816) (lf 213273) (lf 213273)))))) (node (node (node (node (node (lf 9735) (lf 212253) (lf 13080351243312) (lf 9735)) (node (lf 18979) (lf 39866392) (lf 18979) (lf 18979)) (node (lf 16793233965) (lf 14522663851022) (lf 16793233965) (lf 16793233965)) (node (lf 124645) (lf 6203875723856908) (lf 124645) (lf 124645))) (node (node (lf 4758337233298133508) (lf 208189) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14642600491) (lf 17482429013020) (lf 14642600491) (lf 14642600491)) (node (lf 52792967) (lf 14525086070822) (lf 52792967) (lf 52792967)) (node (lf 62772907) (lf 9023161265868814) (lf 62772907) (lf 62772907))) (node (node (lf 4866635141830415366) (lf 213361) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 15179472401) (lf 45146156) (lf 15179472401) (lf 15179472401)) (node (lf 27836386959) (lf 16797532219452) (lf 27836386959) (lf 27836386959)) (node (lf 66448085) (lf 9018628733160484) (lf 66448085) (lf 66448085))) (node (node (lf 14592728181394) (lf 33855407662) (lf 14592728181394) (lf 14592728181394)) (node (lf 32932981413) (lf 53526604) (lf 32932981413) (lf 32932981413)) (node (lf 111317) (lf 6203875186985992) (lf 111317) (lf 111317)) (node (lf 34021423805) (lf 8597241167111206) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 99987) (lf 202023) (lf 9020142440708146) (lf 99987)) (node (lf 30783396517) (lf 13764321644568) (lf 30783396517) (lf 30783396517)) (node (lf 8471211567) (lf 14521860114452) (lf 8471211567) (lf 8471211567)) (node (lf 27576869) (lf 9018900389843980) (lf 27576869) (lf 27576869))) (node (node (lf 19667467) (lf 212301) (lf 19667467) (lf 19667467)) (node (lf 14645746189) (lf 17475986545694) (lf 14645746189) (lf 14645746189)) (node (lf 31325523593) (lf 14523744937002) (lf 31325523593) (lf 31325523593)) (node (lf 17075330639) (lf 8174201649253396) (lf 17075330639) (lf 17075330639))) (node (node (lf 6581132813) (lf 217469) (lf 6581132813) (lf 6581132813)) (node (lf 91699) (lf 49198) (lf 91699) (lf 91699)) (node (lf 124627) (lf 16795923703876) (lf 124627) (lf 124627)) (node (lf 66973367) (lf 9019315927932964) (lf 66973367) (lf 66973367))) (node (node (lf 6564361) (lf 49187) (lf 6564361) (lf 6564361)) (node (lf 64843443) (lf 66649200) (lf 64843443) (lf 64843443)) (node (lf 128733) (lf 8174887233413128) (lf 128733) (lf 128733)) (node (lf 34291441343) (lf 15965227110438) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 51712645) (lf 215343) (lf 13494278719548) (lf 51712645)) (node (lf 5513169417) (lf 12392604915740) (lf 5513169417) (lf 5513169417)) (node (lf 17480431529118) (lf 17620544847892) (lf 17480431529118) (lf 17480431529118)) (node (lf 27577895) (lf 12938080450572) (lf 27577895) (lf 27577895))) (node (node (lf 10342373899) (lf 214359) (lf 10342373899) (lf 10342373899)) (node (lf 12942929384588) (lf 27669322792) (lf 12942929384588) (lf 12942929384588)) (node (lf 53843595) (lf 15349990849584) (lf 53843595) (lf 53843595)) (node (lf 15195757105) (lf 6626913899537428) (lf 15195757105) (lf 15195757105))) (node (node (lf 38083209) (lf 51191824) (lf 38083209) (lf 38083209)) (node (lf 8527424342803602) (lf 27696077876) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45651) (lf 17624188387438) (lf 45651) (lf 45651)) (node (lf 33356411) (lf 9020278000614436) (lf 33356411) (lf 33356411))) (node (node (lf 49102491) (lf 10464717189136) (lf 49102491) (lf 49102491)) (node (lf 8471209515) (lf 14523736024072) (lf 8471209515) (lf 8471209515)) (node (lf 32817757) (lf 8175849306094600) (lf 32817757) (lf 32817757)) (node (lf 203659) (lf 9019316733239338) (lf 203659) (lf 203659)))) (node (node (node (lf 52236935) (lf 219445) (lf 17617721022526) (lf 52236935)) (node (lf 5370334616419582986) (lf 48788508) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 30791799493) (lf 15972892200996) (lf 30791799493) (lf 30791799493)) (node (lf 15194165801) (lf 6626088460504078) (lf 15194165801) (lf 15194165801))) (node (node (lf 23257750149) (lf 207203) (lf 23257750149) (lf 23257750149)) (node (lf 8468059663) (lf 66123816) (lf 8468059663) (lf 8468059663)) (node (lf 58038981) (lf 28366657586) (lf 58038981) (lf 58038981)) (node (lf 65923827) (lf 8389843368857620) (lf 65923827) (lf 65923827))) (node (node (lf 11416121877) (lf 51175452) (lf 11416121877) (lf 11416121877)) (node (lf 49638067) (lf 33870641206) (lf 49638067) (lf 49638067)) (node (lf 108183) (lf 9016975707610120) (lf 108183) (lf 108183)) (node (lf 16809519725) (lf 8596691411293222) (lf 16809519725) (lf 16809519725))) (node (node (lf 25677344399) (lf 24196966416) (lf 25677344399) (lf 25677344399)) (node (lf 25145726619) (lf 14522663326732) (lf 25145726619) (lf 25145726619)) (node (lf 114383) (lf 6906326220285964) (lf 114383) (lf 114383)) (node (lf 206093) (lf 9023989657692202) (lf 206093) (lf 206093))))) (node (node (node (node (lf 71301) (lf 220445) (lf 9020691928090672) (lf 71301)) (node (lf 84643) (lf 24199063576) (lf 84643) (lf 84643)) (node (lf 11126790997698604) (lf 14525079779342) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 124647) (lf 8174200575511564) (lf 124647) (lf 124647))) (node (node (lf 20573393541) (lf 200005) (lf 20573393541) (lf 20573393541)) (node (lf 8199099917) (lf 34124382236) (lf 8199099917) (lf 8199099917)) (node (lf 8106588688450694) (lf 14526159816742) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16806894187) (lf 6274108103346196) (lf 16806894187) (lf 16806894187))) (node (node (lf 27824824975) (lf 219505) (lf 27824824975) (lf 27824824975)) (node (lf 15179469329) (lf 7473128763594796) (lf 15179469329) (lf 15179469329)) (node (lf 54368969) (lf 17622165946428) (lf 54368969) (lf 54368969)) (node (lf 64334517) (lf 6696735035905060) (lf 64334517) (lf 64334517))) (node (node (lf 14430743) (lf 47793718) (lf 14430743) (lf 14430743)) (node (lf 93751) (lf 28508203086) (lf 93751) (lf 93751)) (node (lf 111257) (lf 8174200038640648) (lf 111257) (lf 111257)) (node (lf 17626208778428) (lf 8175715893671974) (lf 17626208778428) (lf 17626208778428)))) (node (node (node (lf 5509637) (lf 216361) (lf 9020279879662642) (lf 5509637)) (node (lf 15692243223684) (lf 41434140) (lf 15692243223684) (lf 15692243223684)) (node (lf 17062196783) (lf 14522665423892) (lf 17062196783) (lf 17062196783)) (node (lf 30722629) (lf 8174887770284044) (lf 30722629) (lf 30722629))) (node (node (lf 19682827) (lf 213327) (lf 19682827) (lf 19682827)) (node (lf 25413638827) (lf 25005945886) (lf 25413638827) (lf 25413638827)) (node (lf 31329718981) (lf 15349989276714) (lf 31329718981) (lf 31329718981)) (node (lf 6597710796861000750) (lf 6204151675507732) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 4463113) (lf 213375) (lf 4463113) (lf 4463113)) (node (lf 7933290003) (lf 14596199980078) (lf 7933290003) (lf 7933290003)) (node (lf 15725791765) (lf 31197026408) (lf 15725791765) (lf 15725791765)) (node (lf 131831) (lf 12254106903588) (lf 131831) (lf 131831))) (node (node (lf 40185481) (lf 83568) (lf 40185481) (lf 40185481)) (node (lf 64843431) (lf 17483234336852) (lf 64843431) (lf 64843431)) (node (lf 128735) (lf 9019312169836552) (lf 128735) (lf 128735)) (node (lf 9024755801373886) (lf 16789862930470) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 43330181) (lf 198961) (lf 8389848737566780) (lf 43330181)) (node (lf 14103629321) (lf 24979725340) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 14522669618212) (lf 35395) (lf 35395)) (node (lf 62771943) (lf 9020274779388940) (lf 62771943) (lf 62771943))) (node (node (lf 10346570253) (lf 215387) (lf 10346570253) (lf 10346570253)) (node (lf 8468586027) (lf 13768073439272) (lf 8468586027) (lf 8468586027)) (node (lf 14649955909) (lf 28366133296) (lf 14649955909) (lf 14649955909)) (node (lf 17343765097) (lf 9019451219403796) (lf 17343765097) (lf 17343765097))) (node (node (lf 75283) (lf 42807320) (lf 75283) (lf 75283)) (node (lf 15719492147) (lf 33870116916) (lf 15719492147) (lf 15719492147)) (node (lf 42567) (lf 5850244757067784) (lf 42567) (lf 42567)) (node (lf 32298555) (lf 8600951750447140) (lf 32298555) (lf 32298555))) (node (node (lf 16005659) (lf 12801165244432) (lf 16005659) (lf 16005659)) (node (lf 5660817894048293914) (lf 14526151952392) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 24422941) (lf 8600947992350728) (lf 24422941) (lf 24422941)) (node (lf 208131) (lf 6697972791801898) (lf 208131) (lf 208131)))) (node (node (node (lf 43855495) (lf 214327) (lf 9023168513626180) (lf 43855495)) (node (lf 25144153739) (lf 52465692) (lf 25144153739) (lf 25144153739)) (node (lf 30789700229) (lf 16385209064484) (lf 30789700229) (lf 30789700229)) (node (lf 61198025) (lf 6626363338413070) (lf 61198025) (lf 61198025))) (node (node (lf 11839114384516) (lf 202089) (lf 11839114384516) (lf 11839114384516)) (node (lf 14914706983) (lf 27409815592) (lf 14914706983) (lf 14914706983)) (node (lf 106063) (lf 17622163324978) (lf 106063) (lf 106063)) (node (lf 8813030826419378) (lf 16787447011348) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 4973805503337735172) (lf 51199006) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25414690469) (lf 27697650746) (lf 25414690469) (lf 25414690469)) (node (lf 126663) (lf 9017388024473608) (lf 126663) (lf 126663)) (node (lf 16807942717) (lf 6697147621204006) (lf 16807942717) (lf 16807942717))) (node (node (lf 15281266961550) (lf 26881331216) (lf 15281266961550) (lf 15281266961550)) (node (lf 8809175004832922) (lf 15349981412364) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 52837) (lf 5851894561392652) (lf 52837) (lf 52837)) (node (lf 206095) (lf 12255717516336) (lf 206095) (lf 206095))))) (node (node (node (node (lf 71303) (lf 198949) (lf 16791205107760) (lf 71303)) (node (lf 84517) (lf 27420301336) (lf 84517) (lf 84517)) (node (lf 34006726325) (lf 14526153525262) (lf 34006726325) (lf 34006726325)) (node (lf 120483) (lf 6204150601765900) (lf 120483) (lf 120483))) (node (node (lf 10464723799172) (lf 209221) (lf 10464723799172) (lf 10464723799172)) (node (lf 6588484109) (lf 12803044298782) (lf 6588484109) (lf 6588484109)) (node (lf 11547632701049924) (lf 29974124582) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 15195216429) (lf 8174064210298900) (lf 15195216429) (lf 15195216429))) (node (node (lf 7258857692533894) (lf 203659) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 10703752285149200) (lf 17479207775278) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 54106312) (lf 29980416062) (lf 54106312) (lf 54106312)) (node (lf 33353319) (lf 9018903611069476) (lf 33353319) (lf 33353319))) (node (node (lf 40185479) (lf 52512328) (lf 40185479) (lf 40185479)) (node (lf 10911423350197270) (lf 55623764) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 42571) (lf 9018624975064072) (lf 42571) (lf 42571)) (node (lf 6886012574028586078) (lf 9020140830095398) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 9705989) (lf 199979) (lf 16791473543218) (lf 9705989)) (node (lf 5299825134215644166) (lf 24979722268) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062194719) (lf 14525349788692) (lf 17062194719) (lf 17062194719)) (node (lf 61196997) (lf 9019312706707468) (lf 61196997) (lf 61196997))) (node (node (lf 53287563) (lf 221519) (lf 53287563) (lf 53287563)) (node (lf 25412589197) (lf 27690310686) (lf 25412589197) (lf 25412589197)) (node (lf 61182601) (lf 29975173162) (lf 61182601) (lf 61182601)) (node (lf 17486886587598) (lf 6274932737073172) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 9573450028423176) (lf 221567) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 5516420680164066322) (lf 17483234322478) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32941386437) (lf 17623383081064) (lf 32941386437) (lf 32941386437)) (node (lf 131829) (lf 8175715625236516) (lf 131829) (lf 131829))) (node (node (lf 56963721) (lf 66668158) (lf 56963721) (lf 56963721)) (node (lf 93877) (lf 14519709476872) (lf 93877) (lf 93877)) (node (lf 108187) (lf 9019449608791048) (lf 108187) (lf 108187)) (node (lf 17347443297) (lf 6274935689863210) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 69127) (lf 208177) (lf 16792815720508) (lf 69127)) (node (lf 14105727497) (lf 25189404) (lf 14105727497) (lf 14105727497)) (node (lf 104131) (lf 14523743364132) (lf 104131) (lf 104131)) (node (lf 64872167) (lf 9023160997433356) (lf 64872167) (lf 64872167))) (node (node (lf 4830534739116168196) (lf 213345) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 6589009423) (lf 48788520) (lf 6589009423) (lf 6589009423)) (node (lf 11687544079550476) (lf 17620552187952) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 12956660217206888) (lf 8597925945964564) (lf 12956660217206888) (lf 12956660217206888))) (node (node (lf 47000211) (lf 26221245468) (lf 47000211) (lf 47000211)) (node (lf 8201194005) (lf 25012237366) (lf 8201194005) (lf 8201194005)) (node (lf 6165082517612825622) (lf 8172413332232200) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66451131) (lf 9023576535522340) (lf 66451131) (lf 66451131))) (node (node (lf 24394253) (lf 19356727312) (lf 24394253) (lf 24394253)) (node (lf 25685227163) (lf 16383591111688) (lf 25685227163) (lf 25685227163)) (node (lf 58043085) (lf 9023572777425928) (lf 58043085) (lf 58043085)) (node (lf 198921) (lf 9020141366966314) (lf 198921) (lf 198921)))) (node (node (node (lf 5509485063) (lf 210235) (lf 9023993147353156) (lf 5509485063)) (node (lf 16105367230114) (lf 49180) (lf 16105367230114) (lf 16105367230114)) (node (lf 8036082504795268) (lf 17620549042212) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29153899) (lf 6626913094231054) (lf 29153899) (lf 29153899))) (node (node (lf 14041895736452) (lf 200045) (lf 14041895736452) (lf 14041895736452)) (node (lf 5444222897855679502) (lf 45112364) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 11759152057324558) (lf 15968178841148) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 13097123365570612) (lf 6203878945082404) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 4974933053049678340) (lf 99880) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32930883221) (lf 33871689786) (lf 32930883221) (lf 32930883221)) (node (lf 111193) (lf 6625950216243208) (lf 111193) (lf 111193)) (node (lf 6849983639568037948) (lf 8385997494050854) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 25443869) (lf 37797904) (lf 25443869) (lf 25443869)) (node (lf 96829) (lf 16385202773004) (lf 96829) (lf 96829)) (node (lf 54887) (lf 6625950753114124) (lf 54887) (lf 54887)) (node (lf 205077) (lf 6697973597108272) (lf 205077) (lf 205077))))) (node (node (node (node (lf 75403) (lf 207141) (lf 6697973865543730) (lf 75403)) (node (lf 5262036981152760836) (lf 39903256) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 33872508084) (lf 16385203297294) (lf 33872508084) (lf 33872508084)) (node (lf 117349) (lf 6907838048785420) (lf 117349) (lf 117349))) (node (node (lf 13764334260868) (lf 218441) (lf 13764334260868) (lf 13764334260868)) (node (lf 14642600461) (lf 12528165346334) (lf 14642600461) (lf 14642600461)) (node (lf 52793029) (lf 16797526452262) (lf 52793029) (lf 52793029)) (node (lf 6561611424266754092) (lf 6203876797598740) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 14177456166022) (lf 211325) (lf 14177456166022) (lf 14177456166022)) (node (lf 46487696) (lf 52465710) (lf 46487696) (lf 46487696)) (node (lf 53579920) (lf 17622166470718) (lf 53579920) (lf 53579920)) (node (lf 126695) (lf 6908253586874404) (lf 126695) (lf 126695))) (node (node (lf 41758343) (lf 54085198) (lf 41758343) (lf 41758343)) (node (lf 10915272581729302) (lf 57440) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6237280849675981850) (lf 8174474916549640) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6885977045520137278) (lf 9020278269049894) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 18106885) (lf 208171) (lf 8175856285416508) (lf 18106885)) (node (lf 30913938566) (lf 25186332) (lf 30913938566) (lf 30913938566)) (node (lf 34275686047) (lf 28358793236) (lf 34275686047) (lf 34275686047)) (node (lf 60132005) (lf 9019450145661964) (lf 60132005) (lf 60132005))) (node (node (lf 53302923) (lf 217429) (lf 53302923) (lf 53302923)) (node (lf 25412586125) (lf 33864349726) (lf 25412586125) (lf 25412586125)) (node (lf 20748875) (lf 17620550615082) (lf 20748875) (lf 20748875)) (node (lf 34154073294) (lf 12114520465428) (lf 34154073294) (lf 34154073294))) (node (node (lf 23794622089) (lf 13421542128656) (lf 23794622089) (lf 23794622089)) (node (lf 6556824359486610) (lf 24474840116) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 7755433910044820) (lf 34415116396) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 131801) (lf 9020140561659940) (lf 131801) (lf 131801))) (node (node (lf 15481371) (lf 28505325652) (lf 15481371) (lf 15481371)) (node (lf 95803) (lf 15346759126024) (lf 95803) (lf 95803)) (node (lf 8811378329097370) (lf 12937543579656) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 67501308) (lf 8174891796815914) (lf 67501308) (lf 67501308)))) (node (node (node (lf 18632199) (lf 207155) (lf 15968448335934) (lf 18632199)) (node (lf 87595) (lf 47212572) (lf 87595) (lf 87595)) (node (lf 5840189336398889988) (lf 14525353983012) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60657319) (lf 9023985631160332) (lf 60657319) (lf 60657319))) (node (node (lf 4830535840239196676) (lf 220075) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 14911036943) (lf 54041640) (lf 14911036943) (lf 14911036943)) (node (lf 11688645605230604) (lf 12943177316402) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 12956660216680496) (lf 9020275853130772) (lf 12956660216680496) (lf 12956660216680496))) (node (node (lf 76309) (lf 99868) (lf 76309) (lf 76309)) (node (lf 10840916898629652) (lf 27696602166) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 126681) (lf 5850382196022280) (lf 126681) (lf 126681)) (node (lf 65922747) (lf 6626366559638566) (lf 65922747) (lf 65922747))) (node (node (lf 16530959) (lf 37769232) (lf 16530959) (lf 16530959)) (node (lf 25416259227) (lf 14519710525452) (lf 25416259227) (lf 25416259227)) (node (lf 49759) (lf 5780426305054732) (lf 49759) (lf 49759)) (node (lf 198925) (lf 15965763981354) (lf 198925) (lf 198925)))) (node (node (node (lf 4758336132710927364) (lf 198973) (lf 16799526607980) (lf 4758336132710927364)) (node (lf 88621) (lf 14045636759580) (lf 88621) (lf 88621)) (node (lf 20746823) (lf 14523475451942) (lf 20746823) (lf 20746823)) (node (lf 29152811) (lf 8386818906552334) (lf 29152811) (lf 29152811))) (node (node (lf 10615528967) (lf 197999) (lf 10615528967) (lf 10615528967)) (node (lf 6589012497) (lf 26888671276) (lf 6589012497) (lf 6589012497)) (node (lf 54367887) (lf 29979891772) (lf 54367887) (lf 54367887)) (node (lf 64349909) (lf 8174203796737060) (lf 64349909) (lf 64349909))) (node (node (lf 28635902613) (lf 83502) (lf 28635902613) (lf 28635902613)) (node (lf 47532693) (lf 52478024) (lf 47532693) (lf 47532693)) (node (lf 25473609) (lf 8385168833792008) (lf 25473609) (lf 25473609)) (node (lf 34023008957) (lf 6697285060158502) (lf 34023008957) (lf 34023008957))) (node (node (lf 25442841) (lf 20411594776) (lf 25442841) (lf 25442841)) (node (lf 8202770973) (lf 14519711049742) (lf 8202770973) (lf 8202770973)) (node (lf 54851) (lf 11288812996620) (lf 54851) (lf 54851)) (node (lf 217369) (lf 8386823469955120) (lf 217369) (lf 217369)))))) (node (node (node (node (node (lf 9739) (lf 215325) (lf 8598067143015472) (lf 9739)) (node (lf 20003) (lf 20426280984) (lf 20003) (lf 20003)) (node (lf 16793233949) (lf 15347297571854) (lf 16793233949) (lf 16793233949)) (node (lf 117443) (lf 6274244468558860) (lf 117443) (lf 117443))) (node (node (lf 20573393543) (lf 209815) (lf 20573393543) (lf 20573393543)) (node (lf 8199099941) (lf 17345794844700) (lf 8199099941) (lf 8199099941)) (node (lf 60661447) (lf 15349719791654) (lf 60661447) (lf 60661447)) (node (lf 65918635) (lf 5851895635134484) (lf 65918635) (lf 65918635))) (node (node (lf 21378702987) (lf 215409) (lf 21378702987) (lf 21378702987)) (node (lf 6588486161) (lf 33868019756) (lf 6588486161) (lf 6588486161)) (node (lf 32132404879) (lf 17617452574268) (lf 32132404879) (lf 32132404879)) (node (lf 66448053) (lf 6204153822991396) (lf 66448053) (lf 66448053))) (node (node (lf 7471476828873860) (lf 47269428) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 32932981397) (lf 53534796) (lf 32932981397) (lf 32932981397)) (node (lf 56994457) (lf 6274243931687944) (lf 56994457) (lf 56994457)) (node (lf 17626208790748) (lf 9019453635322918) (lf 17626208790748) (lf 17626208790748)))) (node (node (node (lf 6836920372497540) (lf 207143) (lf 8175854943239218) (lf 6836920372497540)) (node (lf 12392634598532) (lf 7473126079240216) (lf 12392634598532) (lf 12392634598532)) (node (lf 8471211551) (lf 15346493835284) (lf 8471211551) (lf 8471211551)) (node (lf 30726757) (lf 6274931663331340) (lf 30726757) (lf 30726757))) (node (node (lf 7085579) (lf 216397) (lf 7085579) (lf 7085579)) (node (lf 5408123594653062156) (lf 24200636446) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 56988357) (lf 14525087119402) (lf 56988357) (lf 56988357)) (node (lf 17075330607) (lf 11427325692948) (lf 17075330607) (lf 17075330607))) (node (node (lf 4464137) (lf 219517) (lf 4464137) (lf 4464137)) (node (lf 7933291059) (lf 57390) (lf 7933291059) (lf 7933291059)) (node (lf 108179) (lf 17620557430852) (lf 108179) (lf 108179)) (node (lf 64868023) (lf 6626916047021092) (lf 64868023) (lf 64868023))) (node (node (lf 9857674860046344) (lf 83552) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50163367) (lf 34157427836) (lf 50163367) (lf 50163367)) (node (lf 113307) (lf 12112909852680) (lf 113307) (lf 113307)) (node (lf 34290392767) (lf 8389845784776742) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 39131781) (lf 216367) (lf 8598481070491708) (lf 39131781)) (node (lf 14103629349) (lf 45111324) (lf 14103629349) (lf 14103629349)) (node (lf 34141467806) (lf 17622155460628) (lf 34141467806) (lf 34141467806)) (node (lf 29150759) (lf 8597924872222732) (lf 29150759) (lf 29150759))) (node (node (lf 10346568203) (lf 218455) (lf 10346568203) (lf 10346568203)) (node (lf 12942525941900) (lf 29383720) (lf 12942525941900) (lf 12942525941900)) (node (lf 54367883) (lf 14526162438192) (lf 54367883) (lf 54367883)) (node (lf 17343766121) (lf 6697282644239380) (lf 17343766121) (lf 17343766121))) (node (node (lf 46473869) (lf 26212326424) (lf 46473869) (lf 46473869)) (node (lf 92725) (lf 28501387316) (lf 92725) (lf 92725)) (node (lf 45639) (lf 17624990548084) (lf 45639) (lf 45639)) (node (lf 32831083) (lf 13491057494052) (lf 32831083) (lf 32831083))) (node (node (lf 49100435) (lf 11839088900112) (lf 49100435) (lf 49100435)) (node (lf 16524273195) (lf 14525078206472) (lf 16524273195) (lf 16524273195)) (node (lf 25475613) (lf 13074982534152) (lf 25475613) (lf 25475613)) (node (lf 204035) (lf 6626916852327466) (lf 204035) (lf 204035)))) (node (node (node (lf 39657095) (lf 220469) (lf 9023992342046782) (lf 39657095)) (node (lf 5372024291182269986) (lf 14043757704220) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 28641168005) (lf 28362987556) (lf 28641168005) (lf 28641168005)) (node (lf 12674084653025352) (lf 8174200843947022) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 27552717445) (lf 209251) (lf 27552717445) (lf 27552717445)) (node (lf 14914706987) (lf 66649128) (lf 14914706987) (lf 14914706987)) (node (lf 53840525) (lf 29977270322) (lf 53840525) (lf 53840525)) (node (lf 64349875) (lf 8600949602963476) (lf 64349875) (lf 64349875))) (node (node (lf 11422413333) (lf 33855407644) (lf 11422413333) (lf 11422413333)) (node (lf 47539877) (lf 34139077686) (lf 47539877) (lf 47539877)) (node (lf 114375) (lf 5850794512885768) (lf 114375) (lf 114375)) (node (lf 17346914925) (lf 9018903879504934) (lf 17346914925) (lf 17346914925))) (node (node (lf 15277104901262) (lf 12388862552080) (lf 15277104901262) (lf 15277104901262)) (node (lf 33737762475) (lf 14523737072652) (lf 33737762475) (lf 33737762475)) (node (lf 130783) (lf 8172963624921100) (lf 130783) (lf 130783)) (node (lf 208141) (lf 6626917657633840) (lf 208141) (lf 208141))))) (node (node (node (node (lf 75397) (lf 217375) (lf 15966569287728) (lf 75397)) (node (lf 85667) (lf 24467500056) (lf 85667) (lf 85667)) (node (lf 5696916990821685276) (lf 15349713500174) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 118467) (lf 11426251951116) (lf 118467) (lf 118467))) (node (node (lf 27015844485) (lf 202053) (lf 27015844485) (lf 27015844485)) (node (lf 14645746219) (lf 33855430684) (lf 14645746219) (lf 14645746219)) (node (lf 102985) (lf 15971282112550) (lf 102985) (lf 102985)) (node (lf 16806894181) (lf 6625951826855956) (lf 16806894181) (lf 16806894181))) (node (node (lf 27824823947) (lf 202101) (lf 27824823947) (lf 27824823947)) (node (lf 10699422554935312) (lf 47212590) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 54368913) (lf 15350799829054) (lf 54368913) (lf 54368913)) (node (lf 34021427925) (lf 6907841270010916) (lf 34021427925) (lf 34021427925))) (node (node (lf 14433815) (lf 51211318) (lf 14433815) (lf 14433815)) (node (lf 8470160935) (lf 54050894) (lf 8470160935) (lf 8470160935)) (node (lf 47691) (lf 11425715080200) (lf 47691) (lf 47691)) (node (lf 17419646122172) (lf 12941570111526) (lf 17419646122172) (lf 17419646122172)))) (node (node (node (lf 9703941) (lf 219433) (lf 13492936542258) (lf 9703941)) (node (lf 8034429470852228) (lf 21231582236) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17062196767) (lf 14523470733332) (lf 17062196767) (lf 17062196767)) (node (lf 30722597) (lf 12113446723596) (lf 30722597) (lf 30722597))) (node (node (lf 37558923) (lf 215375) (lf 37558923) (lf 37558923)) (node (lf 23801976461) (lf 8949633572697118) (lf 23801976461) (lf 23801976461)) (node (lf 31325522569) (lf 14526160865322) (lf 31325522569) (lf 31325522569)) (node (lf 6597218146260130862) (lf 6626364143719444) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 6581131785) (lf 215423) (lf 6581131785) (lf 6581131785)) (node (lf 15450533427) (lf 17344989535278) (lf 15450533427) (lf 15450533427)) (node (lf 6128138514200037396) (lf 16386429344872) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 126697) (lf 8597240898675748) (lf 126697) (lf 126697))) (node (node (lf 40184457) (lf 99952) (lf 40184457) (lf 40184457)) (node (lf 25683650215) (lf 14518635730952) (lf 25683650215) (lf 25683650215)) (node (lf 114331) (lf 6626912288924680) (lf 114331) (lf 114331)) (node (lf 8989227831901374) (lf 17614499797030) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 51718789) (lf 201009) (lf 8600954971672636) (lf 51718789)) (node (lf 6587435529) (lf 23580) (lf 6587435529) (lf 6587435529)) (node (lf 38467) (lf 15347303339044) (lf 38467) (lf 38467)) (node (lf 64869095) (lf 13487836268556) (lf 64869095) (lf 64869095))) (node (node (lf 6047406597) (lf 218459) (lf 6047406597) (lf 6047406597)) (node (lf 6589011471) (lf 24184383528) (lf 6589011471) (lf 6589011471)) (node (lf 14649955853) (lf 29976746032) (lf 14649955853) (lf 14649955853)) (node (lf 15195230769) (lf 6909076073117716) (lf 15195230769) (lf 15195230769))) (node (node (lf 13380115) (lf 39880216) (lf 13380115) (lf 13380115)) (node (lf 7126927893) (lf 34138553396) (lf 7126927893) (lf 7126927893)) (node (lf 60999) (lf 5990982246471688) (lf 60999) (lf 60999)) (node (lf 66976507) (lf 9023164218658852) (lf 66976507) (lf 66976507))) (node (node (lf 7612941) (lf 37763088) (lf 7612941) (lf 7612941)) (node (lf 5660817894048289818) (lf 15971274248200) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 32815693) (lf 9023160460562440) (lf 32815693) (lf 32815693)) (node (lf 209815) (lf 8175716430542890) (lf 209815) (lf 209815)))) (node (node (node (lf 52252295) (lf 217399) (lf 16381571029060) (lf 52252295)) (node (lf 31590275755) (lf 53516316) (lf 31590275755) (lf 31590275755)) (node (lf 30791797381) (lf 16795915315236) (lf 30791797381) (lf 30791797381)) (node (lf 61197001) (lf 6626775655276558) (lf 61197001) (lf 61197001))) (node (node (lf 14038137640068) (lf 207209) (lf 14038137640068) (lf 14038137640068)) (node (lf 14910508559) (lf 27678252072) (lf 14910508559) (lf 14910508559)) (node (lf 14918915599) (lf 14525360274492) (lf 14918915599) (lf 14918915599)) (node (lf 125557) (lf 17612083877908) (lf 125557) (lf 125557))) (node (node (lf 4974931403244577796) (lf 17587240) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 32932981427) (lf 28502960186) (lf 32932981427) (lf 32932981427)) (node (lf 102039) (lf 5851894024521736) (lf 102039) (lf 102039)) (node (lf 16807934525) (lf 6908253855309862) (lf 16807934525) (lf 16807934525))) (node (node (lf 7824008685366414) (lf 27418204176) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8809175004828826) (lf 14526153000972) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 54885) (lf 5992632050796556) (lf 54885) (lf 54885)) (node (lf 216337) (lf 8386136275182640) (lf 216337) (lf 216337))))) (node (node (node (node (lf 75399) (lf 199973) (lf 17615841974320) (lf 75399)) (node (lf 7125357093) (lf 27688737816) (lf 7125357093) (lf 7125357093)) (node (lf 34006726317) (lf 15971275821070) (lf 34006726317) (lf 34006726317)) (node (lf 124611) (lf 6274519346467852) (lf 124611) (lf 124611))) (node (node (lf 13763258682500) (lf 211273) (lf 13763258682500) (lf 13763258682500)) (node (lf 14642600485) (lf 41439262) (lf 14642600485) (lf 14642600485)) (node (lf 5912387942937561096) (lf 16383598976038) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 16805829165) (lf 11289886738452) (lf 16805829165) (lf 16805829165))) (node (node (lf 14175577117830) (lf 215971) (lf 14175577117830) (lf 14175577117830)) (node (lf 10703752284622864) (lf 48788526) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 27702431888) (lf 16385215880254) (lf 27702431888) (lf 27702431888)) (node (lf 33353271) (lf 6274934884556836) (lf 33353271) (lf 33353271))) (node (node (lf 48050839) (lf 52528712) (lf 48050839) (lf 48050839)) (node (lf 10915272581735462) (lf 55631956) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 63051) (lf 6204150064894984) (lf 63051) (lf 63051)) (node (lf 6886012574028577854) (lf 6909215927991334) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 18094597) (lf 203051) (lf 17616110409778) (lf 18094597)) (node (lf 5299825683971458054) (lf 20508) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062190623) (lf 15349983509524) (lf 17062190623) (lf 17062190623)) (node (lf 61196965) (lf 6697281570497548) (lf 61196965) (lf 61196965))) (node (node (lf 44899979) (lf 211285) (lf 44899979) (lf 44899979)) (node (lf 25413638821) (lf 28495620126) (lf 25413638821) (lf 25413638821)) (node (lf 31329718921) (lf 16383600024618) (lf 31329718921) (lf 31329718921)) (node (lf 34154075366) (lf 6626776460582932) (lf 34154075366) (lf 34154075366))) (node (node (lf 19499129481) (lf 13420736819216) (lf 19499129481) (lf 19499129481)) (node (lf 5516420955041973266) (lf 29409326) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 29718055573) (lf 31999188076) (lf 29718055573) (lf 29718055573)) (node (lf 125673) (lf 12941301676068) (lf 125673) (lf 125673))) (node (node (lf 14863981684872) (lf 66684542) (lf 14863981684872) (lf 14863981684872)) (node (lf 93849) (lf 14521856968712) (lf 93849) (lf 93849)) (node (lf 128715) (lf 6697968228399112) (lf 128715) (lf 128715)) (node (lf 17347437153) (lf 6626779413372970) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 3936775) (lf 197939) (lf 17617452587068) (lf 3936775)) (node (lf 10421727417093156) (lf 29383708) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 100933) (lf 15348377084964) (lf 100933) (lf 100933)) (node (lf 62770887) (lf 16786373269516) (lf 62770887) (lf 62770887))) (node (node (lf 4830535838627795972) (lf 215393) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14911036967) (lf 24989692968) (lf 14911036967) (lf 14911036967)) (node (lf 11688643591178252) (lf 17622162800688) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 12955629021876272) (lf 9020138414176276) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 47001235) (lf 17948) (lf 47001235) (lf 47001235)) (node (lf 15719492133) (lf 8949636793922614) (lf 15719492133) (lf 15719492133)) (node (lf 111315) (lf 9639008671752) (lf 111315) (lf 111315)) (node (lf 66975475) (lf 9023988852385828) (lf 66975475) (lf 66975475))) (node (node (lf 8194894349) (lf 17336668010512) (lf 8194894349) (lf 8194894349)) (node (lf 33738816187) (lf 16795907975176) (lf 33738816187) (lf 33738816187)) (node (lf 66435797) (lf 9023985094289416) (lf 66435797) (lf 66435797)) (node (lf 201993) (lf 13079545936938) (lf 201993) (lf 201993)))) (node (node (node (lf 9808650761) (lf 212283) (lf 16798721300584) (lf 9808650761)) (node (lf 16103487915146) (lf 57372) (lf 16103487915146) (lf 16103487915146)) (node (lf 8036632260609156) (lf 17614231354916) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 32299627) (lf 6697969033705486) (lf 32299627) (lf 32299627))) (node (node (lf 14041896524420) (lf 203117) (lf 14041896524420) (lf 14041896524420)) (node (lf 5444222897720151054) (lf 24204306476) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 11759152057322510) (lf 15971287879740) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 13096641922902068) (lf 6274247689784356) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 24333593235) (lf 45172268) (lf 24333593235) (lf 24333593235)) (node (lf 49638053) (lf 34140126266) (lf 49638053) (lf 49638053)) (node (lf 25473621) (lf 6696318960945160) (lf 25473621) (lf 25473621)) (node (lf 6849983638762731580) (lf 8597103728156710) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 25443865) (lf 37806096) (lf 25443865) (lf 25443865)) (node (lf 8202775085) (lf 16795909023756) (lf 8202775085) (lf 8202775085)) (node (lf 58983) (lf 6696319497816076) (lf 58983) (lf 58983)) (node (lf 206101) (lf 6909079831214128) (lf 206101) (lf 206101))))) (node (node (node (node (lf 83595) (lf 208165) (lf 12943180724274) (lf 83595)) (node (lf 5263725831013024772) (lf 33862776856) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33872508076) (lf 16795909548046) (lf 33872508076) (lf 33872508076)) (node (lf 28627557) (lf 8174475453420556) (lf 28627557) (lf 28627557))) (node (node (lf 71179) (lf 203083) (lf 71179) (lf 71179)) (node (lf 8199096845) (lf 12803044301854) (lf 8199096845) (lf 8199096845)) (node (lf 31325523653) (lf 17620549566502) (lf 31325523653) (lf 31325523653)) (node (lf 6561611630827837484) (lf 6274245542300692) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 74257) (lf 212349) (lf 74257) (lf 74257)) (node (lf 46487696) (lf 53516334) (lf 46487696) (lf 46487696)) (node (lf 43603) (lf 15971289976900) (lf 43603) (lf 43603)) (node (lf 126647) (lf 8174890991509540) (lf 126647) (lf 126647))) (node (node (lf 48053911) (lf 54101582) (lf 48053911) (lf 48053911)) (node (lf 50163379) (lf 66123872) (lf 50163379) (lf 50163379)) (node (lf 114397) (lf 11700592989192) (lf 114397) (lf 114397)) (node (lf 34560931575) (lf 8176265649489958) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 37032581) (lf 216365) (lf 13081961856060) (lf 37032581)) (node (lf 15829951136902) (lf 29380636) (lf 15829951136902) (lf 15829951136902)) (node (lf 34275683999) (lf 16383594257428) (lf 34275683999) (lf 34275683999)) (node (lf 16798750967972) (lf 6697968765270028) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 7118946179815563) (lf 218453) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6626779844921484) (lf 34132786206) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 5948486421909898250) (lf 17622161227818) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 17486886587598) (lf 8385995078131732) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 38084233) (lf 13425300239376) (lf 38084233) (lf 38084233)) (node (lf 8527424343074466) (lf 25011713076) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8600134121530516) (lf 34418262124) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 119513) (lf 8175853064191012) (lf 119513) (lf 119513))) (node (node (lf 15482395) (lf 33874049120) (lf 15482395) (lf 15482395)) (node (lf 8471737907) (lf 14522662278152) (lf 8471737907) (lf 8471737907)) (node (lf 113245) (lf 8386818101245960) (lf 113245) (lf 113245)) (node (lf 197891) (lf 12117473255466) (lf 197891) (lf 197891)))) (node (node (node (lf 37556871) (lf 208179) (lf 8600955240108094) (lf 37556871)) (node (lf 7931189803) (lf 12806265531420) (lf 7931189803) (lf 7931189803)) (node (lf 5840189336935760900) (lf 15349987703844) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 119401) (lf 5851894829828110) (lf 119401) (lf 119401))) (node (node (lf 23257750155) (lf 221537) (lf 23257750155) (lf 23257750155)) (node (lf 8468059687) (lf 55617576) (lf 8468059687) (lf 8468059687)) (node (lf 53843653) (lf 15349991373874) (lf 53843653) (lf 53843653)) (node (lf 124531) (lf 13488910010388) (lf 124531) (lf 124531))) (node (node (lf 7121152531) (lf 28496930844) (lf 7121152531) (lf 7121152531)) (node (lf 10844766129644564) (lf 28501911606) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 111255) (lf 6202225919532040) (lf 111255) (lf 111255)) (node (lf 65918651) (lf 6696735304340518) (lf 65918651) (lf 65918651))) (node (node (lf 5155429569463331854) (lf 19356733456) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684698795) (lf 14521858017292) (lf 25684698795) (lf 25684698795)) (node (lf 48719) (lf 5991532539160588) (lf 48719) (lf 48719)) (node (lf 199949) (lf 9023165023965226) (lf 199949) (lf 199949)))) (node (node (node (lf 4758337232222555140) (lf 203069) (lf 17624163474540) (lf 4758337232222555140)) (node (lf 6588487205) (lf 27405621276) (lf 6588487205) (lf 6588487205)) (node (lf 27038279) (lf 15348109172774) (lf 27038279) (lf 27038279)) (node (lf 28087851) (lf 9020137608869902) (lf 28087851) (lf 28087851))) (node (node (lf 10615537167) (lf 205711) (lf 10615537167) (lf 10615537167)) (node (lf 15179472429) (lf 27693980716) (lf 15179472429) (lf 15179472429)) (node (lf 62758599) (lf 16383604743228) (lf 62758599) (lf 62758599)) (node (lf 64349877) (lf 11429473176612) (lf 64349877) (lf 64349877))) (node (node (lf 28635900549) (lf 34350) (lf 28635900549) (lf 28635900549)) (node (lf 64318117) (lf 52486216) (lf 64318117) (lf 64318117)) (node (lf 25473561) (lf 8596275067897864) (lf 25473561) (lf 25473561)) (node (lf 34560404189) (lf 6908391294264358) (lf 34560404189) (lf 34560404189))) (node (node (lf 25442833) (lf 39860248) (lf 25442833) (lf 25442833)) (node (lf 16793237037) (lf 14521858541582) (lf 16793237037) (lf 16793237037)) (node (lf 6381115388755739682) (lf 8596275604768780) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 218393) (lf 8597929704060976) (lf 218393) (lf 218393)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43186b9484d21648455ff58195fe8eaa38d57fc38a8e3958257c95ea11888465848e2e0c9a3c28f18bba2f483fe0f393c207c821a8e795fd8f2cbb23c363c75848f6e58263c356095ea18196098efc3fe4f063bb3aa887a8edcbce3dd8e363d563b38eba38d87bca422eb8e2287b63af21e8bce8ac6333382a3318eacbd28ac63a72f4a11d0beca422eb82f9459cbb23c650974449095436cbc243890da46e922e459925e27a8b2e3ce63a311887398e7cd563cda39b17aa397498a393485908d8e3c3fa504638b29082f98e1cbd20cf838a0f763832608b798dfcb72275637b1d087158b3cbd28b3629f21da29d8ddca0608c6373046810e013636f1cca36b1e6a367435a36349090ed8d7ce8a8b7635b01f81e1434d256434518749591862aa4e433908e4630d481f43e881d29fcb0e29f6357498916348591618d4ce222eb8f158d3c64e84b634b2f4887a84742fb0be8a7d8d1cafa2f563433298ce18cfe11a013632b8ca8f2d8cecea23c5633731b84518cccbae29f632f3018ce18cae2e62f563272dd8f158c8c6ae798631f1cca31b48b90d98c5ce3a38c8c35487d22a48763133ac8eae30d630f00e81e93fbca423fb630b1749ff98c1cbce3ad887a3d763032908baa29f62ff2908a7d29dc8c229d62fb25d89d58bdca4229d51b746e91b58bcc2aa19e62ef0ce813b2428ae504dc1360058139385c64e8124dff37f8e1630d467319c87d98bac38608383cd439d11243962e7469a2e349592518b7cbc238b886a3cb62db84d8ee548fd24248f5247491a2d2298517745d8ee648b924524dc9368b5d17249091318b4d22e45d62cf21c833e84762cb48fa2c749092598b0cc9a3d4613784d923d8afca423848d0230d62bb37d8e0630d502346e9021402d24240262b73a28ee58acc32684762af0e183d110fc07a10f62ab2ea88c229e6163059a1618a9c0fe410d04248c8fa98a8cd0a35b629f3ad8cbb3928f5511fc41e32e847d898c41e8a7875a2b98cba898629f1078476888ce3a888629b3088c2a0ac86858a5cc2a30580c611e629302381e93ffd1ba3ff628f05981d98a2c08e84681d98a1d00240a627f09c81d986ee1ba40b622f329a27d07bc42688b41e7079801a07b62832c48ae589fc0d2120626b109a26989eccfa17481521346277329a1bd89cc0ce2b9510347f910189bc3fe4ff626b0aa86ea85f626705485c213462630378479897c16e13b625b22689a222f625726581ad271cb7a84689c607a51274689125894e1b240a624f0d18775892c2aa0238301891ccf234e61e3360a1e1890c90a013623f05181b588ec89a29688b988dc4263058c22120802e1a262330eba22988bc02a00e8482306868988ac14209281a5889cb062b9447f037847d888ccba2b96147027a145476d22a476621f0e4838e0134fbf48d8fbd886d06e3e28235885c2621874f7f3df8011884c0d213b8c16120620f092861d882c5b618862074109232426861d3e0cf820046203321a1ff3648cd187ecd0e2de61f748a91ed87cc89a3168a5a22f61ef2c18a7d42bc6ee870500348c90ad3e9cfa640061eb37c82e6489cf9648961e742d922a41b61e333a8c86877cd32871cbfe47992324704f2387190ad3c4cf122d28f21876c3a620561d709881a523cc8a223c61d30378ae5873cc9a33861cb448922347f9221871d23243e61c3106809215e844d86fc0d211e61bb48d909d86dc47211d802a30584f547dcc7610686fe1144f9f3e791f586cd232410504b10680a231e84593e2cf8a41251cf2ff8f9e47361af22980d62848cae24661ab188a1a7410923242661a33e291da334506b48d9069862c41a86884563008c0686261a3005801a11e8c1613b46630a78661867c3ae051851a20584ca41990f9866d0663ee619722880a231e88e9864c8a20288c7a23b4fef2c28a813e5cf963fb506748c9065863d04642cd23642c400b105800a02a866a1c6847d862c47a00a84ed3f2d1a23f261873f0a18348a911d85fcdce1a1617b10680a231e845585dc092076617347b903348a903185bcc5601c844185acd1205e84f1859cfba44581b60b588bd471cf8a4718bfd858cd0a13b423710480b6170846908cc23200a823574ae16274a86b279a61631ab86b6768610702c8c8a11a60fb83e8d9a360a10583ee0fa363a1016cde1626c19b2e1699b35858e1626c5859a6c2616316f85966d1615f05e8b79856c4961219af1256c16615781d924fc95a24f8ae55f6cd0a35c57d75f597da2b9615734384ed854cbce22498bd853cd0235a4ebb3af8eba30d614b0e1804d851c8a229c8c7223c4d033418d022de614346aa13f490917184ed17648b900d84dd24246a4f3f2f38ae63cf8b793e8cfa245961333aa8f1d35ecd0a13d4d7735e8c1635d612f0de87f21e6612b3448b791f5c7ba05d84f11f4c7d62dd87d1849ccf234c61230cc83820f7611f0e283d1846c16205a8b79845cc2a301809a11761130aa8681843c40a10f610b02381dd) (ReplayFast.packedGroup 6 0x27962673889191896e28619a621331a88e986dcf7e3f8619f0288c7a117616f3a78f51859c97a278615b2cb8ee9854d48e06b610735388663cd548f3e18fc1385ce16523525704c80820228a81490c0820228a7948dc34248cc0ca2b948d3234a2f50cdc336013514726989e2455914548bcbbe8be522b37ea2bd485c89a859400b1078009480c41286751ff38ba3b147ecbd2854443f318843d47ac42286d51e3108a211472c40e89951c3314a25946ec49285646631058661468c49a8415113102a16d119c40e119466b1058669199c416199466f105866d11ac40e11a44d310484d1132c41213244d710484d5133c41213348b722688b522ec89a22e48bf22688bd110c40a11049e72ef89e5298ca3e2984bd72ee8bd53cbcbc23cb43bf2f183bd3cccbc23cc4f2b2f08f293cecbc23ce49f32ef89f127bcbbe27b49e32ef89e127acbbe27a443b1028439418d11241850cf44490cd463d1ba463513f46e913d405d1ba405513b46e91393e1d22a3e14fe748a8fe53ebd22a3eb4f8348d8f81446d236446502f48d902d467d23647a514f485914d41fd21641f4fdf4858fdd416d2164164aab48b8aa9450d242450514b4909149462d25646250eb49590e9421d256421510f4439201466d10e478512b443912925fd1a225f4fdb4688fd93ecd1a23ec4feb47f8fe92ffd2322ff4f7f48c8f7d465d23247e4fd348c8fd12ffd1c22ff51934728bfd2ced19a2ce518f4678b39462d1922ce51434658b392aad18a2aa513f4638aa925fd14225f4f9b44f897d004cf9a0044f8f3e380113e1cf86004446f103846d89dcbba8d1625f1b58dce0ab87461a04a772c18baa29d61f70c983d13cdcbc23cd52f32f392f187ccb168b161bf2f4a2ad862c4268bc617f01da1f185ac41289e6163108a25d855c41e86f6123108a161847c42685f611332c97d9584c4228554d7b1088d79117c41a117445b1068459238c8a223848ef22888ed376ca4a37647d710887d50adca4e0ad44531068451115c41a115444f106844d120c41e12044e710884e511ec41e11e4477107847511cc41e11c4a872908a8529eca4229e4a832908a81264c8aa26448e722888e523ac8a223a491b229891913dc42213d44eb10884e913cc42213c44ef10884ed285cbca2854f5f2f38f5d3d4cbce3d4468710986851a2c4261a24683109868119ec42619e467f109867d583c42684443db2f483d90f3cbd20f343d32f483d13d5cbce3d54f5b2f38f59582c8728e156073a7a3b5580c41e89d55ff108a16957ec55686255f72f4a12157cc3220db43df2f483dd57bc9062b955eb8b3877554dc02e0c35413491804d0f5cbd20f553c301f81294bcce468b052ef0cf8ae545ccbca2408ae5385d60645c8b0a29095fe58392ee4bc83fa0ff83ea50493c254d8bd20c992461dc876e57a884257b95f257e880e8b182f20bd804e085a2ee0f38e5a38d8e320e2961219f95f63da8e1557acafa0fe94120fa95362ee95fe5838ba61dc876e57b95f2203960a3dca3468ac91a657d92560de8e9219390ea1e6884a57a52472f4a2e9252c94a2b9520f29699a545fcde64915173483960257f960e45c9605447e1f644751732bb8bba2c48a3e2e983fa0ff83ea50493c254d8bd20c9a2c61db82ba57c877257b880e3798a6245c917e49091ba49690ca1af864e57da3ae84796122118e8a3daa3d9483e2d6580513736d920e44d515346e9151491ca3e2e9880e49162d758183fa8b563ef31b8ce18b5d41258195fa57f960e8fb8af228f8ba60fa95368ac95f62008e921dca2d657b92473b982d6491632b1189f298accbd22eea3ae8aca2ce584884657c8e8a38ba3298fbd60e3da96121dc95ee0b5a2d62038a3e2bc8ba6298917e46e90ca1af83ea54da3ae1db95f619395f18b5cde61dc95ed24ae2d624a63eb083821601363df1bc87758cdc41a8cd63bf3a98ea230d638f2d38b763c7632f48b9135406d11240662c70c981260db622f1bc8835494d2562f092523cb50b748a90b557fd6068e396068b18e9e3dd95fe8f78bce38d8f5232ea3be560960a57a860618d95f20c98b1a57d92ee88b81260db87728bc883657b87f21939fcd88bd58257c95ea118960a18186364bb95fa332a22e2b98cae27f847e35ca32e7b8622f2da999263ea22e0f362c7584960657f95f68b196098f9ce962f088528f6ce2e3cb62c73db876e1dc95f257b8e2e8f8a3da43be2c643b63e33a588528d362fb8be89e18f7c3ea54d42fb2c382f932ecbd221f8cb98f6ce962f08f2e21695e98f5c1ce0134a5f28f8a5d8ccc8fa24c508f485908e17a520f48b920d3e4cb0a8cc4e2300491a23e442fb38882f929fca422eb8a7d8f4c3922628b798a7cbce8a755ff58183ea57f63cf2b7836d6c8d1ba45f5afb6e59afa1239b21455d25645563c73aa882a3838f158f0ceaa20a86718ecc8668e855ff57f95358ccca428cc639f2a58a921ce4a772908a758aaca428aa55ff581a3b28b395fd431d242)) (q (ReplayFast.packedGroup 6 0x4fe9479500cbd25009451503c3e250354032f495320fe9401503c3ea50353fb0fb93f954ad52a0fa9469993ceda520506b054859e41a861d992d52e0fa946d991ccb2855664301a84391cbcbca2f4872d65ccbca2f4859a16c997260e872f05b80d208e472b1cb8aa61ca663f2c48b1a04c663b01b88b686181a998dc05e8436173315a63285c8d3594fcc86312a53e98cc06a843662f255a19598accfa168862641ad06a13461a702d8c8a16a86268698469989cbda2fa8d35988c0fe987d12a3ed661b051859613466173558f31984cdce1a0658701f826e961660f2c28bae382a2f58ffcbb28ff660b2578c6a02288ed981cb8a2f561e330fa1e1980d42629d94298fece968fe65ff034a56d97ecd4a97c8f2a2a48a9e2f5a5f790d89e197cd262499916246d89e22a38bd597bcb0e04682f60db65eb2be8315979dc5278c85467fd65e313a84f60598591977c08a31a895e23a65db159809207a65d748491b196acbae2ec88f171ccc723c45b0b6c284a212584aa6b75b0b71c84a61239b0971ce5aa6b85bcf71c960e6f35b636d884a61239b0d6d8df021229b61974c35e0c265bf974a5be70c85166fa65bf148a5bd974dc8a79b85127e8450f143851a14f9e21143dc421439bf9973c01a00e8305972c01600b8305971c48e1259e3100cc03200d8e416f2c07201e806a6f265c331d845196fc54678565bb024844d387cbae3878f0d96dde267a8850a79165b31a89de5700de4a700853a7a965af34284e996ac49a77a5e13784a5aa145851271d65ab79685226f95e137e49e121519c2d968e5a296a9fda13f9e5996ac50a1459e2d969c03a0c465a37e49f6a14b9e11967e11a95581d9966e2f60c465970238311964cba206883b1963ccb2914658b2e18bd5087c222087804d961c15e07765833778a7595fc09a2a1657b02680a229e65773078c2635c65733018d7195bc4823918cb23d7656b2cb89e1958e2f6958a2fd959e2fe8bd82aa958c09e0c0655f2d28b4e1f7655b88884818aacb068aa62fb219a2f9955c08e0258a798becd5623e897a8be8f398fae5268faa14b94983da0f5833a85265533908f59953ce923b9654b057822d951cbfe22e6543302867d94fccd694ed19a40f65373a5831594cc38a0f5652f2af8ade25c652b14b9e19949c3820cc83d1948e49622d62b30e0a2b1947ccd603f8fb2477651b8f890ee8f965172818a31944c07e07762eb25e89e95d5c33a8ba566b5d58d5259a650f3a48d223ba650b193884e1fda039941d18e49346bf298a4c61af650340c8fc193fcd2e3ba5553554a50293f9f6e14f9c29940c4fe14a852670c64ff143851271455535549e326f8851a78355535549bde14c9e1593ec4fe14b85267e8562314385167fd555314185026fa5537005953554fcc76117553b54f953a21b885a554553b54e885e588553f557885221a953d557c862212886655764f702788f18b9cf368b98bd593cc9622508ae593bcca23278ae593acb82298544b2bb8af62bc9449939e3be932cc663c46323932a4e68c8a049939c69a1a89e79932deae932a0b5938ce2e0c5c3162f564df08683cd225cbd22f38895936da7e3b69a91935c8b229764d300684ed933c15216784c9932c69281c526b1378c35439d0e649a64c76c890c98c7e3e6214831a1938e2e8c7925d930c31a8d9c64e2148e2e8f8a3661cc506b41a909d494cf9e34d431749491a50c2c3160078309478c16e0134f9b4718f99351c16e4784cf733d8d4646464bf2818a3592ece8a45f4bff2ff911592dcd0a13b64b305984ed4f0c0c64f064af22a8b7992acc9a8c463fb216a3f98f0c38a8f064a7024845d928d19244988b5927ceb61f64b332cc89b1926c442925d12a40f64933598d6230d492b0b58929923c38608783cd90bcd4a3a2a2e290b8f3207c88460f6648b2468ae5921ce2e2aa925d920c8ae275647f31c88e191ec98a275647705781d991cceb63d7646f0ca836d91acb2e26c646725e9189918caba2b8836d917c096239645b31c88ed915c8fa85962ef2e08aee22ca2ed914c0d2120644f9058f1d912ceaa20a8f1d911cf763a7a44338d8f513cbce2e3cb643f2608a1590ecc7a23c643745891b190cc90228c642f8b891563a28d4a3ca8a9e27b642b21f83d1909d1624988f3524dc8b22e48936297513f2f0831a38b913e4998f29908c9e28d58f29907c15e078641b2e582ce3798a61905cb6e2756413392887e3d7640f21ea405902c02e0c064073ad8f55900d162407413b03381398ffe3be2de63fb3538f318fdc08e07663f32cb8f298f6ccea30f8cd634da3b746791d58ecc38a0f7638700e8301283cd022838991279c8fa27963472618b790d0c15e07a43370d083358bee35627862f345391798bbca5e84f91aa2f5492b2e488b224a8a5d36ac9e236a921b3e892198bac3320134f2f3a28f2d8b5c3da8b1c3ce0e288858b0cd2236c62bf35489ed86ee10e86e862d8acc3320ad62af3408d7189ec1f2) (ReplayFast.packedGroup 6 0x5dcd77a62598ca12697715ded9225de848e5e8592312284a664853c30a193c15e1c0c604a4ab32b58ab20db567359c9785656c28a07658b767e998614b98b5654cc6e64ec09211559331d3992b3298475645cdc619b590f128990714a958163fcc6e62fc086115588340e8fb203d586f296950d585c9a2585585751698470fc94e959cd6725e8849e6325673128967160eccb21205827019a231607c96a04b562b58a9571603d2da0fa92b9601c06a05097f79408441598d6625fad7ea53a83ee4ff57eb0f897970fa94355e1d8a65e184a666556af329848159dc3ea5d056632f4965f55c945a58ac3fa50155e75b883ea53255df9a8957d564c85e5aa555f1b2876143fe65e43f554b0e7a2294fecca6031848147eccf2134467319c88264fe84fa1a386ee1bc86ca1bd91fa2f49547527953b59295070fa954147ecbd22f3888e47e871a21598be68d986e66f8c5e01c947b371829e8968441215cbd2215886e2169559215cbce2f4957e21596ed47ecbd22f3888e47e955e54e96cd47ed8be68d986e66f8c5e01c8dc60a7844240a900219a8462645963611c91ea68b80d265685d260950ff2f4973e55e8b5f0fa94f119cd3fa2f38bd258a90fe47e867211d84725418ca60318892579467319c86ce47e90fe58a93fa2f38bd22248b5e2d687da551991612585ae1659a2668b947a65655472f38bd2169955e54e990e641877e5ab550716d963665c51fb43f867258a95064fe91fa1a38b5e2d68bd22cf8ab21b386fe1bea2fe56487da552991668d986e66f84921258dc60a79796689a60a68780762968c5a55196620faa1e9564cbce2f4889147ecbce2f4847611c8ca603186ce2248b5e2d687da55295e543fc6725418b5a2cf86fe1d98f1e5cf94f2206c3fa50f46731da93fa58a85f219ca6d6564950613e8bce2f491fa1219932224868e2d78b5a64585b6552877a1f6881a1b586d243f993a6159032317807211051fb4fe962a19c98962f38bd222495de47e467319c847611c8ca6031965e632967312a9771597c4a2127a6c919cc74e19c97f662f84a21279a26936979558ad3fa2d78b5a2f38bd259799861da8892662980e5fd87da1b39592668a69a58a565f2f28bce35da6862d68b3e3c697ea5418bca2f3980659d9672352965d601cbce5d38d4e5d157eb2f38bd29b79a025418b5e2d68b3e68b97f61f687de1b586d215798823c797ea0eb94f15fdcbce2f498069a5962958dccb211d553320881a6441cfca44155072f28bce5418d763b18b5e2d68f7a99795329b89a8a68e997e1f785ce9ab5507541963660799869b8876a5fd581303484715fdd3fa2d78b5a678981255287da1f784da1b3872e9a097f5604c5a6166990e1cb9951579d79612a9a25577c5a658a553357795324fe872e05ba6825fd95e66048e6a64a5813124849639d97a1577d5329b895064fe95de603872e05b98fe9a097861268e76665580f6628b5e2d699461f78782601cbce2f4962a556886e5bb55df54195dd5fdd7f612184925dc57f75de849e625553354196369b8981260997f658a85a660e953260157f76098b5e2d6980e1f7859a9ab550758d9a2a2f28bce35d8ec63de864299798466a29a1a09c97f60e9a6d23558d4e54166d32f28bce5428d52548665f3b1a6e69978bce9b466e73b18f669975a2b3b18bce3de86429b9984668682725fd83a652756379b896366789a2a3b5a68668e66ef33a8d3558de6e258d8bd29bb885a21b8866556867255566ef2f38bd255f8bca2f381fe5c956379b8962b2f38bd29ab8672595954221a9625552cbce2f4953a552963658a66eb0fe949d9b9cbce9b646732d78b5a19c66e32f38bd29b7c76a22466db5928f6a59566d762d9986121990d9b4cf725d0592b64a8eda64e66cf03184799b2c47611c8ca603197a19b1c0c611c64db0319a0b3298479578d5e26829a1a3b399f9579d5e668699fa3b386fe68255e71bf95e39368ed63b49a75577d9ae3b5999d564c58251e953256495de62584a264855df12584866325593629999612398fd562cbca2f3958a5648bca2f3958a35495e1562cd4e3529589563cbca2f395e65638d5657766c3098862d9afc24202b80f59a7c91e28a583b60ea69b9a685b69a7669b9a6998960ed83a68b85b266866bb2be96f5940e50206966b70fa952d9acc86a21495599abcbce2f4962e550885e59566ab0e781a59a9c0b299666a321396ed9a7c5e217698121cb98fd9a6c5ba16b98261cb99159a5c856216957d9a4ccb211e668f1728152134668b0ff957111bc0b211b66872d68bce2cf8f7a3838f1d9a0cbca2f480be08e667f33e84d199ecd9299dcc86335667308f81dd99bcbce3de666b1d38891999c0b6177a659998c0c601356372139635997cbce5d297463da9739996cc8e11a66575d083ea53d553b2f38bd254e66530fa95c154ccbca2f38d0a32c8d7d51ecbca2f38d0a3268d7d514c16e35e540f335919a414540302f82294fec772500940e))) (q (q (ReplayFast.packedGroup 6 0x13c8c221a1521731489a2485689b0158c3e268a89724988b5a24c7be35e40cf03380d62b983662c29535a23cc1a120688b0b588066f1688734484eda20d7363db972da1fd6523dc964da1ed6c63dc96c9a1dd6ce3db96c54c6c76e4c667373378cda8c448d33848b0a23464eb2bba4e92e4caf22e452c309b92c1935cb1693562370e0a4191d7cd129cd41ef1d787be07ba23613d659f290a59d90bcf6690b68732eb8f0d485c06e48565eb3dba5e98bece2e8be4cf72278cf524acaf224a5b973db9b95a1bce0a29d5b573b69b55a1ac6e6a19cdce389508f4fd8f6e4fb501f423901da18e276509685f3328db9a16c53a6fa68573a28ee9a14ca4e29286813cccf362a78f31a13d43e3dc9439a12d69e3db96955d3e84a5d38f725d2684b3db8f6a5d166ff260a6fda11cd263ba68432c2a301a0bcaeea0b683f024a709a0ec98a05f64af291a4ada0dc51a7e268332e28ee9a0bcdde93a682b32b8d71a09c9d62608a35a08cfea448681f2938a4a1a263832f2a38129ec8d629e681b44691d5a05c61a03b9b49a04c0ee24c679f181a79da03c3ea4ac633f2b2832a8cf680b2438ae5a01c80696468031fa882e9648e15909cd4a909a1659c4cb869c467ff1fe8e159fee1665ae67f735294e19fcc2ca29867ef00880460c067eb84681e99f9e2fe2a18b0686567e328996f99f7c2aa9f6c09a0c447970278795207d00220767d72938b7919dc09a11342ef0bb86759f4cb160bd80a59f3e5d636d67cb124a6a59f1c1820ec67c30fa94dd9efd5f201367bb288971d8e8c31e218a3a19e7c1fe354a79d9edd4ca9ecc3fa50867af0fa94d98afc31e0ef517723ea2bd2e5cb9645d6273035a2719eac0be01346770e386759e9c9ce91765573128441490c66e2f88441089c0d208940a72339242955a57a02967a326f8b7997dc8fa97d679f36d921a27b679b27f8ae5269cb9e3ba8b2e269551334895119e5c2aa1f9559321a95919bce6f22de679371a9b5a0909ce59e3ce4e57b670b159a70921dce4a21da4719e2e05a76e869e7a267873e28fc19bcceb69bca7831f78d12264677f1d18ae59deca9e8596243229a2419ddcd2a26c51770b391758a9d1a202ca2a59dcc1fe91a640307f83be900a4699dbc97a455918a2a6ca9a859676b28182959d9c0929c0676394b836d68dcc1e2298c2622a9a359d7c15e9d6c0be089588f63c988e1a799d990ec0a290e4b3b2aa8b399d5dc7223867531bea74f02684599d2c15e08967470aa86859d0c47211d80da888673f82aa02a1499ea19cecd2a185819a717673705e84f59ccd5fe2de558b1499ea526ed58a6a249af26b8b1e26e6213254a2119cbc2aa1b486819caceda83c672702f81299c8cc7615c99393c8cf22205671f184a01d9c6c55e9c267173928f599c4c97a355a70f97c8f359c2c16607867078b48b399c0cc7611666ff2448a159bece9e3c660d32f2890283466f7111859190ce43225c43173a283159bccbce3ada15e1f766e712f879d9b8d2420db646b354a2e92c8cb2291a66df79096227df66d36669a563649a6d9b2c4f2301845d9abc8a62918ae59a8cb8689d669b06f81ca01355f32c382f257c60bf8139db21a9a0bd19dc6760ad66972ab8aca0db65b796da6879a1852e13f9fc19a1e02a1459f859a0dc662969bc17dddf7614e85067ed5f7780585227dd42b70c882b5997dfee78e8542805661b0ca80e197ec45231d8f0d976db9283084a67a2656b7fb9ffe2969d6d8f3cab68f352c302f807e04b52bf496a3621e6410b4af92c201341078ba921a36d4003041800204263573cda3568ba64d70ca81160db4b932e4a4d585cc54685c61a7125a1a5943cf6e97e558f2e7a50d24dcaf224d558b562958d215c8569ab642b141a619841ce2e841641b0cc83cd588c4fe588497f227897d7a5cbce7a54a732e08a711e5cc721e563c3059a5d98a1c086113625b0cfa42988cc8728f062272bda41910fc40a10f51c301b91c13cccd4a95a8f3136ee27646c921236e60d3290a225823c8fa2784a0f2de8172283514725e91457d3c38a2f48eaa2ec8b797b8c38a0f349e725e89e57a5ca462298b1a780ce362b95b973a5a5f96c6ce0e3c459cf67398d21a89a7545dcde645d8a616bee08e82a89a272359bf66f9afa12684a678043530d48ae56c2c8b28345a3735b8a1568acb763c659bf6e59f4e1229e9546edb0a66f91ba77e849e6c65a270fa9275687ca462298e723958ae5680c42a96f854214347c31f08b7966fdb0a6d29e3e1229ee1665d9963db99be30d59e32c28a7966fd36e6688bce2918e362298b1a2b9832660359a34a883fa4ae59974d58c353bbc3262b94a732bb8bd51e5ca7223b47931e58b361e44ee33b88b223bb598b3498db165fc16e92d597300a81d962dd8b665c8526150999d65cd8a614d98d1651d5ce54b886a56856631dc9661648d73a55d83ea53b423b005801a08e589755e83ee50f57a3629999e1459945468c40e468577b8a1866d) (ReplayFast.packedGroup 6 0x8da872985bc3660d58ae5391c47658d8e4685b6a4b193884a7be50f343ca31a1ca493703c82ca24d6a479708f11a90c7a21b2867da8fc9523386a3b273a211a8dc28e27381e5271c096271614f2de8e9e8536a332b9875a956692b0a38645489c41205480ae3df51972968c520a7922634ba929357d1963576a2f2c3a2f5503c49a32289260188c5244691a234a940d88ec07688e6a2b030835a04a6a270f38881645c29e645627f057a27da88cada3a06a1f3a08e3e38c8681513c9a2296944da86ca5a01da1eb0a78dc61a9a1e9925e49610f69efa7b8b9195fc0a295f6a178968b769046a135d58ae5a83d15a457a13e8c6a39e298695fa578a71a0be13ea0b6a0b4259169a81cd8a3679a5da80d9823b699a59d6c0be01fa75993fcba6204a4fda7fe27635591a6455a2e28fce3f282369fb2eca821a7dc2ca29769f32eb8e0a3c369ef45b9156915640738da405a7ac38a2de67f32e6a7f1a79ce3690340a70bf80a5a78ce1aa1069df2dd83cda76ce1a8e266e7216925a8d8a6e5a4fc326491a93e8dc4d073418991a75cc6a3a0696b2e1a969913cbb291369d32818d751c4cc761c46897311a895a73c38a3ad887a1f7694f3238cfa171a94d36bcd2236b69cb86c906608d8bea4725f9f7e79f1a1709cf1a71e0b27ea85c67ca55531818d5217a457f554857e38569c37a5936da6fca4a1a169bb0c983cda6dc60a59469b3a6c95c618593b9a6cc60e18493ed05cc17208b69af86181b5a6ac24e0919aa198ec92698e69a70ca9231a68c14209197f5a67c9a298e57f71518c565fd5bb31489e0d032c94603289196afdabe0969bb1a0ad62e550884e5894d032b98d02a0a699b0cb8326220633f0c8a33d327cc9e93b893ea65cb0a23b62833388e3e8a05e1709c83cd588de1693e96227db5e1778c9e6e1429e15a64c3860f3672b9caa0f5926c07a92688b5a62c35ea62698f15ba285a62c08209ea725898e7421d5a261a61c7b21a16983315854698c697f0c99ee19ded1568b8a779a11cba6204a845a5ec0820c469778b2958da5ce13696252bf19392be8f966e70de87fa9b9696f3a488020de8799a5acd5625ea5f2985696732e8b7689640eb03aa265a58c0de11e695fa2c91a5a08ceaa20b8f199a3ce2241d668b07181d601364a3226a4a1886e21a4724f5b38d8f595decbde2fd977a11065bf3d18d758b1d74e5ce97423d9973d872ccf29a3604725488e1797ca5a88ea1ca37b4abf2af875674c524341b903242d9241793c32e2c5a78d76ac56e1bb8451765c146762ccf21355d3311f84820368ae5746c6b644458478b18891058c1da05883cd3e3cf8e4edd3b6611939d4edc3e60fa93e93e3d45a9a293b525bc02a006812d256cf8e256896e1ab86927654f8f3e39d1a79d86a67935d1b1a586b27974f8f7469d1e1a69d3125bc95a76286a276a495b1ad86aa1a7a045143c02a00681290b9e5be143854a1479bdd063cd8a9bb418b0a1807e25641870da896e04d40131ad8a5a1028c5a226818a11081860048f8e44a8fea85f81a20b94187061818ea0882e5062ca5a226902a40d903a3df8fea44982e6062a17d0b8c29e0b8695b3718669a55c15285a820a3f69075a54d05241ea94f11a8006134694b2dd83dd938cf6a9386947469a2e28fe4f338b89156352a8b20ee8f31a50c0be952693f09fa93b0e083cda4dc32a08583cda4cd4360ff9385891c516891692f4f283fe5a452270a78a5a37182e24898df1a4ac2e2a08e82222f69270a782d9a45c48a1279ef190ce91690c8a39a48e922a499d361a59e61a49c6aa1a49d99a48de7a76b869e812691f6e18926824691b24189711bac6ea58369172c48a39a44c01600b8312935690f19ea18a0ab836da42c2a60e555270fa9525a41d04aa40c45a31b8971a3fc16e13d40033118926000a61e22d68fb162844d6e4e0127ce849612484868309b927a2a8f7021a8f331b8459a3bc16e139685b2938a420c466e32c382f69b8674f373867d9bcc37e0c7884e0ef47131c4a74d97fc0ae015824203f511b31191a222d911a411453f14fa85995bc87a0e28eb62f3a6f10cee56e97f833a0f7638b2c3a389029cb06029675b09b815e04a804e9d683820ad68eb34384f1a39c7ee12f9f8d675e85267568b3455a2e2a2c68e311885e99dee77a3ca68df00a84799b2c6da15887b2a27868600ea6c9a36c0660eb81a5a35c6fe9c068d3128a631a33c14206b5d2702d85aa11a5bf303181316f2dbca7499bba01d9bf1749c06601b9d25979c3ae524453fa33853e149852a722453fa339c5e14fa5e5a33c542151852e714685ba33a85a6f8854a979685b14da859a33de426fe853279b68cb888a48986dcd0e13a42df86d82dda31c8326c668c32ef8b8691968bf2eb8e9e3c368bb0a98301a2dca422928e25a2ac3268b1a8a9a2cc9ee27a8a9e8fc68af8a78e4a13d8d0e3d468ab0c983d9a29ceb63d468a352e96920fa954da23c01e005a88e1a0689f007801a1ec8562)) (q (ReplayFast.packedGroup 6 0x5dfa20a65b597b945996e3659979abdeada13eaaf5abfc49e017aaee40e8fb2a9b980a40f919a40aa1b2312a67a65ba77a63d80b232291a203f860a3356afbab6842a9e98585abdc9962739996657620b017849eabb902e427902a86caada13ea7ca88298f664c9955abceada13ea77aa96980a65585b218767cb16ba7c9abbeada13ea10e3178c4a65d8e6e6586aeb3f28fb206980f60f8952d9e9ca429e9561b29689a25866ae72908a4e1bca979ab8c6f2a906adb18daad9ab7c77a645511b2499119ab6d942385852e659597b39d9979ab3c24e03f53835f2a6be602985a0e7825a0a093819e9c91e249a7a66576a6f02b825203f6a43023a8592f6c5aa2f667ab01f8a46293815e9ea6a1b4138fda08269ff1409c89146c51aa7f9c2a1479c51a7fc54a1489f6d146dc5e7df851a7fd5bfb6fe852a14e85067885bfb6f79bfa13f9c416f7c50a14b9bdda7dc52a14e98cda75cc023018d6da70df6683d849a6eb4a0b2f28ac22828b795c0d70222c9731a68e2a21636827a098a39a55d4521f0c7c61f0694b3de8e623c768d350da8b34fa83f653a66839a09c55927c38a927689f238a47ea756887924a4459fcc92622e677b057827628180d208b676f174a955004c07200457f701a97f59d7c06aa68554b0199549446c06244640030188001665c07a66566bf015a6bd4bdc5624bd6713316aa199c3c852a9b66932bda9f5891cc56891657714aa8d122fcc6222f46df14286dd645c6a664565231cfaa41943c26e9d765072bda7f188ecc5a88e5bf30219bf11b6c6daa275a3768d8049938c086a35648715c99518fcc17aa2148d32ea88d18cccbbe9db48bf01e88bd875cdb69758a71225c89674c5f4f0c9a5ee8fa5e5f01fa475656c07e0599959689ccf20519116449912a41991f23f384d634e880206d5997318a52210f57eb031a691597e0f27a984a66e9535f02686fa113533f315a10d1b7c59e05491f90acc6de1ed82b284753371a786a67ab4a7b2ea8a794bdc6ee4bd532f3169e5d4c1cbd22de8aca0f44043108801a010816e85252f7114844e301801a13c5293a3b84e60e183d54a3cc5698d517f2b28b7930ccb16048836d2f6c486095861e42890323e2a10e2f69d2530bc39e8754c275fa965d307caee45f4c0f2eba4ad2afe3062b8a349012d356603804a4cba4e24db404b012932d228cae22af404b012980e4cd933e2288c2e30c8c0e3098c1e4d748a32e1897a4a392f638ba70e22892914bdc8a28b392f54a3c8462288b8694ca3aa4a381f22bf8bd6469a8b24a4cd4a4c148a32e18d5649e8e8a665a712a7f8846219a53207ca8b2a5791a6228a58a2c48afeab3a3aa4a459972e18a922a793672f5a436859527f07ca8b149ecb8625ea5f29de8f2a4698a922f5526f2c48971042cb8625e8e8a943404b042804a49b9a2649e526f49f804a0108036921926d4b2d9964b252c738b93654aacd4a38b8f2949fc04a4b192aa0ff927d4d9cd4a8fc404b012932f4b193254c0ccca8cc404b603933e22a8a467d3a4e24d9a2ce4c7936e4c08e2e012a9fe289932d938ce3695da3054d9d3663da936d921c22ea5f64570ff93e57f7c46217d9eb1680e58a90da455668ce922ef897a941537b7eaa002142a0ad4ddc87e0cf83d94dcc87e32e833ea5252c74b199a24d552db7fe87867f7526f49b83fa49d42e768082e54b1d2da4a29356042c3fe4ae404b01292c62e98b9a0425347200958d228c8a24dca60e4dd404b2e280494b6d33e4d588a24de93669838c2630b8c323078c0e4ae93468b8935e4b68b1aab383264c7a3e6a7053474d593463098c2e30c8c1e30391a629c935f665935d4dfcb763c3537b4d5937e4cd8a264cb8afa4de92b94b6c3ea4b6537f4d592ba0de88024de8e924d58c2630b8c323078c0e2a2a8c248e935e665958d4decb8a3a48b1a0fa92daab383264c7a9c2214a4e1012cb8e2e080494b4c31a921a3e5042c8a24dfa60e4de404b2288026012804200d810a98392d1ab5c87e58164af3aaa4adab4cb0a3868a8192bcbd20e2a4adab3ce3e2f4833e9ab6acb2d98b5a2b96ac72cf8b4293b5a2b2d39a29ab0d726354965559dd67655f64e79398f19aafc56ea9a6abb2eba2f51c1c09a1c1844daadcc42249a239a1acc76a1a6ab315598bdaabccf290a4f9b27381dd23fc8fa23f8f99aaae8d63a06aa76d0aaa30959ac1529c8b25296a9f1c2a701950e5421166a9b6ba849277c6a972eca381aa4cd4aa576a8f219a711aa2d262458a45580ccd7680c6a8727f8d75486d21a8596a8352381a5941e5065636a7f0c988860f46a7b894a6358c3c08e8c383059c5c87e9c568cb95e953d874e1d2a326a7738f8ae5a9cc96a28e6a6f38b8e968f890ee3ce612b84a87e51bacdce1ba6a6b1c2a5c1a99c31a47f610b057a109a25c062a2564ab38d8f5a92a8f55a98cbce58da7422d9a441a92c462a926a5f7ac9ed61e19ed1a96c74e58d6a5702788e5a94c35e8518971a93e18a7b4636b) (ReplayFast.packedGroup 6 0x4f94f23658830601c989a0b686ee5df8ac22aba19e6578972249995e5f28f966508b622d09966275853a585430701c989a42b82db01c989a0b686fa01c989a0b6994e2d08b661bf8f1e65d86ce65283066164d3f265a439208c77e5ba46633c886610c1c3a23e59942653830601c989a65985363b68e1631382da1a38a429c48822657910a90e8f9e26581d234f93ae18694811f7e7ca16b849288143073e5994265397ca14c82da01c989a0c1844638543072908a4e1f7830665397ca61683ae0b680726268a421bf99763fa995e86489562908072626994e61697ca0eb82da1b3994a1bf99763fa995e90e89960198f9665085321a3977e09781ba3f08fe60d2a9253faca5a53947df3e5994265397ca14c82da1a380726268aca2ab83461f7985a01983ae1b3994aa498fea3f1a22a602836e0198f966508072626841a2918a4e02f804e04f8c2d1f7c2da01c86fa62642db2da8b662928a4e0b687de1f8873e1a042db2928a4e1a1994a65393b22928a4e1a1994a52297ca0b6977e01c989a0248f96650a8f265884aa52542db65393b2659994e01c989a2d98a422d0a4e20b6904a65d8f1e616995e3b6950f29696a5522c1822928a4e1a1994a6538f9601c989a4ec948a162935d522cf96650994e14c818261683ae1629489525d96203980726268ac22ab904a657897224995994e0c91e8644f9701c989a4e0856e2da8b662928a4e3e586ce1a18682511c73e1f74f9701c989a4e0996615b994e15c97ca3e5977e2d98a422d0994a51186fa1bf985a65d8f1e0eb8eda9c4995e90ea1920968a264eb544701c989a4e0856e653994a4ec996615c97ca2d88b42412995e27589a25a153b301c989a1a5869a616871265d538301c989a47d99764e080724d798994e0c0726268b6a2d98a42616a17a6578a5a4e0996231b99528cd9daa5f286ce653994a1f883ae9c494d21ff94954e0d85a01c989a85e995e2968f962b28aae0db8ac22ab8f9632f89725df995e2498a420d294453e5c07262680862da8b662908b42a3599760b6985a3e5a28685e86ee1b3995e6598f1e653994a1f88a5a3b6a7129ff96f13e5c07262682da6168086a3599762d98a422d0857215b97ca65399663c78eda0eb950e296995e255a1910b6c0862908a4e1be835e0c3407301c985a92f938101ccf966588c4a4e0aada10a8b6a2918a4e2b280720b6980a0f3a7a66508586128825601faaee40a903e86c919a4b898f610780c6013a69a25b93b224783ba99e9956a96996d9e9d3829aac29219052e33229d250b6c42aab693829e980be3e59962aba82da123812a63d876e9b142db01caaee40e9126abaaa56657842aab693829e980be3e59962312812a04b834624788b60b6a7aaabc97c90b6c072abb90363faa6aa65d8426652829e1a792e20b686f60e8994dabaea56657938201f97caabaaaf32689965abac42aab693829e9801aaba807e5f2839e2d0aa562d889d651c6aeb3e599624e08b6a2b2848e63d82269b1874e0f46a574e0a6aa65d8a42022895691667a709e826e16166ab4e0a7a609fa7a6ab684fa01c8f966588c4a1ad844240e8fca4e0980a9aa99420a2954a5f266ab9e9823eab684fa01c8f966588c4a1ad844240e8fca4e082865f281429aa67a7ab684fa01c8f966588c4a1ad844240aa1b29e9995eaba98f63e59962322848ea95980a74986426506a574e0808a02faa55abad38202280c6a95c95604b67a7ab684fa01c8f966588c4a1ad844240e912640d8fea4e08a5a85fa23a2478996290aaea4f94f974e0aada13e8a42982995e01e8c629e9aa566168e6e65d8a5a4f986b6110903a4498f9685fa23a265891eabac13625b83460ba819694497c9a95e7a64e0835e25a81359e9c42aab6997a4e064bf2908a4e0d780820c1597b0a4828a161562b24781354e0d97a650a20a65e9942190977e60280ae4e0997a650805eab684fa2da8aca08f828e5f283ce050a4be12298f6329992a64c847a1d0995665283ba58aa7a61108c3a318aa3e65767a71a88e6e65d562b0508a4240a903a3f48fca08181ae06989da265962a28a8766a4464bf5df805eab684faabbaaea40e53835df99624e0aa569e9a4bda95d9625df805e129aaee40f919a312aa5665b8c863358d826596a5765893825dfaa560939809a95d9624e0823e5df84a6945aaf692fc25a5f253835df805e129aaee40e8fb23f2997a650aada13eaaf265b938203f80ae02c980a99198f54e0d77e247a7a65f2938226581ae050980a0a0a4bd4e0d77e249995e9e9891e2908aca2abaa56616836e0d29381abcd77e0178c4a129aaee40f919a32199663608cd1882c282190597b5df805e127aaee40b909e17caada10aa20a65e980a094aafe63daaf21616affab684faabec5aa187597b17c997a882891eab6842a2818a3609d8585882d77e17c997aabe996e8828d8a659597b17caada10a85865df849e017aaee40e8fb2a9b980a09daafe658aaf665ea516882d962)))) (q (q (q (ReplayFast.packedGroup 6 0x608b622908b4219a8486124849662c98c65db86f698298dea7d870a633466b342842219a87da64198b11f6c1822d88a4a2918a422d086f664198de6318c9a30da9f66338c6a1c2c9d658698c119ac68e322866a1b286f61c2990e5ff470b1c28c8a749904640b90b295d98aa63799161dea5ad19ad8b2606852a10ea25274940530028002342842244386ce1bf86ee19aaa5a01499b6681986667b990a105829e019849632287da606814216a80b674990464b78f811f6c0661088d0a44399ee2918a42293816e65f9452111877a013991602a80be42e8f964498fb2097aab603f938267940532d086ee1bf800a0008422342910e2d987da0149876621849661e8f1e3b683a652040531bb86fe1b38422342910e0eb80522058b662d08f1e2078496695982e3b685aa52c481f518948216a8eda60c481760f9a6216a8d59014c3ae1088d0a443868e2d98b42514877a3c7805269c9a62367849651f40530eb805267199ca125a64d014c532645900201447db14c866aa96800a00086fe1b3868e64d985264083ae1f694521de99266458eda20747db0eb85321f6877a01999366409802645a22a3f290b91f6c3ae01985321a3920235e9936600813e09299263b6953119ac6ee1bf86ce00280021088d0a443868e2da8b662b18aca1f69452480876247185322059912614990260080660eb877e19aa229205c5322d98b6a1f68fc620590f93f1d8226889106125a7864b848170eb8816605877e1c794bd205c5a60eb806614ca22a3f18fca44090a6205a20e1df849667151c766d9a0661999ee677981a4719909480cd0a1088a4a2918cb230d844a96b51c70a7871e12592e2863a959443ca4a2918c9a31b8c3543ed7fa61d90fa61e5107677986a609982143ec24a367a1a542dd87a268987141cc52a14c98b1135c76a1a2400b00286ca1354c4301a8066612470b3128c42637466f30f8d35135c4d6002c00a618870a19b4feb281a5bd356c496518470b0198506051870a1a386ee1bd98aa6748bf731784412f9c6ce6124be31d39811135c4ba17c81821b3857d014d0fa876400b00287862da87ea2d984ba19287e22f88506051868e135985201485a2167987e99197f92f8c506051868e0eb946a4808602a36866b4418815135c68e141800a1e1814616580531329072440a1d9002c506051868e135878a002806a19a986661a86f66218c5e110902a40b9066427805261faa5a6148486165a21519ac00a01a850605184121a3829e2fd805241b907640c90b610e844212884862f88be6317866a388871a02a8fea1bd8d593fad90a5ab99ed356da625ab99352fdc00a356806a14181461a38fea01a850605184a2121991e39b8bf664d4d5b002806a135878a14181461a38d5a67786f62fd9a31356c00aa968d593fac70a9904d5b01a8506051868e67f86f66a08bf731784421c2c70a40e400b14181462fd8d5a3fa8cfa014906e41d814612e841217c81821a386ee1bf986668180660a7800a679858a85e400b37190b62268c5a38891c632080093fac4d61e286ee677aa5a67f4bfb2fe84d1356cbf6135878a1de850605198ba1d3888635685a216798d696397fd356d9326318f261d38d5a58d98d5356ccfa0148d92321907a4438d592fdcbf6624984a01985060518fea165850605191fa6334f2312598c52fdc6ee19bc4ba17c8182162850638544d7141814619b84d62fd86ee1bf98666429a06165991687984c92fdd89262c984a16586f613298de41b866742d9915135c506051868e10a806a135829e199466f19b8506051868e19980660a784d62fd98b241b86f642d99166374bf793397fe991805263544d75de9242135466714181461a3986661286f601a9886317844240a9066199805261f466f19b86ee619466f14181460198f220a7806614181461a3866e2fd84d63fac70a41d4f971bb978d199d06640084d6132a4ce2fd8596199866e1c6829e5fea58e6144f2342e870b3f28c2d0c1d90a64d870a62442db0608b4222b8b622758a425e9961a5da407386681ad014c5a299f400301c989a0b6800201486eea3d405301c989a00082da3e599422d88a4a2908a4e2d09962014995e0c197ca9389976ab986ee6168a5a65989d626895d65a884961a998f665287421a040532908072626a19225580030b68f966508072626977e1bb80520d18f2265884aa0c197ca659825e000904a657400326880013c8c07262682da1bb977e3e599422d88a422d08c6e39ba8f265da1c2412a75200597ca65789d661699662688a5a57596a212486a663d994a1d096ad014c07262682da1bb977e3e599422d88a422d08f2231b8e6ea3c9976870a336412a75201497ca13e995e275985a09799662688a5a513a17e5a8912a0b18fce06e4f2301c989a0b686ee5df8f96650996212a83065f2825e3c884fa6598c3e3678fea6578926a2689a2442d12647c91de9898cd53fac0726268a42293a43a86480a20c38a26616938a4f382ce) (ReplayFast.packedGroup 6 0x14800a0c184170608b422d8882227599f667f99e636289a257643070608b422d88822275800a0e99471002c3060028492121805217c81822d88a422d084166128bf2635976e633a60a27598c231489a20b691ee860a17e63786f6164a5e662c441710587ea0c1800a125840e01486ce1bf862a61d9a5e6719a620eb8c8e37187d918ac1822d08b6220889d62d987ea3c7862a61e99ca69c9a420eba7123b48e7669e462b103862a61f987261898863238cea2268c520b68dc6871462b0eb862a6a09a4a16b89a2528462b1038eda31392ce54089a269199c23238d8a33a8dc68774417002849610380521bb986667d99fe67b86ce1bf8cea323882266d9a066798dc63138a5a226919244991c10c1c53214ea9f61bb99f5002c00a105830614c86ee6424307105800a29083068648822647895612a97750c1c00a649841610a9852019805264b991a31489a20b691ee47ca1823f2a17e0c183ae09881b9105c00a6148066014992e1a38a42624852a128849e6479776982991a318844240f8f9e64982db3628cea2688d35002c0521a38a4219a806600282da1059602a7d8662127862a4fea60a1c6881e444870a40e98366918fca050824a26881ad207c68e69086ca1bd8c62672947a69c470b290a60a1a38c564448d8a33a903a40f8fca3e78d36268954a60a462b1a397aa5d997a609285ba4448d8a40b909e18a4663a7d960263597fe09285ba19890a66338d8a18a466309281420198fca19898c21c2a9f606b470b26898cd198cfca09281422908c6aa7d81ae265a045105c00a105876a9b142db002866a1a390720b68ca61c283ae10586629b1470b62c84a267b46631c6870a1d0874e62a866262e470b1c684a21d0874e6719a22198c77e198441710584a2127979d105d76e12a98c50b6c00a19a80529b384760b683ae1c2874e105470b207870a635481f12797aa1c2c5b652742db0b698b1105d8ba12797910b6c49e5e3400b1c2a6ce207800a00086fe105978e5e997ae158853a85e82da5e6441720786fe19a84aa1bb806667d9a0667b86ce580882266d981a67984160a7814202b889a2968f7e44591c1207c00a000870a19a805220786fe0eb87ea1088b662d08f1ea378a465ea97a65eb8eda85594b216e9765291ca462938086998444b1128e152f9ceda698481f12a86fe0eb8532019881e69886ce5808822674983e69284160a7814202ba22a226948d207cb422d987ea3c783ae207960220883ae29086ce2f999ca6708eda61b4be709780e60eb806617c818229084160a78be629682964f94be714c9a4260a8eda05080ae88a92ce52348232908952864481f6979a563628eda547470b19a80523208ca61c284aa69786ce1bf86ee6719a6267b841637185320eb87db67b9a622d98b423c79a563628cea3b68c4e34c92ce871470b329866a0148b662d0870a5ea979e3e587ea14c83ae1b386fe5e297ae1058dc65e98f1e3b692ce878470b3298c0219a8052002800210885f22918a4e02180c6115804e158816e1c29a6e67d98329b487d91c2c00a0008c0202184562918a4e10880c601384da47a816e1588b662d0870a60686ce1bf874e6058f1e60f98223b688211c2c00a0008c0202184561588ca619a80521c29a5e67b8d8a1f6c5ba0eb94ad1c2c00a0008c0202184562918a4e10880c601384da47a856204f84fa320866a0148c3e1c6868e1b386fe1d99bf2247870a67f99b66818cea16e84160a78dc6a5690be4bf91cd1c2cc3e367824aa368fc24768ccd19ac0520028002108868e2d98a462938b4261f866a10a870a329987612a8be65da86fe1bb986202180c662198661058dc6013853205b987a3c797fa3b685ba4c2a1e11c2c68e002800219a842a014987e1088b662928a462d0a6ce5da84aa2f998761bf86ee618960231b988661997fa30d853216e987a3c78eda38584de64c96321df986919aca42310984a14a84a212798765da960298297fa61c81420928c62110903a3f290b606b4053014866a612870a121849e61497ea5da470b00280020148c4219a984a14a8dea5fe868e10e903640b9102427881e614870a1f6877a209a1da619466b19a8deb014800a00085f265f818251488261644bf31218f2119ac66a014853217c81822fc4d5b12592e12fcc7ea205c592385466b0148c42290866a13e88161038d5a5ff98b21b298aa050824a02d829e6338bf212484965db98c698298c222689a28544bf30508bf23ee95492fcc0b6103a1b23df8bf27494d5b13e868e121843a40a903640b9002488909e207981a20986ca1bd9832605983e315829e371a95a1c6871e60888863d198423b38de9207c5aa883481719a84fa0148c42002800217c8182164882634286f61f6989264d980264981420929d1a40e8fca3ec81ae26589a2646881600684f5205ca4288488e6647891e25584a2a9b97751f6ccb2a378d7919ac052002800219a870a624852a385470b32ca8de92d466b0148c420028002)) (q (ReplayFast.packedGroup 6 0x8c02201183110d4c362a16835156bc02e0058311523cb0e54c547b51e948d569c8b226b559f3dba589058c07e79781614b8dbfa4b8559b139a8ee552c1760f355332eba19ea32aab92a1cbae2a15527756853a6ef551f7e19c4614e9fc152fd4be141852275e54bf6f0850a6f454b313f850a7a952e34b894a352885466ec54a36f8851670a548f5239e35525d4661429d2d076c03a00781d9523e00a1459f71522c01a9695483020830151ed47a7a084fe7eb547b142a52951dcc7692954732cf8b5a3c3546b1459d79519dd62756852e744452b17c9c0214b852a72c5463a85a6460f6544f888a6cd504ceaa4fecbb23c753cf38d843a3d553b38f98802a5d53af54ba65251b538b54994654e0c8ea2a0530b3a78f763c652e36fe9e427df8512717511f95e844d2fccc52467911e34e44eb2fc959d0e4c4ee8fc84ea0e48b791f5c7d69cc52df0a9a90a20a83114b3d2ce4b79e1a1489bed4b7c5461459c354b3dc967a085127eb5243846a291480e9320fea8d1475c87a92751cf02f8a0609f9191471c6e69c051c3360a6ed467cc5201b88b5464c16e08b504303d90429a9518f31284a6843511333e85c6134510f00588f1441c3fa03d51039eb956143ecbce2f28d75376cdf637650f3015a2a541cc2729524eafa1f964937acb0a2b94d3f09c864134dcf1a2ec81dd18acf7218a4c9f160962238549df958830924adb826e18ece6de478b820878a8124897193881d213c016902478b1e29fa9207c84a118a36918ae972563443b34d862a34f8eae3a78eb620e8c9e43c843a207871a19f8f42200864e80e884a1c68eb62dda1f6a0a481f10e8f423278d361db8b765b083ea87d955510ed0f23278e9e3ad883a34d862a34f880210e876e5b0881e0fa9555207d31a1db931e2c68e363ab8eb23a78e862d98b4a2f383262b996c6a1e8c1e5af8e1230d8ca2241a0a25ac8cca568443b43c8c9e2c68e363a78eb620e8d3618a8d3e2008eae3ac8b662f3871a193867e213832624a881e3d2a0422259ef610e964d24acb1a38d8326193a04a1c68b763dca1f63ac8eb62d98bce3d2889641c484f34d862a34f88023ad8eae1c6867e3a7883a43c864e66ea04a66c837a2e98b6e3a190fa0fa884e9428f8e4d5934e8d38f4a43d90ea8109022463923a9bc81f2277971e2888a1e285973a5be970a23d890e363892a37aa31143eceb63ab867e81295723dc9575014c0526c450f33278b1a3a78eb620e8d3618a8d3e2008eae3ac8b762d98bcea28a92e0c9a25a87da93649183ce19f967a3d284f6565a55a58784627ae9f220a085a2a974deb38d8e862d2972a2c28dea2348f625c28eea42fcd225ce50b70b582c650c50b3006a38541cd6c2592864e810843a7bd4fc70c9a9365044f2319396c134fceb634f96e5384cb0a37a4d3f3ad967e34d8d3e3ad83ea5b84d3f3ad8d3e5b84deb3c88e123a04d3f18a8d36203862a3dc8d360ff83fa3a78eb62dd8b662f3883a55693d6508a25aa4d832687d8b1a5aa95aa9568f427ca846258b4d3734d93fe37a94ee34f8d364ff94ba18a8eb653287f63a7883a1db94c2193a04a3e5cf7253a4d3f34d93fe52e862a3ad94ca3a7883a2dd8f4237a876e34f4deb3ad8eae1db867d34fd4c2942a1f6516457fa3e857d34dc346327cb76309a25a1dd4a473278ce10b3c2ce539462b18a8e9e53c462b34f8f960c98b7618a8d363a78eb65ba87f220e8f9637a8eae3ac8e869c5867e5b2864e8108fc6211a12e29196513f1cf962078d3d3e5ce9e5cf8e9e3e0c3ea55e4f2331a8c668bd4d3f34f8e9e50f4deb34f8f4a3a78b7650f8dea87d957937ace9e0fa973d34fc3fa3a7973d34dce9e5a64c43007812d30bc76e309489788888952fcd5a619395ad291c43a43c40530149f1927fe3720db482327f8919207cb7687d46f7026a8f1198c5c21749f2118acf420f4443b17785c673aa8fe7e343076d0849a7fc40531299df1004ca4ea6f400f3489491002c68e0028306310862a198843a40b909e9b086f61a3800a0c18c4218a866210e903a3f28052098800ea818d8a61f881e0e781b9003c5f2290987a9b4839e30b8e6206e80060039a7226580121c29a411f6c25e06e46f71a3800a0c18c4218a866210e903e4668f9e01486f61f688223658da269b482300295c5207ca4226589a21c29a451f6ca426a19a7a3158d8a33a82da34d9a4e265870b31aa0451bdc6f66999a86312a2011bdc5f25718da29b4466b16e8625198c306612839e0c1805263598ce362800a51f462ba7d83071bb8306002805218a866219a98760eb946d19ac05200283061bb862a198866a51b83ae61f987a1bd8c8630f82da8eda1fd1bdca4261f987a61c8c8690ea192265891e8f6466b17c8d9e9b4466329099f667f99eea818cea3218c3e33491d646782da34d8d3e679462b14c853a67d441761e9a722969a410c1c6ee208800a01484160c190b60eb947e18a9a42290947629686fe69c462b2688d8a6914307) (ReplayFast.packedGroup 6 0x2908bd25be83f64fa8b2a5b0833e38fa2ce2b9964a20e8d4eaa1a0b12cad73a5d08a1e2ca971d8d1ca1e5c74b2b2c08e2e2ca633f8b8a1064f14b2b35288fa2ca630b50d957288083265d0969294696e259288665ce8d4e84192628e49ee207ca2a7570a243181a8e1885cd5607da355883e51a4f462031db96c187fcde62e9a2b5879d556946957d878e8f66e161df3489429876c54680b555f0cf887e392955d871c2860db61c37f9869e7925a37012821a68d519701d91953d3e5ee9ef4e9b0798baa96748ab87c82f289048a72f488a622a804a9ab821a2858f4e0f644c73a684c61e7618f3a2a845153c1a234a854d856c5061e749832608e4e8ff4f9b0258f994cbc0764cb52bf3a592bd470cc3e4705bdf2ec89d5528d4a214e9bdd854cc469fc612f0a0a515655cc6aa8f48a32b288a15e7ceb6655456b15a979d463c05e463519f268919d376ce323765e5f09b9e5d843cb9a9a46047312a5757e1cb0e7e16043025aa3923fc2828dd489f22788fd4b1cf6e4b1603b0d9aa512b5cad68cf52bf21492bd680cafa6804b972bd8b95804dda20e79c851c3e2aa1c38a757f8c24a6b24a7b0bf8a797e3e2b227f4e4f2f28e4ea0249ff0c9924627f586322988aa61853831dc8b1a19fa74ea43a18a3028126a109381291c93e29152573828f76a2f523729092364955f870bd8a797cecd5236d5bef38288d26fb5ecf35599bd05cc38a2f481716fbdbee8f2417338f8171790c0d628491913aece3a8c58eba8d15e3732b8ae5788e3823af8eba8c5a809786c8ce2a05ceb38f8b0a2909ce9783cd56aa2a615485c3264918bd20e28eaa691a9362de92162645ceb898876170ccbae382a44970ae5e23275bfb0b98e156fbcea63e48e0a2c28a42958a7ee0a8a3be8c5a4ee3a05be33aaa9f16ecccba1dd5aa3847a5656a1ca763384bbf2efa465688c9a27c558430c98bd29239842688804d6a0cb422d889d569bcb6a0f75a5f355a95d05cd60a05c8ae5691c21aa5f5a33074a44d688d8f6a6959ff2b9a222a5859df31a8ce1671c4627d859bb0c983ce2d38f0d66cc6fa163597713b801a115596f5a8a001659dcde8c29f6d658cb46345595f903887a2b8a3b1655c87a0e287e525bc07e25b81dd552cd7a5149549653c9c22748b79652c58242d8589650c02e0c8a48964bc5829d98589647ce369038c25644c2d6a7b58af30698ad643e3129105907118aa4e74e58f72da83cd638df1a3669f1d33dce8232f84ad25fc97e33d58df2c48e81635e22e18d9d5962bcc2235c58ab3328db5626ce7a2b94a0f2ed8a0d61bcd52823584392382220134a9b25e8ba23538bc20dea3fa3a58a995d6c87a94c57535049729599d346354966559ae1b246849eb36c9206482915648fa15a27a56678cc9239282ccca282565b59a96665d48d4e596566b59a9759599cd5635296652a6d25a49891424588a9960dce2eaa35833068a775424e6e68fe45eb17a876e61045eb504984217a90929ff96be0c9877a5cb8e160ff93e6591959a17f983212f877a1a3864e20da8e67db867a0a0a93960cc7725a3509317a98425c1972e60c96be60d837a61b90925cc8e9259187725a3889656f586f3a7877a3dd8772391a3ca591968e56fa74e19384627c358372e398365cd8e9638ba5ea5bd83fe28993e560cd72e5af877a3d8a88260c8e9ea31a3ca5a396469d3864e3d88e4656f84627c18e6e3669f0160dc8525cd54130fa956d485cc2a0135093200973117ad4e617a96dd422cf6e84145eb5c198360fa85e93e8c1d69bd45eb17aa2ce55b49f320b941117ac5ea2e396be591956e8eb89f12a8d06648549f35cc98325cd88663cb925e499a31a46d95be118a39e2f545eb5af964655ba3ba5cd986a385a45638b8866a5f95be07c821a11885f65c68d5617a9092422a3923e8a31a49891fe3ce8aa22cb89f161ac82ea7e8e6a50458632858049616ce363d7584f070a3d5612c9ce16458430fe943160dd4320fe94e560cd7323dc972d44fe40a04c4b2b9088b2a44f53032c080f24c04a0b34aa71d05cc0d62b08b7a282817160be49622f58272f4868219ea852375a9e942dc092a3c42cf42d82ce4ff582359f969a20094b9605dbc67698522757580b6e19e7a129a0a1600e2ba3c457cb525a5955eacb4e1f8579f059a2915e4c6b67f8552b61298aa1a998dd4e2d8ae61386a663844eb13a952a19393895e2dcae1a99c755dfd53e3c4577b005802a07a577702c8c8a94757677e985ba73656f33aa87e15abcb462d3817d5a8d6a27ea853271256a31418502724563364a96327e29ef216fa01158cd6327ce859a7b3563316585a67ec562358896325a8850214d9e215a8de421479e0d58cd62293e85429b7561b39b8f11585c16613c4ab72adaa21576c6fea9155d757584961249aa9575da9a12a9c1952cdaa2702849a716451b14694b25758506a7f55d752c9fa214c9c4152cc53614e850a70c549700e801e07a43635259d15011de2a52c9e49))) (q (q (ReplayFast.packedGroup 6 0x51a42a1349f2a167a39d861c06e14e89a2467a18606e63b309681b98e8de7a6e1806e268919e151999644a980a1228fce7ca8cfa8e7d60273f639b0508d5a02daa198e4c27e04b6387326a3ed8ddc056097853a31489a206e8fc23ee8fce8608fd23e7a8960b6a0a282c8a2a2768a0673f80ae050820a8dac5aa16ca35f7ca9932820632b0a48a398c8cc3e268a6398b7c1426e180ae08f805653a81aa3f08fba3eb8fd208282060fba6be6849a1a50a8b1a1dba7428ca96b58a9c266800624f060a0ae16489a270262170919cfd87fc9a2878c95682461d3123a0a17b3ce5e2b95e233979d31785e092268825a4e85da382c91ce73f4cfb050824206944cf86c906693384ca1339cfe0018bea33e846a82c9d439919f29747c7428c85c0b865a091325d6c2592846257040bb32580ba11a5beb28197d9605d5c25ce860659255335c2972a22c96f9548d3ea5ce861a57055175d0886a5b0546b527946a53255131229581542c4fa19154ff53294f621494c152dd4ca527884a530524b9fd92493c8cf225b8546b12f8e15519c4961218492828a1e279e524b54894b6354950948dd7ea7ca511f8a68b79439d49e532885a53d50bf0d8973d41fc8f68594f332e7a85534bd5663489579217d5765d2885e5b9400f349800d213c75e87e445f545951253f436342f97090b9c2ca2e6900a9f192350b1c36251984fe51a419f5a48f2a17e845e0d1884e13e8f32067830a42c8bae0b1a60e382a19e13ea1323c7a8ea58842c70d1830a2eb90b213ea60e3828b0a867809e958a8ba0a882c613ea1323c7a8ea0b942c77858c25067c84e11785fa0b1819e75b973a18495c1067c84e11785fa3ca8f323e4972a08f82c60a384faa228d2e605819e068a19e8cda28657e9d9e7689ad27508926a2580b2126a6213cce8b21174f2b5a4884e11785fa3de82c676b84fa570842e4d79e793a6c1a27224d2f7479da61519bc526dc49278245fb117834621384fa20d85fa8b38c2517ee24e117d74221394365a4845e5c285fa3ca95720dd89b65ca82d69649006403a2e28b48b925be876e5b0886a38b8f362889be9154c42e184855126dd70a0dd8d2e5cf8f920aea59240190128b8914e880a60e22b81a22e8a2de2cb8e9a26d4f2b5a495c21db96c238ba51a5b8a3aa6918f2aa5f4d2f0688e8a34ba4fe492907e570842e15485f659245fb3e3884e13e845e079970a06894365d085fa20d9c8a3a6cd2a5ce45fb0c993ea06884fa8eaa2ce7b8884659296c217e8e2e885971e08895c218c84721189c0918fc2f23e4445f2139742117957218f8a265be8a1e5ce971e3528f3248195c218498a918fcf8e117c45e5a494365d0884e0c98e9a18f876e5b095c238ba51a5b8a3aa7b89a463cac84659281f25c785f61188d568e68f3518fd6925ca93ea06482d62ec84fa5ce86163ca863e5b8837a4afa20118fcbd23aa863e6609c528a29d6d3cad73a0c988368eaa2ce7b8884659296c207c8d4e84192628e4a2a53a6d4360c9845e5a493564d397427e18e9a4918f921db82f25b0804e946a9360e296e13a6d4367e1884e13e8b0e11795320c98e9a4fa819213e973a1858f2a18f9c513cac4fa18f90e5117d69250d97425cf8f2a55c845e5caa1fe48ea2e28d7a201117c84e13e88425a494367e188d21178f7a8dd4f2b5d0973e3a29692447972a92ea1fe2a48af248e96fa8b88f2a2869beb5c78d4a5ce511f50d83262f4884e13e88425a493564d397422908b0e2ea9bea28988d21db95c244796c210ba51a79e96e239d8e6a396838a7889ee28c08ae6874964a5c7a1ae0d79ecd6fad4367e18b0e0c9884e13e88425a493ea06488d21178e9a8da9be93a6cbd23a6a476a77637779ea36b10b95c18c2c2aa9655e0f7838d2634a9711783d74634b970d6fbc76e555586b06481a24f750e713e88368ea87a64b8484f21383e221394365d0876e5ce96c2570964a2cace2e84190e68e8484f5a48e162caa30a0d195725d09e0e1dd884e5ca986a5c2a2ce5b89bee5c7a36a28896f98dac2c68da97396fbe376592586b570972a2f08bb2074986a5b8837a3a5923644ca7e2287971e4c0973948dcb9a28fa13e450a10e25da481213c3461dd833e2f497422908bae38f8b0a382a3862b9a5625b88382592a262213970a8dda4de5c7484f983904a3e4884e5708e0a2c28e3e2eb9356a1b8a1e6fb92365c7891a39d8d5632b99bd8e1c82e2eb8e0a84c636b2e4916e8b8a3fa5925e0fa2ca3092e5cb963538d4a5904b975c88d565934b2b8c28e165cf969255c97423a28b965ca8b2a5c29e0e8da96c20cf8e3e8b3a0d259296e25c7a3772a69739783cb2a5c296925cf97423a28b965ca8b0a2908bd24d5934e5be83f64faa36a5b0833e38fa2ce4918ae659296e220e885a783971e0868e4e24483ce2d383829a6804e3de973a95e8d4ea68a0b18dad64a2198f2e497a31a8d5ea665704b2b2ca83f628993e92cad7425ce8f7a5a4973e3a28b965ca8b0a) (ReplayFast.packedGroup 6 0x9781ba3f08fba3f38fca3e2a1824198f9e42982ea0b69fa9134e752a7842eb14e8cf28e7a0a2367866d0b6c99614e82da82c825e6849a1a0baa0a236784aaa25a626189a09226f89ca1349f2a74985a673fa95682044d31349cfe16caa5a82044d332c8d0a2819452963a29e35f42eb0978c9a6fa9cfe0ba9f2a124aaf90bacc9a31ba1122868ce10b6c18e4708c52313a0a2824a0b602889529c08e1a916414f82b80f6800814e13e937a00189ce7b3a0923149b860018996654a0a212a8157a47a896a068bdd053e0ae03d9b86800800626589ce8248c5205399528288d9e12aa91e442a895053c006074939e8a99b8503ddb868009e7a127805e001899682b852e4cf903a3f280f61f69c9103de0ae6e180f679ea00214b9b86127958103dc006265a00282b9e7a315852e017849e4cf903e3e7818e82c903a44989ce824a8968288c9a22d891e22f8fb216081d21088d0a6fa9cfe09480ae03d93a649d8006265903e3e7818e82c8c9a6839a162e08a7228d91a646a89da84f82da055814e4628cee34ea2263b2939237fa0b50b6d02a3f483ee08141e3017a502463400f39ba0b5001c2da0789c9282b80060a491da8288c3e0ba9e7a021a62e82489a24e884d2247919e908912613e852247798be7ea8c7657e8f127ca9502322800e33344d304b80be88542eb0b68006476a0a20789c9282b85468ca891e87f8956908a091001c2da0789c9282b9b860158006134823e0a09cfe0509272828a3228248c7a90ea17a412a75229484fa1a39dae33e834a3f08fe60ba52730789c920b684d20a09cfe050823e82b92722478952824938f314a99d49cc2da134828273f80060789c9282ba19628aa09227689a28b7466b254a195134c0060789c926e180560b6a0ae1349cfe09092724e889a2824a17a41284fa15586fa1b38cfa7ea9dae8128fba0a79225134c0066e182da84ba0b2134a0a251b849a7ca8be257e80d211ca0827ea8742173878a1f4949918bc4fa11544d36e181e2724a0ae28e895278540070789c926e180560b6a0ae79e85460018a3a28a823e0a089da73f80ae0508cfa3f08fba40c8fd2a608206602848a0eea35d001c1e2724a0ae24780068e8a0910b6c4d20789c9282ba00214e862e6e1827e73f866a98ba09201b8c528eda22a3f08fce3e28f9e0b6a0b28e1a0a23569f2a2fadbf21db963519ac4d218b9b8609f9cfe0789c9282ba00214e9e7a164806a524a22a2688fc28249032977a046828462f134823e0789c9282ba00218b8bea247a18682489528288d9e19a4beb0789c9282ba376702462f724805608fa0ae800853a79e8592315849ea60903a3f28cfa0699cfe0519faa65fa1ba362a0b1134c4d26e1a0020789c9282b862e164a62e824a3b628e462f1349b860789c9282ba00214e949287f8a39134c1e2724a0ae800853a09793a24e389a2893a092254a0a236793a9078c1e20a381e282b81e615c9e7a13493c260744d3079857279e84fa6e1805e2fa928e40e8fb21349cfe02b8a3a247aacd134c1e613e857279e928e40f919a40a906686c8c561579faa84ba0b2a538a3a7ca891e5808bde82841e318b828a18b807e80081e6077816616084d2078466b12a947d18be0ae8009b8618ba3c27ea937a024866a08f8cf209d9cfe02b86de054859e41d8fda08083ba820906a12a849282899327ca466b077813e0579cfe09480ae1b7859e41d8fda08289da28c462f6e1a00282b9e7a127852e4a3902e427866a08fa36a8288d9e18b636b08f827673fa36a187466b6e1a0ae8009e7a14b849e4a3903a3ec805e079858205981de025866a82ca51628e9cfe247aa6d19adb8614b849e4a3902e427903e466902a86c8c56362a7ca19a9f2a73f9602828a91e2f7642b3eb80f98f6e5d69625ecf848a0b14f0c28601f9a1268691da828848e7caaa2a4f080c60da812e9568946750c75a2b9581f01f82869c69faa1458c56476a0a28ca891e255a0928f6843e82c903e4668bdd476c96a8ca51d322d807676b44d301f9a12686828a134a0a21259f2a03190a3a8a812e2518966a8c44d30a2aa71078e00201fa0ae0a2a70a7ea937a428891e25a81e28289cfe367815209584d1428c28a28e4d5f01f828a60741e382ba0a230fa0023678092057827607885667ea8cf24289f2a9dea0b299e8c861688a3247489da35750a31658c8a335919aa54466b09486692fade7a6e19a12686980a1229f2a28c8a3a3298e7e22889027b34bdf360a675134e62a82c9d4218990a242691da41984d22f78bea3355d4316785967509cfd001db86015891e79e854690aa002097849e4a3903a3f28fb2069800603f642b79e85466e180562478952828980a463903a3f28cfa73fa12e82c8d8294f63b7247a1fe314919e14ea186449a3d609291f20519cfe8ed9fa9908d19e44991f2314a3d6470814282ca12e73f640b155997d8f6e12e5fa9cfe7ca848ea72902a10f63d701ba9ae22d63b725a91ce82891c282c639f)) (q (ReplayFast.packedGroup 6 0x28680b60508ce206d8c6a3f0815682445db00180f6003840a7ca818e7248c9a82b85da79e8c6e8fb86467ea86261b5c7226e14627001899601586263f08631191c556342997518cc14614881b5189c91e860919e254a091176c00603d800e1029f2a0639c92326a0ae265854601aa98240e8fca19b81b67ea81425f68a0673f418f326a0ae265a48679e84567ea8cf214586261229b860639cfe02d8152472906e176815701e8155189e48679e84567ea85163268d3e73fa9ca40a928e10f9b86176e09225799dd115cd0a019440b0038c9a6849a1a58d847a03780da8a0a9d63928e7e67f42c308f86310a6e42a3f0418b0a18645055e18240c840a2268c6222f8f861108a520a682c21a3a97a76b400f82c80f6001899682b8cea00384fa055818a7ea841214885167249e7a921a7228a198be828a0b685e8c3a3218456824418b13ea0ae33a899606298fe8a198be57ea17a8288c3a31d9f2a8248c8682d840e115c89a0b6d35e1b3862676b418b82b9e7a151818a724415700384fa82ca0ae33a80f600189966e182da0559faa10485227248092921a0a230f8c8685ea092a478062928a722113a0b61b38dc681241576e1a0ae03d800626595fa7ca84568288c3e126a17a055445703d95fa7ca80b21038006265a48631ba336724845685e8056026a09276b889a1769cfe090814206a8fc28608f8685f829e82d86d681245db0a086390b6de7a00382da03d432f273a0910b6e0ae1519c9206cc4faa4a41576e18156824400f82ca0ae03d8006265800e82891c247991ee419a18206c82da6e1832e7ca85da7eaa16a4449cfe0519c9215c9e5d176eab21558c7631ea0b6824a17e4d79dad0cbc0866849a1a57e80c67eaa16a73f827a855a72604ba6c60cb8b1688842db06ca0b2001899647091f23f291ee86091e686c80f66849a1aa25a0920b69f2a12691a2999a9c61769cfe26f89ca155a0821f0a8ed0b6c0f6001899657ea17a7ea8572724814601581b506ce0b2001899647091f23f291ee40c91e641980f679e918e6e181b27eaa16a73f866e0b69c9119bc06a88f42db02f907228692c106cc00626591c247b903279e918e6e191f23f291e686c80f606c9f2a123a9829999c9273f855e79741b379e918e6e180f600189968a5a6c60199c9201aa55606d814273f8742a62a921019c55e92c400f82ba0b203d8006265800e9218c6e72482da6e1a8f6aac9faa05187da7ca911241d8fca06d81b2019806e08f9dae8248712982895e2eaa38a04d42db03da486724a0b2001899601582da31b8cea57e85567ca84568cda17a1038c8e026a09276b889a31486fe1b3a0b6189e04a85f8dc62ff42db7ea814606d8fba419a16a47e9cfe580a9c5003de7a00180f682b800e6e182da724806a265862273f814206d8fc20a4896a40c813639b835e82d9d1a76b462309e86410b6da126868286061c18625a8d5e04d8e5ea69418f02f8d5d003de7a315800e72482da0639f290b6c05e0018996122a63640e8fca8ec418f79e9a1268696023299cfe11e992a050824203780da5fda2823199d1d003cc5682c80060639faa0039f2aa7180b21228c8ea9e8469003c05e31589965809cfe85a906e41e90328608f9e110a246273a09222f8de6003418f03d855e06395127ca418f03d855e5809cfe64a874e82085e252140f782b818e8288c3e8008d9e0b680f6001899619b9c9214e8bde188a0b22fa9f2a1258c8a1899faa4739cfe092a1a5188e0ae00180f60b6818e19b9c922f7a00214ea0a2367899647091f23e78fca42a89327ca849616b862124cc0860018996031893204b9cfe08f814206c4bdf03da0028eda1e119be0ae8288996273866e333828a30fa00236789962f79f2a1258c8a1899faa15995812f7c0866849a1a031983a04b812a0cb89462599d4119be09282ba0a2800a0b219b9f2a2f78ccf13e995a4de4bdf1258c8630f8d9e470a1a247b466f0a2808682ba002031812e04a891ea6c8c3e47091ee860835e474418f0b680f61c8a0b282ba00219b9c9203d82da63f84fa0218006265896a24c9cfe050824a06c8fce3e7a4e20638c4e82d493302fa3911f6c96a8d0466f03d82da19b872325aa38519be0020b680f663f85667ea814e7ca859682ba00282c8d8a52b462733c8596494a9510bac91e04b42db82ba00279e852e00189960b69c92164806a0ba9f2a189a0a236784a2811a17240e8cea33c8fca82c9faa06d813e92d42eb01aa00214b8c5603d800626584864cf902a40e903e4198fca3e7aaae0ba462793680f50bae22a0639da27ea42db82ba00279e852e31580f60018996273a09201e81ba8288d9e128933e40f8f9e466a62633441bb79e807a82ba00214b8c5632f814e7ca84864cf999660b902a40f8af286c8f9e063a0b206e858256041bb0399a0e68581664739cfe16a80b674980ba1198c9224c912e46187261c8a082a24a049053c0c635740f703d9b868008006265a0ae0539c92015853a) (ReplayFast.packedGroup 6 0x288866e477858a3e591da5cf836279b848a7c751db3dc83ea0fe957a50fa9e60c9954919bd70e6be974619b8ece1db91da7c7510b4cf805239ba2c638d8f52442986210ea7361dc866d524da2a19094924eaa4464c28bb251b95c20fa83fa84b952ea6e9409524cf1239b82920145487804849a6a9839e6b44dff1268dfd51fd64a0ff93c5514d5da3c453c30a386414efc772309533f4cf95c54ead5c65708f6e57353a757083fe4ee53a3036a2814e4e87a5b0533f5708f7257252cb32c963611e802a8a78d7949dce362fa523748d98e149cd1c2494e096361a09948ddf9e3669fa21709cf5470cd8e366a0a51d6c75a67f51931709fa1442d10a3619e6e7c7848a6de510b7c89e721229b7d318cc023184deb0349191312cc4a8269cf2178a079175c5d637a503f0a181353d2c00260685c26424dff6b085c26cc45d71759cca16f9cd9175c5d61729eb90c3c2a20d5830d37adcee7c485c27e64da71778dea3699f1d37ac5de162849a82589a27214cd32c68775312cc4a1299b7e6b085e26db4c4b79c9cc21789e6500cd1ea11c8476137a8a63008031198cc8a3128cd294ea631014c6620144beb3d4a8a686d4663198848e1269ae927ddb326df85d26b0466379a9b761229f19189ca4237a45df8219b721269f15171c58e6fe445f1179f227ae85d2732445f11786621719cf9117dfa61779cd908dc0063d29ff608d9ff236694ed08dc00608d903e08d8c9a11782363d29ff600189f6189851927dcc9a31b8ce22549fee314891e34297da32199766fa8a1a71484fa7378bea050a3d5117d10a3d299827fd998608d8006327813e37f97da90194ee27d87c2274845e3dc94f1442d10a001503f3c48e0e470903d47bd6367b55003400903d477d7123dc9709476d5c634f84625b151d31229b41472cd9a7fc4fe70a78f853d2c0063f98f4940fd03e3c44fe75868fe5470cf1237da4ca326842234292ca400510b53b90ab53a90a73db94f5428cf123838c9a42da8f214680264005073383a70140fcc9e64baa45400c42234298013f9c0063f3d4ee3e5cf9653c4f4b33a94ed37fcc9e3429c29369c9a27044603527946e180939d35fcd7e121849679a4d7f77c84a27c64d3fa1f966d33be29e5144ceb3688da68254ccf81da07e2689c7d32acbd2a844c87159a121319d7560f74c6354d8479315e18288e4c3f249aa6d1f3c7ce375868908dc2367fd80067fe8d8653b4bff02197852fac9a219a9fed2f7cf121bf893d189e0427fb8c6e9d49d6e01d8c5202490b6a3586ce7ff86267f3493f4128bb23c48f1a9d9a41524cc09202889d523fc05603f48bf7049a227c7481700297d11f6dda66f189a2767458b6a99b7a2689b71146c58a1468e151b5c12e04d8b1aa69466f571974650e96fe03c85d918ed4ea53c8f6a53d463312a84927c646272968ece87a462368199e62969865176db7a3b39b81168e6da5944457099aaa1102cca639f9e210f2d766168859e73e432f14ba0950b6c0c601f828a42842c30b09aea12a9e690b0c4a21279b7508dc00602a94ed089ea9a12784866c441b716ba65906ac2564ef418ba3ba162089838a87e415724788e904fc53e20540f79f285ae86a40ab3688d96829400f2478ce1001c0f6063818a04f800603d800e82b815682880aa7248996015849a7caa64657eaa5a73f9faa820852218ca19a872418b03d818a063e6aa6e1418b055a0a20629f2a322800603d800e82b80aa724805604f89966849a1a0639cfe05082428c881aa8248fc226f89ca3e291a208d85d67eaa08215587c296b418f03d800e001a0ae055a0a202a9c92015813e2659a1268688fea74a40a7ea86323f08f8a86091a2a2585be824a08226f89ca0f18f4a2de418b00180f6003a0ae055a0a202a9c9204fa64658d95fa73f9faa05482428c8a0921da904904fc156828800e79e813e602848e48d413f00180f6003a0ae055a0a202a9c9201a8546265a98240e8fca19b81b67ea813e0508d7a73f88fe6faa9d232aa40d02acc3e26584567ea841233c818e79e809215c80aa9c8844e85ea0b6824889a0629b865fa9f2a32282d9062e17a824849aa259f2a445aa5a4d786ce4009dae812878a64540ab0639e7a15c80aa0629b8502ac18e79e8572024899602a9f2a1159faa26589ce824911a170a27e73f40ab0398cb211ea17a02aa092a47a896018912a3ed82c203f418f1159faa145818e6e197ea7ca848e5fa9f2a32284567ea851633ca21a73f80be2819071063c996463903a449a8960cb415782b800e03d80061029f2a0639c9205586d603d800e31b86467ea85220518cf2326a3ee24780062659a12686805618c8fc23ee8e5e860906646791ca76291fa8249cfe1de85be412893e820876a0f28881055c5da00180f6003840a7ca818e724a0ae2659e7a151848a6e181567ea858e33c866e3ee90664729cfe09e8639055c40a7ca85da79e848a6e1800603d800e0639c9201aa0ae1518c9a26597da1889cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x820878a1f485ce58b40331158032009841e08d80aa0c183ca31ba3864288a228b1804aa96a4a90f2c02600c823602a858a32742371198e3600c802608d851a4b28f5aa29874e47a42372178466009823615992ca49d423700c8236119973a00983ca99196364dc87510f2cf5a5938be20f2485f119803208d973a009813e327816623f885e35e995e1d448ff38da442a298eb270a446700c82365cea2c60099a2a0fe846650e80d21db847122fccb28a843cb0f29965115c026115a64632c803258d847a005858a32788be25742c30b09e326d084a67fc445700c80aa115485f33ba58d111cca668280de4e84033009844600c858b32c92ca8a8403318d885e190828249c86425718026111964e57e80320a4858900cd2725718026111964e57ea6c611c803231280da611485f00984461078ca65809a0a64a986200a80daa2ba2c638fa4ca939a3422cf85d72d0a4f1162c74e31240c702180c62ff9e4e04b44470098446991963616285d68b1458b00993c2171844632c847a0058589111c0264f085c6190894a23f927218d95c6217a2c69108e3610e8446aaa8b1a2c4943a03c96fd217c2821718f1231d9a2a49c841e618a8d62f78016028847a11c8c161d387425c383d695496f22178ccd252c64200993c2171894a49c964e25880c6021a6ce32da63eaaa49630a089f5257c58a8b1494b4f085c600988ff1078ca631b9602618990e8b1a4e68ef996260048bf4dc8f8d22de9d635d8a1a87346d70059971175c76e4dc8c25164c166159a175133c3fa50e41bb06eaaa5115c45608d44670fa83fa55da9ba50e44575ce83fe4fb42270fe938506ec4560939cdd063c91e28e41033a7916503de26ea3440bb01798824a34027009818e82b9f2a80080ba8288d9e12595c502ec0260639f2a800a0ae1b580ba6e180f65718d8a1c8a0b103dc0ba6e1a0ae80082261b59582164896a0a2a04225ba09226581b902ec23680086d682b822622f80f682ca386247895282480ba724825e175a61e46740bb08986d603da0b28e189528248062314891e02c95826839a1642d8092159868ea359faa82d859633c88fe73f8a0609d8a3226588b64459122449912a86c9066133922247c8fb6a5480ba11991fa0de8d3a0408bee324831a0568ba63b28dee2958b3923fc25241a48bf82ba00208986d65609e7a160928e40a902e86c909e9f2a0b23269bea73f8252abe40f736280f51f6cc9a6fa46d712184925199e7a6e1868e31ba4e29d486ce82d9dae8128dc61b5891e257932e82446d76869a1212184925199e7a6e187720218e7e3978132176c0c248c422713e853a14b9c926549e79063c02606382261764673021a701176d5c60c1ccea4729ff5089c18e0098226326933e4ba8f123839001089d5c602ac0aa1f69ff5063c02606382267c79ed636885da35fa4e20c145db1768227063802619c86d61258cea35fa0969388f12089a09d1b5dff67fc8d9a23fa5c519cc18e00982361b5808631b98fea3d867222fa7521dc894a67d9da618c828a0e79c89252cda224fd43a0fe973922fc18e1b580267fd88be23fe4e23c482267ff48bf36187227fe46d7063802604fa6d601f88be12198b21b548bf04f807e66086d70a286333978e7ea8a894a1b5418f009818e7b59b1218c85db0099ed67c78da239b83073c49f26089cece5d1418f009818e089830612584926dd422708d8c6e9d482261249ad222f84926de8da2024a8d63c485da5d1422731ba75208d9d6e0899ff602490b6a35858a1da9ffe4e48ece118965122fc39e6a947db3619ff9177c2b68dc42270e79c51063c2264749e31009d3c20099f2a724818e177a0ae1f69e7a57188be1559faa56185c20a09cfd22fce165148d2657247db01aa98240e8fb257087da0a49b851f6c23e00180b244145df06380264e98005175c0b223f418f0099f2a4f09c920638006122849a79ea0a231ba7520e79dad162d0723c4445f114844e301a4d1009c58a009a2c638d85d619085de028a17a15587daaaa8eae28982828e1845d1f6cb0a2c4a1911d4c3ea55d45df19085d6009a2c64cf858a4f0866a28982920a0a44218d85568e185de1d492363ab475334f96fe7e78dfe2499b1119acb4a90545d7009a2c638d8bce4cf858a4f086420a4828219a87da3e591de24f8da63858c6e1558eae3d2845e175a1ce93c87524e4846222f47db16280268b18e3619a86420a082924cf93c25c394ee24f974638587da155845e593466b028866a90ea1962c1aaa91f6cda631ba1ce2588e6e6bea7523b38a821f6a08a296972d24fde0e3a64027162841a4f08f1268a8c761c48df6383893ea91904a116855600980861908282442a88628a8b1239b897294ba3ce476c3ce309510b4ea910a35d8a228738da65c398e252194dd442c45e19bd64e5958f6e592458b4f085c610894924cf864216282920a08a1e014910a32697d9162c642524a2c64cf93c217184220a482820148e6e4428c9a5f69956) (ReplayFast.packedGroup 6 0x5939656591aa92590481b1dc8819139ce9e2f495fe2fa959a13981763c1917d206c1f62068c261da88260fe94f620a88323dd8bea51a94c25278e1639186367f7946d209c1f620c882a5108f762fa81f620a942220c8e1650584be3dd941e5058e1639186367f79409206c1f620a8832309876a3c988864a4822668d88260fe92b2439949e51a94c28fa801611c881a51b482707d882a20c8f26221929268d8e1631294164a6942250784be8fa801611c940a206c4627af46f350e94164ff8f6e2f746cb25791a9133c52a700a1da71a41f7133973e07d84ce1b297411bbcb4e8df46cb1dc84ce53a84ce5ce81f68b186ca5b8882638586ee1da96c11bbe18e48ea2e284196491b2c4ce07da2c650d973a592a3fa497a31a1daa3565b044cf13394f21dc8819196cc268b3a7b5133c76a1dc81f6196a2c630986ca1dc86ee13394ed1bbcb8a1fa86ee1bc8e16349a85648ea2e2530873b422949d1bcc82653246ef1dc86ee0fe941d1bbce8a2e286ee385a18e0ff923a493a2e246d92aa89d83fa50b906250946ef209a7b11b2d74a1b286ed196c1f68b186f219689a51bcc7ea1bc8e921de8b8a1ce94fe5308f2e38b925a499a5ea48f91b6536958e537870e20fca72539473b1ce83fa28e473b3a48b8a38ba3e621483fa4ec926697a91b69818aee17a87722fb46f353d83fa29546ef2e287ea53d94425bb88263858d260ff93f6a5f9a4659581f25c98ca617f89e91b2c3fa53d465b0fe94ed07dc77207d44c375ea016296a02912ce80e4b5433b2bba6b90b4d556118954107dcc262588c2607d95c25cf82d25b888263ad887a0e28e165ce8d261848c9618d833a7b942d307d973ea3482d22c494ea5ce943638d964a325981612c972a0b284c2a988a260d886f275344c39ee8f625928fb6289970912cc37a2e98e921c3970a288971e3ed8d523d8a3323cc920632f8dad0b4d4ea50d96fa07ed73a5708cca03c8b025b0831a5928c96605884a12c905641790d23ff913a1ce834e2a782ba0b2892e5ca88aeab441f707da84e3f381f730981f607e94222098e368c1887a1b241fb3e58b8a2bf81f638d9002209a3063858d420fe94ee51b8bd618491b2484998907dcd1a50e8d1a4ff837a50f8e922e2940a507877a20f87ea32694322bb906a2f591aa48fa54e37886ee8f79416118884a207865a2bb862a50a837a3a48b8a50291a646a908643aa13e48f879e131a54e3ba84c231381f6286942d07dc6062bb92964a795522ee81fa07d8cc289993860b481d229788ae6f2506b2bb862a28f940a4a594263329416212860625f4c9b0de943e3a48b8a1faa3dea788c9a50a8eea18a923a2a28afa2ef942650b83fe418ca224e14d1b3468f953ccce1a36dcb0a3a04d1b0fe94ee51b87ea5308b8a9ba84621818d1a5368afe18a94de1008a264e74d1b03ca27633284b241891bd2eecd52875497f0de8e922e28bba89d8dba46991aa46c8d1e34690ea3cc923e484a96e1e7a54e7ce8db637184c225f50030fe94c93f3c3fa3f34fb70de8e922e996653e5c3fa53c422703d82264e74beb96b959a2b88be93d9cb067864f5b2e799a13d2d6965bf99125c84f333a4837a462494b3d989493b3c2ba3e482cd3b2dfe26ac4eb31239b293a6c8b20b2a10e84ea5910dfc37e5324da744b9132455a13e36989e137fd24a53b4da72c78a6135fcbc24b44d3f4c0946d34ed4228f9941d33bccca44d930133ac3765564ccf333a9aa6af4ccf09982560989a9532ddd7e0d29b51329cb96ab04c9f666a9f65f94c9b877943d324e2caa154c4b50888525074b3b2ce95de5b34b3b5648b392fbd42a1c394252f7ce964244b3b9ac9555295c7725104a3b1dc941d27dc76e53049a71dc943925bc4a67a046cb1b2a531258d55e0cf887e51846bf19386bd257d14a48f89a5252cd223cc493f3058c1a3b046cb65f86ca5e748ff6b19aba1239ab511ae20611a48a31d59d41217c06285448170498c25009d3ee00993e91e2c26ea50475b0f68c251d4ce3663745cf0ab86790f2d51655c40f70f280f516dcf6a4d8458f42393e9162c01e19e4457020913d111c1668d643cb100a8d102ac3263e34037205998100cdbc67208a5a72340273dc93f1001c02600d800600c858a57ea00282ba0b2362964e16d85ba8208be273f40070098036162803282c802600da0ae00195865718d82353a0a25739a0a64a802aa2b400700ca0b2009a0ae6869a120018d8202aa0a1001c03200980066869a120f2980a9b3a6c632d875667f836a24f43cb6869a1202acca664a88a211140370f280aa00c9faa82b8026115a0b232c847a00d8016991841ea969cfe820a14a17284670ee9541115da1a6848d820c1a0a10f2c0327eaa0ae79e85160f28582385444739f87590f2c0327eaa0ae79e851638593c2163430731b8237111992902ac0327ea802602a8cb2991847673faa5a1d0a0821e287d2172962d02ac0327ea802682c80aa73f85d259340ab7ea98122f88742)) (q (ReplayFast.packedGroup 6 0x5ad48ab5b38b8e89d91a68b8a3fa58948a759e96965a7a3e638b88523a5926697a91b65a088a62889689229db9625e8a725a1a86e5a3467b4c7936e946931118ac0a61de832620e8d7e0018b1a1db8c9218a96525b295ca1dc84625a6864e7bda18a19ea1f224b462b029837a3a4862a4b9931a4be8896207c7724c3462b3a480a60c98f7a1db8b1a3248e36229877a20e837a2e3877239d8dae3078dda211862a193a34e43d90ea46d923a22a881e571a2764d195b228995b522acb8e593a2764d1963a289963d18ac0a60c992462f493165b195a258996be181a5ee18988aa5ac8afa332862a67a897d376c77a9499f4e19e96be591aa4a56f4daf59e9696565961e21284626429f127c68f463329f225a08d5245c968935fc8021fc87725a64d3b29ca14293a4c9b0e99cb5324cbd260498f69d04aeb1c4904a026a59924bc3262f483828ac83ce19f821a3068dd224b4a8b0e883a66f54a571d78b79196ce3a57b40a708980a6196843a2958f626ec4a5702987768b383fa196aad621f833e2ba80a62f4943e29594223a48c1e50c8b0a2a2821a0f795f673a8b4e6a84a8b2f4833e1968e4a2baaad650f8e923079432189837a029843a50ea41250b8a8a50a887e0cf83da289a1ad2bac0a62ba4a8b3d68a8a18a4aeb0fe94192a6ce1620d8a9320181f929ec83a07e9822203879f1fc96e9196c3fa50e8c9a51080a65068b8e5058d4e1968c92507a51a84194224969262499838a48f916246d8bd689d8aea5098a7a50f8baea1b8e0a50aa5621e7a41929ec80e8ad894a377a601196ca7a196833e505943a32694422e3a3fa38f926646d8bd689d8aee5099432a1ba0d250a8a9a50b4a7b29e877a1964a7b029941a50f880e3de943a51094163538c9a2e3942220ea3fa82c926635d91b6288a861295d422200943d029c3fa0294a0f3da96cd16dc5b64da44bf5c382ff3db9715029c0a612f8c9a05681fa3d8a9e65088802a31943d029c3fa02982fe08940a7029876a70ca3ba32442ff50f80a62e39416283943a2c28e1a1da941e4a8929a295944221e8abe94ca3ea350821a0bf8a7a50b8f6650a9a025094a573868e2e3a2886697a9426980810a36b4a0f50c8aee029876a0e28bd22e38c922f5887a3ad8abe8d291a694c8d422b2915607c821a283942e27b88fa35f479f07c821a8ba942d029c3fa1da879e38384be2e3929a4a8943a34e83fe2f5a2764e18a8e2a48aee50994322eba602029a3ea2118a56510a42636bca2250b4d3b469a2e234e94423dda8c5291cc6a291479f0fe879d346cd525b6479f50e8226505876a50f9422200879e50a862a3ed8afa50b8a22509479f508941e505884a3a4837a2008b8e34684ba1e790f646da27635fca265094d1b12f81d20568d1a50c99b2a784d1b5078802289906933fda364a24cfb2d3a325326d43a3db9441324cb8e50e9416507944250c8e2e35388662bba2e5312cc9242245e320485e112fc3fa31284be88c8b8e50e94165079c328ee94325108aee3db886638b86f3353a2e512fc4be312815a0fe86f1295ce9e3dd8a551bcc636385943a502941650794221bc861211887fa47ba44512fce1612f887e0fe86f31bc942112fc63605683fa385943a505942217f84bd178c7fa5ba44bf1fe84be7db85e296b9ff9312c6360fe8e16056943e50e940a2048d261849ff5178c5e2a3b9f6d178dfea1789cdd198c48e1984bf3092a3992fbc6a64654beb3dbaa9103dc23e03d45fb05685f92f7c05633e4ba7056a3790bec2fa5234b03056a985295c15a8d447170568715210c15a2104837056883520ec15a20e4a3b3a88dd927ac15aa6341730cf8171269e4ae48549632b18eb913ac68e13a492f2939941227c49a5dd4353020835120ccebe84a482b1489a25206d5d652c470f12690f1197c9a22fc454f3dca2c1139e39689041fb3d88005056c15a20694e9056c77205641f72b8a99a3d5415b07d881a5ce943620a96e20de883238587ea59285fe12f81fa056970a2e881a2153908240583b20ae82ca87b9729056c1fa07d882a206815a309943620c84e61c3972a0b28e165b8964a12f973a17f98d507ec15a309896220696fa50d81f620a881a07e96e1056c772206973a5d0876a5b0a8d22069436056892e5ca415b20681f620a96e220c8e163a5837a1fa8a3e2e682ca056970a3a6a5925be900612dcbbe9ee415b1fa81f620c8e1620a881a5b8885238b8b9a0b289a612d8e962f0837a2ec815a5be8a1a5c78d4a3ce82e649644b73a5837a3658f3a496900a8d8a15a0ec415b26587ea07d881a20a96e20b28af62e68a3e0c68e2e2148e962f0837a4d2a36e570865e03c8cca0d38ff23fd8ffa43a918a461a13e416879e33f815a227a50631784b5269c2ca2bd8b9a28f88523a58bc20de934a8f98d7e496900a8d8a13e450a5921e7879a941a10e33f815a5c2865e316889e9f8492f07d883220a892d257cf6e55f46f31bc944120fd4daa1b883d24be22e3e44827) (ReplayFast.packedGroup 5 0x11899027c18d9a93c9f01175c62a3d8877a29e843a91180a60c992462888d0687c82ba04987ea35093ce2118cba2c5837a2f48b8e28f8aee1758dde3c28e6e851a4ea25ca91a45b88f62b0a14e45583820f1a5960a585f21d4884a17984621af9595179d0d2421872a179864e1e396862ef9689212e7fa5ad475358786be58945d718a8f6210e877a29e80a60c98e362f4858f1d485d63c344bf02988962c5862a1de867a0c98bd2163876e87c93aaa9fa876a448b6a0e0a55a9658312289809e12f866e221884a1189c167cd89a27cb48972258aea18a8f62225867a10e8cba1de8a7a02993e64fb93ca4f693d22c693ce38da44621193c635fa3caa9693dea2793ba19088b218184627b74d7f9118d420b5928a3778e0637da4eaa21916e4f890ea455a08e2cba34d2bac62a3d8867a1de8a7a24b80a6208c43a32e83262f48b1a38d9e9691188222b98b422d88b6a2ba83ce0868a29225c62a1de867a29e80a6163876ea9f83822dd8b6a2d393aa0c992462c68f622f48f0e6878e0639b8e56225a3729d48ae611f888646e82820f64aeb28781d28f2804a2758896027a45924bc77a20da7fe07e48a70568fa1225c92e27f462b18a88a619e8aea02983262c683fe225a92d2eece7646e48974ee87f24f493ee0de947e324864218188961189ef23a48f764fc48a718a867a2298aeb1db80a5229c3fea4ba20e4fd467b1dc80a518ac62a19e80a61de8b8e2c68e361dcaad63dda446495aa6222987f200188362ba931a4be92e64d0802211882d67554aeb2e380a62c68e361dcaad60c98f769119256a9888a63509e9608f877a0d18bd22baa1f204982ba8628d7e1938bba5b14d7f13e99d67c39b6a196917202c8d7281b8c069d49e6212280b92eece3656896265af86062bb8d7e0f3821a5ae8bba2f58cbe46aa82e1d44d7f2f48b6a2b9917223d96ba28993665ad4aeb35080a60c98bd22e388222b999d619388aa5b148230c98cae86b83ce0e089fe56b882122ad5a258996b2181881d229cd420c98bd259e969658795965a38462181993e2b98cae207968287c812645c9b2a5a28d722ee8c06129a752782481f89d8cca9f3467b029867a4da931a946881d19ec62a0298326491877a2f48b8e2c687721db867a229aa7e2d38b6a2dc8382609a37227f8aea22aa51a19395ce35f9b6a798848a8989f0d35fce5a39d8ae611f9b627959dee1269ae522acb8e029876e5b396c622a96b228896ba6e5897a25fca26))) (q (q (ReplayFast.packedGroup 3 0x59f880e001402312f841e109862a1de80a64c6877229e930e19385d6495934200892fa0b59d3e11892e5175c4be18a936a3db935912fc5d618a877a19e8a7a49584bd175c0a612f862a1de974e2eb8e0a3d8876e4dfaa7d12fc3fe18a8f6212f867a10e8cba225877a29e837a0298b8e4f3a4462118e4635086be87c8a2217582ba07e91661fc95965a5968e59e961e118860628f85e645ba4ea3778f111afc77a4f993ee4f293d24f193ba19086060b5864e64145d718a877a19e8a7a0298f6222584be38d843a32e8e460c98bd287ca18a28985d65cb968e5af964656f864e) (ReplayFast.packedGroup 1 0x2e58e2e3cd926245885d62a38aee27ba93e3d39719175ce2e2e5974e2e3a2e512fd74e2e396c65b296ce5ae8ca6042897e22a442720e96ea)) (ReplayFast.packedGroup 0 0x5d70298326491974e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,67205180),(2,14524141822477),(3,31333140553),(4,28368791731),(8,21366076957),(9,33860682256),(12,2254040223951671818252),(13,3807665209339877436),(16,25546276491),(17,4617890172271352356),(18,105667),(20,4185966545633048617),(25,31453435533),(28,5388982192421737476),(41,21380514333),(42,40185488),(46,1006141595472317387270),(49,2134605538298818797705),(50,30924181129),(51,4439367419224727175),(58,72387552950886658208527911752196),(61,77841),(64,17626477992636),(65,1182631125187361529870),(66,4477020381945421),(77,26883465353),(78,4439367835581750919),(79,25279154316),(83,31316581001),(85,15695472822345),(86,96949),(88,6062658566560393),(92,2309813791166388059792),(97,8213242644077193),(98,537803925088226399416819338),(99,53551177),(103,8949217221441565),(106,9910649901071),(108,46471725),(109,10351839843208710),(110,6626775675205649),(118,23124058253),(120,969248001152232199177),(121,27425579149),(123,25682597543),(125,9024756324577943),(126,49349180),(135,3735817413582200452),(137,39919713),(140,27690344591),(141,16042298025127),(142,27690344069),(166,4848408125258337284),(172,32932980379),(173,12252776573075),(176,4185967232827815977),(177,6204153849207316),(179,28494031381),(180,12528161934878),(182,15283953408649),(183,203411527983025379720301572),(184,4974933056136686084),(185,1009284947177169407230358553),(186,9914027673673),(187,25146241683),(190,17414661163673),(191,8950866627576396),(193,16041489551013),(194,28501422229),(195,14592727919236),(197,1182883855496568156222),(203,4185962271044033061),(205,6838365632402564),(206,28506636889),(208,14041896262276),(212,4439366594592057993),(216,27413240416),(223,24972638235),(228,4511848055746156715),(239,10066995192540174),(242,17479216185407),(243,21381065870),(244,25543128214),(245,25543128206),(246,25543126158),(247,13078081645710),(258,16041489558695),(261,8599512944793685),(265,9024541574591517),(270,66975412),(271,20075359784997),(272,10280715588487684),(273,7189454645172873),(274,30783392300),(275,24204364420),(276,30648916133),(277,13768094460553),(278,30648912516),(279,24204367525),(281,21222939663),(282,941668274796303753222),(283,10351222039006729),(284,47795846),(285,60386471),(286,60378758),(287,52260007),(288,30917873286),(300,42810465),(301,1952193871591457992251930),(303,2347283386292584606749),(304,4402421487763499568),(305,5660290128466959898),(306,10488934797694474),(307,9019315931119661),(308,15696682904229),(309,16655125407378),(313,3534590991695882244622),(314,6556821373609512),(315,31452124810),(316,16105367230090),(317,31455794826),(323,20438914697),(326,25279157388),(330,9018488072987181),(335,12942927009837),(339,6633704478090762800),(340,2769051042130483761676),(346,14044185307789),(351,6627055125469316),(354,12806297577093),(355,1211282345939880862388886),(356,22994559117),(360,34157429294),(365,17488612754017),(369,25277581452),(371,12806297577111),(373,42284898350257637790470622931733723662),(374,8670640303837831),(375,917783781660757141558409),(376,17342288648733),(378,14581570246685),(382,8949835696732189),(384,37773852),(392,4402950633113561660),(393,16934843550870),(395,30644963373),(396,8213242644075140),(398,34157429276),(399,34013000339),(401,16454603069093),(406,8142874722538134),(407,2237627805679769613),(408,3947871134829069),(409,27297350968853),(410,33742489740),(411,66650670),(412,32930613897),(413,24204364437),(414,24335139357),(415,16655125670067),(416,16654588274322),(417,16655125145234),(418,16655125669522),(434,6363594877924837436),(437,23123270279),(438,13012050987653),(439,20493046666767),(442,32931145365),(443,27566093964),(444,605636407737531469167663),(445,31320001173),(449,25412323989),(450,31328409797),(451,1894048284620626441),(452,64309909),(453,16791892478100),(456,32139201161),(458,21311373730854),(459,29975465615),(462,13449172703538716),(470,25541291150),(471,53310635),(482,27686410889),(484,11052161512006698),(485,32935873173),(487,8879260248074781),(496,4006951489216804523),(499,17273063298706),(500,13081982624938),(501,1182753896725522791618731),(502,32139204239),(503,3908838472032265),(517,27019256457),(518,4185544329946747404),(519,1182631124708068974633),(520,162575564258685586162995422900881),(521,4583130481708784654),(522,2999563005083423349252),(524,2171499380148477453466),(525,49640620),(526,66157242),(527,6349984026174197788),(528,66157228),(531,4241209726851438234),(533,58553407),(535,22279225379337),(541,34288006839),(551,1034912703361480397316),(552,7825802248416935),(553,14111832365701),(557,34154074829),(558,11406619797654020),(559,34154043047),(564,60140237),(568,15696548434117),(569,14595962014340),(570,15695473642116),(571,15696547383940),(572,15696548432516),(575,2142818482716334627848),(582,15833181032070),(586,4620283942765099016),(587,23119296029),(588,15145852553861),(589,1876493417822042649),(591,17488635875002),(594,13378805574179388),(598,8597929985124405),(599,8947705531646494),(600,1168531457044349801284762),(603,3428513389636768265),(608,160640589042863799521590318281878),(612,16108059989642),(617,612757325940889144336654980),(619,22829382010892),(621,2364179410627099641865),(622,17624188387368),(625,2309849960702234670221),(631,4403268665779235474),(632,22967089927238),(633,22962928652814),(634,25413634697),(636,17418830575277),(637,40135708),(639,1995748864086720455825),(642,4185540679342250537),(643,8949354802233910),(645,16383071587470),(654,66447026),(657,4439755275990543492),(661,4511425704493667994),(663,11969020535539732),(664,11970670340647444),(668,47278244437),(669,32805067465),(670,17342319886877),(671,17418832654996),(672,16796599290004),(673,17418832677012),(674,9017388561365533),(676,12936589629981),(678,12804941965853),(680,2759754239826828990986),(682,7588219999861902358),(684,29970737288),(685,34423820487),(687,34288006815),(693,2309813013807095421572),(704,16655527532178),(712,22831403407884),(714,2310319197164163615),(716,11688645605209612),(718,17479759379519),(727,33855423007),(740,23376050819604),(741,54066799),(745,8597586791188628),(750,9054500577939497),(757,24206461155416),(758,1727063133527556),(759,9432439138818569),(760,50155151),(761,4403690527253647421),(762,4476193597595150),(763,2111524470667882517),(764,1894259597957144077),(765,10281883819592196),(766,10489553272985098),(767,11498338459785),(771,17414667204255),(775,2310249452542388765),(777,81048),(779,93854),(780,13833189533829),(783,2436864160667457556996),(784,13763663172230),(786,310085905325607742423985711),(789,27297354648085),(792,8071813940457621),(793,1792762621682010100868),(801,32122948237),(804,14867878461078),(805,47759399),(806,4620069536920009245),(807,7436019187111981),(809,34145362543),(810,1163698193149439382459524),(813,4293629483509375001),(814,17626477194911),(819,12113723592721),(820,56978612),(826,12803044293147),(827,1182631123468561699353),(829,1400186102312719788297252),(830,17626207189147),(831,34142502416),(832,1163910547654643625309334),(833,16451657373322),(838,7260777668703279),(843,8880501775718942),(845,2365749693289369769092),(846,8811687750164),(847,11548249968359449),(849,12530075127439),(854,20217631886863),(855,31309763206),(861,66707150),(862,32126883466),(873,3036582946691994127380),(874,1182631125465595417670),(877,17625267687637),(878,1182631054821037216304),(890,14179207291023),(895,34145361436),(900,17625263749333),(901,88108),(903,17626208783061),(904,7298155903778819076),(912,8989020060222626),(913,17626477980839),(915,8142461599575702),(939,66126382),(940,2364178425472197347848),(946,2363746221198303044104),(947,33996958229),(952,13378874294458428),(955,4439367835580972697),(964,34426185916),(968,12806275492403),(970,4584536069885687837),(971,13449243309407287),(972,17625264532149),(973,13449243307596862),(974,13449173917031486),(975,1216004116748851499054230),(978,1903623860192323869213),(980,17626477227246),(983,17557085609150),(991,7009925527627107332),(992,17338547094045),(993,7154040715702963204),(994,203559),(995,81040),(996,66431636),(998,26478713482),(999,208749),(1001,221977),(1003,203529),(1004,207625),(1005,1182847401804331507229),(1007,201485),(1009,1792258112626897789572),(1010,207629),(1012,199439),(1014,207631),(1015,217873),(1017,3662869445675231742980),(1018,34556706447),(1019,32805062804),(1026,213789),(1029,219933),(1030,221981),(1031,5174006920213449742),(1032,219935),(1035,201509),(1036,203557),(1039,13767691803273),(1040,524607676662008246438916),(1042,51734693),(1046,217897),(1049,199467),(1055,22979043434061),(1058,13449172703538735),(1059,17474108310032),(1061,221999),(1065,17472090849820),(1066,34125177372),(1067,49629837),(1068,24199113355),(1071,33876400736),(1073,14676013456312340),(1075,222005),(1076,211767),(1078,5606954475387124750),(1081,34140093980),(1082,211771),(1083,196411),(1086,122591),(1087,66174593),(1088,26885014088),(1091,15696548432519),(1092,10492576661261834),(1094,3699591022661129),(1095,1182763120097561391229107),(1105,1985390081043893316),(1106,213837),(1107,217933),(1108,219981),(1109,211791),(1112,217935),(1113,17626208770748),(1116,8670227180917398),(1117,11759356200902158),(1121,7444104811786046486),(1122,7444245549811274778),(1123,20080191621641),(1124,3392695692806606351),(1126,208745),(1127,22279759104525),(1128,20217631100425),(1133,220001),(1134,8174891275718697),(1136,8386817162531388),(1137,32930351748),(1139,32122936969),(1141,17548748612767),(1142,20709452942),(1144,3500820990655270020),(1146,25012295335),(1149,64313509),(1151,10915890115400214),(1152,39919645),(1155,4402949244878872597),(1156,217969),(1158,25372271614534),(1159,203637),(1160,204661),(1161,7009926146103710212),(1162,1159188325357606077547674),(1163,3084576654265696165446),(1167,213885),(1168,2309849960703174191757),(1169,21380014731),(1172,4295602556186710076),(1173,66976469),(1178,2236207379969595496098),(1179,15969948371080),(1182,2310319823034555981),(1183,14540989771078735),(1188,13081710253727),(1199,2310315555570870810),(1200,26881104521),(1201,3529349403374287360567),(1203,6696735056362541),(1206,2198555526618858414123),(1207,2337338838533113451652),(1208,12117487982637),(1211,4439367835580984991),(1212,17626477220583),(1213,25415997093),(1216,11548249968366105),(1217,8811238468959898),(1218,34291955900),(1229,4620282292405036565),(1231,66126376),(1239,45173397),(1245,34273574542),(1246,4618312797858592813),(1247,17626207205531),(1248,3843623706738107012),(1250,4403371605406804516),(1251,1966107457730124298),(1252,33870643766),(1257,37769245),(1258,66650664),(1259,80936),(1261,73759),(1263,92830),(1267,34426682548),(1278,17419646114492),(1280,7258857692533897),(1283,1967268544432590345),(1284,14589760940061),(1297,4510227164474201242),(1298,26883437141),(1299,7825802240273545),(1308,34426185951),(1309,16860476164749),(1310,6697148184820781),(1312,12389946041481),(1314,28501420683),(1317,27425580685),(1320,6204153847142957),(1321,7464388098546716),(1325,25012239900),(1327,6202638772491796),(1343,17479759330844),(1345,21231852573),(1346,46473261),(1347,2328115147495326378005),(1349,17479199915551),(1351,4401717386933197354),(1352,37797937),(1353,1626381143155489920020),(1354,4402949392941738532),(1356,14595961962565),(1358,41442333),(1359,16860476164740),(1361,80942),(1362,16448964345494),(1364,2787496765994035334158),(1378,4617465066054509101),(1379,6849983638351935547),(1383,12393641540890701),(1385,11688644665709068),(1387,28501420679),(1400,17624993724541),(1401,48788511),(1402,25145982616),(1404,28628559496),(1406,23801450149),(1407,27295045803),(1408,61165199),(1409,66976446),(1410,25146769038),(1411,16654588274325),(1412,33733826186),(1413,16105367230093),(1416,12942928594989),(1418,20438913609),(1420,2365387293848840503343),(1421,62745767),(1430,17483255307860),(1431,4619860081033402409),(1432,114357),(1434,26745981390345),(1436,8178122433302569),(1437,34132786205),(1448,4618312381515194925),(1451,15209858668683),(1468,8914590545564826),(1472,8881057171544645),(1491,34157429345),(1492,28495620125),(1493,6836922120737924),(1494,34274623118),(1500,8178121091125289),(1502,27425577607),(1503,4620600608031853188),(1506,4401785689781578252),(1508,2253715536025596480021),(1509,20409235992),(1511,17548612031647),(1512,7858232463745069),(1514,8811305308611754),(1522,7473129860442765),(1525,2272847610726866517004),(1526,32138435755),(1536,4620603775844448418),(1537,923275503066725490189),(1538,2365369207839256508457),(1539,51199073),(1540,47795855),(1541,49201),(1544,17342319852084),(1545,3970287446398942866),(1548,5984762471740103197),(1549,2310318100881632815),(1552,595813447149213152348541572),(1553,17480430464142),(1554,7226359294286500),(1555,3699788614818142854),(1557,41433105),(1558,34291178686),(1562,14038112418317),(1563,11759356201177647),(1571,4619544387520626741),(1573,17338554447969),(1574,9059318469594262),(1578,6633810031200722985),(1579,63823566),(1581,15349722466349),(1583,30646815369),(1597,28361698446),(1599,31317904009),(1607,34426680984),(1608,81008),(1610,61172903),(1614,30646815373),(1617,17479216168488),(1618,8210902163741354),(1619,8811376985584781),(1620,31317904013),(1622,23130348169),(1627,2364576152505227966509),(1630,11911329555081),(1631,32123213455),(1646,4620604877225931406),(1647,4295601049061874729),(1649,2365476517696717479465),(1651,8600335166789685),(1653,9021723539210290),(1656,29583837332),(1663,8670640303853206),(1664,4511171809679945),(1674,34426157211),(1676,4566241923537394321),(1681,14250072158865),(1687,2310318101687459342),(1691,14525352717454),(1696,28373780620),(1697,8601029357710029),(1730,4186244026813684297),(1734,34426157237),(1736,219989),(1741,3428939870916075016),(1749,2253678104809418547208),(1752,4185614698131509797),(1764,2364612322455541808169),(1765,2291811122908271675),(1779,1144955796130354849916940),(1783,17413595302028),(1784,34426170043),(1786,32138417807),(1787,21246536734),(1820,17626203261628),(1850,7825593401697430),(1866,4185966406041653301),(1868,4439649723683007655),(1893,10492441101620749),(1898,30651277989),(1920,8987299652668566),(1924,6274522591290413),(1933,4439967002313991318),(1936,16450709168271),(1976,25140472974),(2003,3843905729190507153),(2013,6908254392179213),(2017,28642194053),(2019,1995749427243638925457),(2060,4620637028806089776),(2062,4421704454950695573),(2064,61180557),(2095,2254688814729420373045),(2110,9023998781350505),(2113,13449243306257967),(2114,14038809517709),(2115,23376048437785),(2116,32132126375),(2117,16173281397397),(2118,8811378329066123),(2119,16861283575442),(2120,32123213453),(2121,6561611630827821099),(2124,17418834507963),(2125,195425),(2127,213845),(2129,32936921749),(2130,6838846670838916),(2133,60378767),(2135,4511425704489727115),(2136,31452124815),(2137,22967089928774),(2138,20493313791503),(2139,8670639495393941),(2142,51730597),(2143,22280833894933),(2144,203589),(2146,12806297577109),(2148,28506688165),(2149,27432946341),(2151,26488166565),(2155,32130567823),(2156,199463),(2157,33737496747),(2159,25543126155),(2160,2364396008106186006549),(2161,3897348246159303309),(2163,32139233480),(2164,2365369205355131981349),(2169,2346020685824654588957),(2172,13833995626641),(2173,25543128217),(2176,40157238),(2178,90767),(2180,31326308996),(2183,6838640511356036),(2184,8142874722520726),(2188,17411174394527),(2189,41756302),(2190,22280832846357),(2192,2787497856710645404174),(2194,12393570708109),(2196,151333),(2197,4835074622627255300),(2198,34273574554),(2199,64317079),(2200,29853066407),(2201,276136600307031751799606276),(2202,32932193941),(2204,8670640303840903),(2205,24206461155401),(2206,22971519112262),(2207,12186470390404),(2209,24204364425),(2210,2309849960698873192589),(2211,11842739051140),(2212,14041897835146),(2214,16174088808091),(2215,34426681015),(2218,28642218644),(2219,4313548934653516954),(2220,23932512403),(2222,8918513877615778),(2223,10066998415078414),(2225,66713729),(2227,49114783),(2228,215893),(2229,17479216475278),(2230,6363594879814121532),(2232,211839),(2233,1182883608656207720510),(2234,22967089928718),(2235,4510276845343252),(2236,174925),(2237,16797136956100),(2238,2292126543291641391),(2239,16797136956052),(2240,16796599294612),(2241,17556546614943),(2242,14592735259277),(2243,7473128781458061),(2244,8989294401258658),(2245,17005177570466),(2246,215863),(2247,4512334934207001),(2251,215881),(2253,31320004773),(2254,9024618095294652),(2255,7445021947165175312),(2257,27552694350),(2258,34274623126),(2265,4472477100292630),(2272,8811239547181722),(2273,32139219109),(2274,16797136153241),(2275,34021144731),(2281,25550470806),(2282,25550470809),(2283,34274623129),(2286,34291938975),(2287,8918925657080994),(2288,27425327757),(2289,17626200897205),(2290,17626208790733),(2292,4511425704498656907),(2294,25374692257869),(2296,11056628142729757),(2297,26268053304887),(2298,6838846670840452),(2300,53303467),(2301,11839786261130),(2302,13449243306260015),(2303,612804715951486085588665498),(2304,1043666891110413513750),(2305,34426682555),(2307,17626476148383),(2311,7189451021032068),(2313,1182883608859946290238),(2315,7445551224578171471),(2316,15970350473352),(2317,181071),(2318,28507736741),(2319,16383072373902),(2320,34426713326),(2321,66976494),(2323,8918441256908940),(2324,30917873295),(2327,14595962014349),(2328,33191962760),(2330,11759356201950734),(2331,14863981154439),(2332,17556546616507),(2333,11839114910340),(2334,15145850968203),(2335,16864779538629),(2337,31319214733),(2338,1163827537165161588665478),(2339,27824827531),(2340,4602202692574348450),(2342,1804118820303951909),(2352,4472477100292633),(2353,174901),(2357,27017947271),(2360,64309897),(2362,23380216818196),(2363,8213862748890262),(2364,8671397023421078),(2365,15696548432533),(2369,23380213643801),(2371,21243959945),(2372,14038137640073),(2374,4512334934207005),(2376,32530856627),(2377,49888915),(2379,15969947823752),(2380,25550470798),(2381,1182883607762182372411),(2384,6556824359488132),(2385,276136600307667688697119748),(2386,14175577119366),(2390,4006810749037784198),(2391,15212555105962),(2393,4403268670215775896),(2394,2254040225876890908720),(2395,2355930439971834525343),(2396,32138447566),(2399,16797136145029),(2400,28642218613),(2401,27417975433),(2402,24206461153357),(2404,5118802502559740948),(2405,14592727393421),(2408,6274935719748653),(2410,17416687291012),(2412,2365583970761425308180),(2413,8597104277645357),(2414,24204364429),(2416,32930617509),(2418,28494080647),(2419,28494080651),(2420,28501420681),(2422,2365369278208000687145),(2423,31326309001),(2426,1173570164832963957310),(2427,14657823253125),(2428,6904025800944688714),(2429,24272759985225),(2430,4620604874010220709),(2431,9293627406424585),(2433,24206468498008),(2435,66431684),(2436,16860746704530),(2438,6977933679333511),(2449,62738063),(2450,41468456),(2453,66649119),(2455,3537448886468632621),(2457,20218434833935),(2458,34141458078),(2459,67500255),(2460,14037734197265),(2464,2254039801739206746124),(2465,8597104265026085),(2466,3699789372880132742),(2467,5388629661773728772),(2469,28360124552),(2470,3500891359399975558),(2471,54106185),(2472,24206461147721),(2474,90761),(2477,21231849501),(2479,9291426235685385),(2481,47795849),(2482,16655527532197),(2483,60378761),(2488,15146913442949),(2494,17626478000316),(2495,16383072345223),(2496,32930613892),(2497,6147208857128571930),(2499,4475982331013661),(2500,4370911592200213),(2504,32929827469),(2505,10464725373572),(2506,4620286965348356157),(2507,32528492181),(2509,8989294796833954),(2510,6202085401188881),(2511,4402140014936381485),(2512,15284770008231),(2513,16655125145237),(2514,10877042236038),(2515,16861284100275),(2516,59853461),(2517,4620602260527876796),(2518,3501067281528330889),(2519,3838674943876621),(2520,4186954117532690568),(2521,32930613901),(2522,8423313521318024),(2523,2002345645007969798),(2524,11759356201950751),(2527,4439367835580985011),(2528,1182495317449808838210698),(2530,2364612251259747990581),(2531,4169151857939541654),(2532,2364358781392341983249),(2533,4510297531466984083),(2534,4439966383031819926),(2535,1182630912361926251039),(2536,4511425704498662042),(2538,14521590422153),(2542,27015823438),(2544,27405883423),(2546,20218437193225),(2548,15146926027397),(2549,8811378326975635),(2550,14592731589266),(2551,14592735267477),(2553,8600133716494996),(2554,2309849960703174187652),(2560,2624001963996864590868),(2561,5118802021523403796),(2564,5912387942937547281),(2565,2142997639541859570193),(2567,28368792755),(2568,17626200897197),(2569,15145179881612),(2572,6849983639568040508),(2573,2364359765720039447053),(2574,7224499296082059),(2575,14041767813261),(2576,32805067412),(2578,17478940148276),(2580,28367743155),(2582,28367202948),(2583,1182631054339324796969),(2585,8883328695494835),(2586,17350247147173),(2587,34013027017),(2588,17626208790741),(2589,17479208583734),(2593,4602589926825755810),(2595,12531150966405),(2600,47266868),(2601,17626476174523),(2602,17479216476814),(2605,17350251357876),(2606,12390349482628),(2608,7444245754626742810),(2609,34426153645),(2611,4830535838628321796),(2612,39919712),(2613,64309892),(2618,17273598334602),(2619,25009673871),(2620,31320001156),(2621,31320001161),(2623,31455794831),(2624,1995876234059930996868),(2625,3898195767496872068),(2626,12803069782666),(2627,3897666902407590536),(2628,14595554095751),(2629,4617889892538796553),(2632,4618312934497517621),(2637,10947106513543),(2641,12428896515683887),(2642,9059871989545148),(2649,34426678943),(2650,1182883748497923013679),(2654,14592727393417),(2655,25140474510),(2658,23795670665),(2660,21380013195),(2661,15697218472580),(2662,25684423319),(2668,37773869),(2669,17333980783121),(2670,21381067406),(2672,2365586928871181183017),(2674,13689750181400079),(2675,17548748608671),(2677,66707173),(2678,29583829657),(2680,28642208404),(2681,34426680991),(2684,34426189013),(2685,14521834166797),(2686,17626196965037),(2688,4402950081741118000),(2690,171823),(2691,3091922545385173437460),(2693,34288004767),(2695,4620286977173972626),(2697,6733021359713422),(2698,20304695940),(2699,16797136160921),(2701,26487380109),(2704,28367202957),(2710,62750375),(2712,17626468281511),(2713,10915890115400217),(2714,32932976805),(2715,4758337853920645636),(2717,7825802248416918),(2719,8949636802622617),(2720,159786306414064146735172612),(2725,8918854247750298),(2727,32932973188),(2730,9024135441238660),(2733,11407790846519817),(2734,17418833472196),(2735,32932979365),(2737,16042700419222),(2738,17281662946454),(2741,34291936927),(2743,21053289293333),(2744,28369562253)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33327,get4 s33327 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33327 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e44ecb3b29d113afcebe7894ecb74b85226ee4ebf7a885226ff4ebb628a9f65ef4e9b7ac853a7014e937dd9c39196cbea196a2b9378ce3638f888512cd34e12c8ddb00892b112cc4b24d34dd74cda5b274d4dd3a488e6a2564583160962238549f327c8e1536bcc0295c4d7f2fa84224784d575a48022a284d1b11380921464cff3aaa1b533ee26a9d18dd63c74c4b201819d310e3da1534bbb2ee996d307c9a25c14c0f0b1a5a21a9a5b52fad3564ae80226034bbf1509e492eed6a2a0d9c692e5de2e79186a67454b372cd937a7e2851e80b458f2ee858d0c5cb8a0c54b374de850214d9fc52bad73a34a970927bc42249a49e76e7848a7d549b75a487f25b847ef20187ee53249a763c9a6a12997b525fc022067486f52794f621b945924dc54a80b49133a2927922cc16e8fc96122de453f14fa28e58848ab2349a85225c86e52a484f89da58a53e411f8e1811ea3c484b18198a9209ccca24d48230dda2bd1e3e74e8ce867d1d4cb662d6a4ee8ef47378ef8f191bcc1f2139425f9e48eca094825e6ed46bf21384f519eda8e6938a5a622465b2c48659139c86635384e519be46aa82955117ec7ea17e463f6d682566b2462b11c981203683ce3248e7233e458b162a54117de05a1e19fb117bced66e8411f0478296288823916dc6fa9f9458f16d858ea4589b5179d5ae0db45d711d992a9d08c0238ea8b63a045b71639b021219b29163db5aa459e4915fcc0a1a044bf374a72d109c47611c8c1a00b86810cec1fa067426f2038f2905cc4621cd40a7a7e80a5042c02e31040a707e8806385404b186860a56140230ff804a00880a6042826e0e281729838f92303a3ba02782f24da8fc64fd41730298022012810a09b832605c426f2908b1a0c993224c993d65bb924697b9f4e1db877238d8c924e08caa5aa925629e967e56a962e7e396ea20e880e11882f27ca804e3d189125b98d1a7c8410b0298b1a0128326008810a09ba3ba4fd85e6a5fa2ce32496ce59595ce11896565d28d7632986060a09ee909bc10a029804a0c980222f48b8e5b793d65bb876e1dc960691196aa59f95aa2118d4258b82d6118826e87c8a225b68a265b5833a3778e6e80eaa0e41f433b38d8e9e3dd858d09bc02201296ee58b80a656a93221dc8f765b986069118d4259f8b8e5b4881e2088a99042c0a60c9802204281738d2804a4da8425042cb1a0c996ea5b7883a1db877232496aa29e967e56a962e379880e1189f2639a9f29012c0220128f6e04281723d89be25b941730ff80a60088f260128f6e04296e605c826e2e3908e5cba3aaa5fa2ce691877287c884607ca87619b97222e5a84a0ae93aa604a2ea38b846217d90da1caaa0e20b869a07e426f042804a3db8f623c980a6423970ea5fa2ce691a9fa60485f505cc04a3db8f26423935a09b410b0128f2616d8425012c3fe0ce80a60128b1612f85d60428bae9f4857e2658bae3aa8f2633f8a420c98f920bc89a64a081724f498361d493e1042c04a12f8f2602984264d892824d69a464ce8a260429331175c33a029804a12f8f264be84262eba7d2303863e4be838a3f193c515fcbae9f48a423e4a86e0bc89a64f7433b0ff8339079c4fa079404b0ff84be02985d612f8f260298b8e012933a4ca935a89da97e329927e469404b0ce85ee2eb84be3aa80a62c38a429838f92012809e0bc89a64f693ee05c8629012c33a0299f8617b804a12f838a3e4876e0bc8fc615f93d918ac62a4f445ef3c980a60c98b8e109933a4ca935a4d8a27690b91a50cecf260ce44bf0ff80224c88f26029833a29484bd09bc0a60088772109833a3db96e6691804a09b82ba8ea8846a5f81f21db838a19e86be17a96be5c696f659195be8be89e638b8d5643684622cd915a45a872a4029096192a80217b84ba5bc46bf0299a463db8b963d2970d19eda461dba97e6048f62a7e85f73858b9635d964e5b193aa18d846217d9ee90cec0a62e3867a0ce9a464f193e62bba2ce4f48e2e21986f24fb45d769193da8b3857f4f4862a4fb433b19e833a4f893e60298b8e1db93d238b86be4fb433b0ce867a029876ea5fa3aa07c8846175857e2fa8a265b1964e60d970d15fd6ba56e96425c88b96139c4e6841433b19e80a61dba97e8ea81f221185d60ce8b8e2099a5e5ae8e2e2e5a2e509bcb1a0c9a97e8ea9f8e27f836e1e887be007827a09b857d19ec0a619e80222e393d65b7967e1db82d65aa878e2888a1e5b4a2ee5b5478f5b6878e5b48a265b5983658b478f89d91a6455a2e24b196e51d4c21e7b846bf2bb8bea35281f28b9884694c462b2e3a2768cf91a5175e2ce17545e75bb9a464fd45d759196be17a98365c644bf33f93d65b7876e2219f4d109c3fe008974e3de867a1098b8e33f84be4fc93f64f293ee4f18e8a2038c1e4f9a2ce4f488663cb8e2e312925a97a8d2248f93da4f7a5823b944bf0e28f7a5d380a62c683261dba97e8ea9a46a4d8c9207c884635d84be175974a59595ce32999c5) (ReplayFast.packedGroup 6 0xbcc2f20134f977d99e0a1a89f0d369ce3691c4d3f05696920568da634f802252e4da70ed815aa284d3f056954d326ca8e4864a5721e8f422954c4b3128c9a80285027eb4c9b14d90f5312e07e7e6850a7fa4b8353c8f7253b49b78029ee616f9f7d20ce7520db47ff20c8391178c5e21ff498b07e897753a96e2200973d029ca1e35d898a44a89b600897422e080a68b185fa25da0b220481d23264b83352a34526dc0a68b1912a53a94f625d8b8a2878a2653894da89d91a646b91568b8a32e4b194c21db8d3e4ff497702988d34d594f1029c0a6262897653a85fa23496920ce8c4a49c49772348bb22628f9623480222ec898a0748a1e49c904a27589769838b81234c15a2629b19029d12a029802242940a72ec898a53a88d202992328f1892e5b840a75a480a60ce48d344a974253a898a056969226d88365b88a1e15b971e352a70e5b0833e1db8e3e3b388d235d89fd234c41a0c288d23828b0aa7c87523a049ff7758da275f49b70568bb22628f9620b498b2898f7a26280a298380922878bb23d889b61fa815a25f89d625d900a53a94e25368dfe97d8a7126dc41a262801e02689fe2898f7a028a60e2878f6244a89b6008900a50d97425be971e51282ca23e8d4a570930233b8da61848dde4ba49ff2c689fd26dcf623de898a028a60e28994ea028809228794e22ec900a5368dfe29c88fa90d922d262cf7a28989b61068bb24da81d22879362275866a2d88b72262936e39a8f1d4dbc82e106906a2f4845a300935e085891a3ff8de26264b8344a900a53294ea53d94e22e09b954dac9b610693621135367547a02a1489c653b5df6a3b5852271344c33b984c14d8cbb20568e0e3c7a38e19a8276070935f41a83cd402d4e6008972926de1923de8e0aa108c7a9d4433b00889b60ce49873058986402535b53094f64ff94ba8c794c94d5c0225cf47ff53287fe53c534701393431be86ce8ac489f3118926227533b71e9bd61a99cb94cddd867f986a680d53339f095654cbd5669f097094cac3ea55953275cf8f830088f814c8ce3a3fc8f1d4c7c76e86251f744995760fa9739450d1264509575449d12653b44fb13e91f54c6c4fa5854f9713e8f95117c4fa1174cff13e8cfd385c4fa96e48b313e88b127bc9ee385453f13e853d24bc4fa24b50a34288e15229c8a638553176128e154c4c4fa9074a9b13e8a991b5c4fa1b5444713e84454c3c4fa64e418b13e818919dc4fa19d42fb13e82f94c1c4fa8fd52fb13ea30d4bada3238552e76528e154b5c4fa9fa434313e83414b4c4fa5df52cb13e97c94aec4fa52552ab13e9779490c4fa49052a313ea2894a7c4fa51d439313e8391076c4fa07647d713e87d54a4c4fa4a4416313e81614a6d97a385529713e935d4a3c4fa656470713e87054a2c4faa9a528313ea27d49fc4fa62f527b13eaa35271c4fa271527713ea19d49ce9fa385526b13ea335493c4fa970524ba088e15491c4faa3a523b13ea8ed48dc4fa8fc5233a318e1548ac4fa54f50574158e15485c4fa63f520f13e995147ec4fa65f51f313ea47547bc4fa8a14d4713e8d45478c4fa85851df13ea291474c4fa84851cb13ea17946fc4fa57f519713e961145fc4fa845456f15b8e1515ec57a385482f20b8e15159c566385457315c8e1515dc57638541d70758e15158c56238545571558e15157c55e38544df1378e15156c55a38544e31388e15071c1c6385445313e8451113c4fa113463713e863507ac4fa07a44f313e84f113bc4fa13b45871618e15210c4fa210483713e883506fc1be38541cb0728e15136c4da38551430f994ed44fc33e9e341d30748e1544ec07e0239b7a0d29da544dcf6244be9e68b1512b5ce94ee0fa94ee55d91270089739448e992013511f1be86fe2a0510b169940d441d4d619394c543dc51e7dc50f343d90f280750f714085367ee403300c90f614c85367279cae2969bd143dc4c2152a68143cc51e7de50db4e5864e4e64f9785ea5ba3e54d1b0738ffd00ce56a00c853a769a08a296a0a92fac1fa82b445f1178d191d4cbea1d447372fa873527bcbea27b50b72fa9f8d428cbea9a2421f2fa821d32acbea32a4c672fa8c6527fcbea27f49832fa8981424cbea61049632fa8961423cbea61350872fa980141fcbea8c550732faa88541acbea5d54ad72fa8ad5418cbea9d6505f2faa735415cbea9a643372fa8335402cbea8ff50032faa21d3ffcbea8fa4ffb2faa1493fdcbea9244ff32faa3bd3f3cbea8ae4fc72fa9229390cbea3904fa32faa31130dcbea30d404f2fa804d3e5c66a97e432f3e59e6a0cb9ff13e5cf9614985428074f977a4853678f4f678079ff21529c593d6de767a8853679145df2fa835e1774f570c0830a027aab9312c68e312480b20294f1089c226a344f4f58c95853d2e5268b386825e74f2f663920e61743c394c93060f0a3a53cac0124474eeb94987a28ac4ee73b9951e3a48a5a5494ee714285229a0470f249870d3b5dfda71d8506)) (q (ReplayFast.packedGroup 6 0x9da696476403756f861a5cb400b15e815a428867a204900a3d28036290800a61783ae539500b5fb800a6694813204942d3d2ca422d08b663c797e62a2973119ec57a204867a50b8f2d19ec5f219e800a5fb40370568035314d00a5d4467b3cb800a19e481315e815a4288b662908b423c788121cd8a7a2a297325c4867a2d98b420568f1e29097320028f2e06582924fc4a8b290882a3b686225c14a7b5f999f60eb9879204ca4220494e520ac82a2689a4a3b699e520ad7d23b697ed204cb662d0857a0568f1e4288622105891e19788123b694f1204c15a1889a4a5fb806e4678c52268800a20a8f2e1558001197c65e29e8622105881215297ed29eca42539465f2d98b423c78a421cd88121979705204c622105854a19ed7ba29697dd197ca42068973220497d115ec65e47b841a15e865e021867a1588a7a42882262938ac62ab8f8e4248a3129ecb6a2d88a4e044827e05f804d19ec57a50e8b6a19780862938aca146867a049811635f83ce3e3473762197ee0eb9a0519ec65e2da80862b28c260f3827e9c9465f51794229a5857a2478a4a19e87ea15880021cd865e30980f620b8f4a44d8f7a25f938d1cdcaae2b08e6e25c467b2ab8ac225c8c6e1068b421cd94229a58aae2b0897215e8b6a2d98a422d0877639d8f160018a7a539867a309a25a8b14a7b2a28a7a8b1545f2ab8ac249a89711cde8b63988cda1cd545353b8606527465f34f8a4a293883a1a18ec650f94425128cf2197544b5ee97ee1a997cd510d87a69c86a6672543f69298721a999c14e3d7f26939a7a051938d50eca42293a7da9aa942f2da8aca9a58c2688283cd15ecac22abaa4215ea48615c91ee25c457b0248ac22aba902a3d828a428809207781e615ea83e000841a9ea891e9d9845a1438c3a50e942e50f98866929a7260f807636786de41ba18222e96960b594ed50fe76650ea766290876e44aa85236799ca61e84161a9968d50bcb662d08f1e290985e660999aa808f2e50b543b2d98b423c78b6a29099ee61d9a6268f892a1ac950d50bd9a61ac96a5428d0a250b8e166a0542f2d88b42275815a4288a2654285924fb50a32d88b4242889d550ad5220088601428c41a2908a4e428942693586faa4454272898225508c09aa16541f2da8aca3e382260f381629a5815e4c1541b07ea0b54a4ce7e2b987461734eef39f8eee1dd52373688f8d225c5fa517889654643c348d929201091960f054170868c22264540f8e9804241a40e32b28ac229380e1502e7d6013457f1138452007857d24dc00624d9c694b8ca4e0874d5735594b9446cb928bc95a53dacf7604049873018985310cf723104f4b21e8f490c5cf6a0c5489f018889d202c8062024bf316a8bf12b4c41e446474b4b8858512fc74a12f49832f28981062c16e06241870a28185258cad225853f72d297a9297e70629753ef00093ee140851e66653ef660850a67d510b1239b153b4c812201969909bc68e09b40e3038804d2f9cbe662898ce14d98b12f9cbe614985426664be767d852e660492b2d98b624428be667b45ef24a8ed217b9bad3b4ced23b69ba5468d3ee4fd91a26b853f714b85366ba53ef6d39af61499b79468c5426d0519b008946d446c15e034804d414d0021f84cd74689052466904e3ec8c8a02c8c46249911a335a73a03f53eb5d797622de510b6969a562de4e9b712850a72c423b8eb82393a4c50a3a68e9270d9c3e4429a9d4f8c38a20d47fb3c08e6e71a9c5e4fb9c591fbc7ee59f87fa52e466319892414b2d6c200894c1368d3ea008939d25bcf0e8f286632eb92c9179d5568a7955913ac76e2c6815a34f883a9d38e0a3c08e6e22096062ce8662179912a368896e4ea84ea816496f056896e15b93e26e48d9a7cd4da3830a0ba6e29f324ea8da2122a00615b9e7d25be5da366896e6e353e312684966d145e705684720ca85e5198c76e20e88825818b3a9b1835e056867239b883a3c0876e9d38d3e9e28f8e4f89efa8149e528138d9a198828a71b53e334f84ea4f89e8279f93ef36691294f8c69e76c848e75140bb02c80b94f7c76e334ccd23a0413324781314f6c3560d9a22129ee29e29e47630cf88721d853d346e835e1dd53bb4ee8232333513f2f4913d4f2d3ca1239d761a79fd54f2ded21a79d39244d4f653c94de53a89125384a0f5b28a0e5b04b972e5936f4db9d6a1a89d814dbc69e5e4536b4db9369215c85668e53c37a79dd21ada0f5373de2a75986b67f242b38978dce0aca5220f453b31d084254e8c43a32e539734f815a4e599d526ed0fa26e539b71a825a6d6539763a86a26a345eb17a97294e1cbca9e6538367698f21a89a914dee1c276153570d78c25375cdd6798935681c53732ce888a8339e8a1a8a0594dbd36e7a186a6794536f1ad869e815536b7639d221a89db54d8e0ce7a286b676e53571ad9d994cad6c25b88d3e53a943693097414bac0224ca52c705695ea309522f7819d0e1a99ded43dc5be50350a70c98225) (ReplayFast.packedGroup 6 0x5b8a2c612d95720fd8a925a4a2325b0974243893aa1dc9436a9996490fdc95e3d8a2c624b96e26f8972a0b982fe0688d2a1fa8d3e0b583f642085524ea43f70688ba240591522cca5910b9e2c63d88bb241e8d3e26b895e0b996fa2c4907a4d3974212d95728b18f6249ca3ca2bc8b664ca8e3e44f8e823378ff10b9d07a34f87ea8b18bb225797422f0934e12d95723d88aaa49ca3ca5b88e860de8af250d932a3b3833e5928d4e1d48b0a5ca82e644c83f63688a1e5c793024ea475338f8f628f28ea62db815aab28e82328875235b88aa31a9bde0c2857627f4af33d8a3ca3a88b6e49c96e234f815a4d38b1a1db83265b0867e9c3864e3658d8e361a0667f6875215d8c6a6f74aab41e8d3e8b18bb23d889af26b8a99278cd4e592495f12d802225744b70fa84b526bceaa3c349ab2eba60e3849c723878e3e3aa932912dc4b60f8943512dcf628b184b65ca876e5b0831e5d0876e5b08baea769692382a8723aaa3665b844b70dda2c62948b9a0f889e20bf83ea5d0943612d8e0e5a482d62bc971e2aa96fa54c8b9245b917a46090ea8b8914e406a8061db95165b08e2e8f896e220b81fa0e989ae26a8d862cb4af30fa83e250d89e20bf83761db95165b0831e90096492aac3b62888f8d12dc3ea5d083e250d89e20bf8b9a28f83760eda2c62aa916e45e90ea4538f8e2bc81a234a95a612d96f92bccf621db96c21dc8af25a44aab0f883ea50d8aaa1dc96912aacf628b189e20bf83ea0f894362aa97421db96c20b58b920f996fa48d8bc64048a225c78d4a9c396e220b83a607e50130b58b9a0dd83b21fa8f112f1cf6240190ea2bce3e25b8882e3c44aab2e68a3e0dd81a234a87725a482d62e4a8060f996fa401901248d914e12dcb2212d49e30f883b60fa974250d876e54596c20c78e2e3e38a2628f8bc65be8af2287971e23e8d4a2aa915e49789e22cbcb2e3ce507b8b18f623c442ff0bf9709037c66a45940db03780daa9da74140fd03e6ba9afe1a69ae540fd03e6d986ae6d7503f1a486a26e0500b186923533ee13233e4f9f106842216049174f6891529ee7822de49eb29e89e9266c99a8434b033e38b020894f4b10b885d34cceaa4914cf33bc8ec1066d86a4e7819a5374c4f1d982252c0c3262b4cb1a1dc929647b836d245c9169864a8b2a29ec21229b392a2c4a61239b0529eca7a7cc848a6e24a7b1299109292c4a61239b1d1c0c7023a049eb79f9df61269aed217de9e782849a6c047d73ca87d520ad33a148a102204e06e1a99ddd1fddf9675986a67f247e35e29bd11e1c4b241f93dd1cde46233446df46695c119eddfe7a4849a6bd46230a381e515ecd0a16044171fd880e53243df02f804d019d29e15c403700d90ae15c8e161b3809218b8c060198b662d0a7223c792820f785e267d43df00d8572024862e30190ae38586ce019931a00092969c8a486290800a864851e1889a0666d986667b981a0a799e62fb81120d1903e5e341132268076217922644540672da8b6601987e100dca42002a1922da8b622928aca2d08112275803634f856eaaf9daa27a867649a8c0615e84161978522000a6ca1e991e250f83de268932d197cd3e2da8b662d88a4a2938ac22b18aca2d08aae5f7944a4fa97e22c087a21a0874200097d643d97c5105ca42002a1922928a4e69094425e9841669586821d08926649849a574457b19d8d3e2928a4e1a192f6510944a148800100dc1122908a4e15ea7da00d457b2d98b4231da8b639a8f1900dcb622d08a42002a19204489d62da8b662928a4e00d865e00486821559445044c15a1be86ce1bf80372d08b6a290800a8648b662d889d63c7865e15580021f88036044882a2a29a061cd99d21e194cd044ca4267d8a7a67284161e194d100dca42002a1925c497325ba97021888786670400b002904a1dc8a42002942690e400b15e86fa15e86fe15e815a1068b6a2938aca0028f4a000881200d9a0666985021b7811219e46df20480360028f4a669857a0569a72692889a62180760248c4e5eb86ce0009a062da8b6629387e267487860a786de60f8ad264d849256a46df10481521b780ae9a34c4f20480360028f4a00099a615e815a681841a2da8b669ea983e1b387e267482561e193d5204c00a4288ac22aba48615c89720a181e500dc57a00d8f2e05699822d98a422d08f1e6668eda5cc40370028f4a000809215e815a428841a2d98b4200d99e61408f1e6908c4e3b688124028d3284991e641986de33c982934ce9b64fc4cf3293a7aa2b4979a467991900dc00a15e815a2da8aca33c862200d828a19e403729093e6290803533ccc5a0028f4a000809215e815a428841a2d98b4214088123c784162968eda33c900a476a7aa5fe86de41e8f9e34c8d9e25a9875476ca4e5da93f209497fa2b49852467c492572500b1058b6a2938aca044827642fa6960f398953d2d0a28f04813002841a2908a4e204811200d93e5044c11241548132da8a422b280364f9867b))) (q (q (ReplayFast.packedGroup 6 0x1d87e27199bc21e886a671343c320d83b31e987e10d3cd3e0569bfe5f08eba5289bba1a9880a6f942733c081b209c8f063bd834e10a895d0d3c52e145842a34f83b21d1800254297a296d92a20d343b314b842a34f83b205993065428b950eccd3e54283f50d3c6b60b1427306c852e1458d3e10b842a3bd8f063c088360ec834e1ed87b200083c220d87a209ca5324eb434f0ec883634f842e3c0834e0fd82724b1a97e4eb43f710a83f50d3c83634f842e0d343f796886a296d43c35e8a5b627186b617f9d590ecc8363c081b21518d3e10b83c21ec87a226783b10f0c42a3c08d3e10b892e20d834f3c187a60f093ad06ccef63c18f0234f83f622a883606c87b2673899a06541b320d8d3e22a842e06c83f63c0834e10d86a278487a2267c2aa26789ab8ea93ad267c15a0c28f56299a60d266da721a899c9257cd3e20d87e21e887a624bde121a8834d246d53a51548eb63398d219e836689848ab0fd81b222a86361d248ab20d83f663398d23bd8f0606547e33e384ff8ea822506cc3f63bd8f063c084fe06c8d3e7a89d2e63398d21f887b620d89c61e88a867a3889f296885b34f82ce5ca94e68ea941106ccf020fd8d3e13f87e221686b620d87b206c82c5216c89e3c083f634f84fe1f8885a1edc7b620d489f3c08d3e13f83f61f881e620d87b20a3a685216cf023bd9a7269d994d1f8c7e2216a06a1a79dd9216c6b61a89d911f8dea274b86a679644ff0fd8f023c18ef613faae234f99ce490a11a20d808e1f8994e20ac15a0e2a8baa8b92dd1f8cf06ab88ef634f83f63c084fe67389ce49044ff20daae217f87b21ed89c665a98d213f927a66747471ec883517fc15a8c2aa2e89245eb02c8926018889e03f85fe59a8fa915fd0b20be948913bc23e2c043f720d815a0fd857e8b387462b48c250fdcf020fd444f0b585e90fdcd3e056870638587e21148c06113801a13b83f618d84c5209e0e276f86a6817480b1ec87d746f87d50dfd3fe00894350dec6de325802214a42f70bd837a33a42f70df94590bcc2f60bc45135398022504434f3af834e14485467f046c334f87ea1b0a4c693a40d7035a4f228089191ffde3a7a3850a787479343b87911e6c4be918460305687eaa85897e18043330cc832627747539498c251b6d5c251b86de9ad46c74eb82d3325852a0fa82d114ad4c2118949d141c52a1b1853a14c850682b9fc634f928a840875202686da204475314e853282b815a11346c73a69cb214d9c924a28d3e056844e1c186da4ce40eb03a819d196ced220294b9195d4be75644c780a9d7a1a99fd901dc15a49d928a34f83f613194be142978a72787a201d9c9616691ee6ab85527078492335926a72945531d0857d131d28a0fd815a49d8d3e710951e6ef86a670b87a247b926a15f87423a443f734f850614e83f512dcd3e3dea2c6375446f20a87f510dc3b21449fc21ad9d610fddfc20fd870675843f71a392767ed86a67e491ee6cf926a15f9fba1c68742aad9ec64458c8a126a1b211b43b30d386b66f485166ef434f711851672b42ff05b815e1d242e74a2929e14640cf033a489077c176857414b0528f6e03a94f5065c7a61ec87ba1ff414b53a80eb12d895e55c80ea8b181a238396922a68806382972a0b58b9a37797424ea842e8b396c21b190c243290d26c88a622a591fe59240eb257a2c60688e0e382972a377974212d95720659436941916e43480ea0ce964a8b396c2a9993a903ac95e8b181a2382972a377819650da506460901a45ba2e243a8e0e5a482d62e68a3e5d08bc21fa882e5b8837a3a583b2462814a592885a35384c61e68f3a19586522a98e2a257a2c60688e0a5ca8dde94191823e990ce2bd8e0e5a482d64d4934a1b1834e4ea843610c80e9065c76e12d895e55c83262c6a2c60688e0e5a48e0a5ca82d63818df62f4934e5d08f620b9833a68a8eaa49c924a59282fe2d08d4e0fd8d76691923606585525bc86ea98481de00e801e3668d366f4455334289ee41f9e35077c64a984803a00781de6f38e524e143f73d8924a2d192723aa9a2a0fd8d9a15496f234586ea421aac677245532d08e063828df613789ee196aac691f953283543f72d08e0a77586ea85193f683784de19695310b9d6c238383f65a441a325797428b18f6206882e61db87725b096923c483f720b96e2278a70d0b9c95e3d8a2c612d95724d382e606887525ca855250d8af60b282fe2e897422f08f1220b96e20de8e9622a88260fd48ab28f89a22678a5d1d4ca422c2a60e2eb8f926f889aa02788ea3c4932a3c3913e3fc4553257943606882e60bf974212d95728b18f6229482ca1548752209cb122f48f1248c882e0c2932a61e8e3e0cfa4f23a047530b28a3e2e88bc23c487ea20b96e20de8e960ec9006403918a8b48999154c95e50d82e60bf83f75be88264ea41a32578f628b1892e5b89be25ca82e60bf81a234a8ba20fd8a925a4855245495a626c96fa25e971e28887724804553257892e) (ReplayFast.packedGroup 6 0x3c88d3d020c03605687ea3d880ca20e80820c9a34a25f408302080ca00d883a0bd876e44a83125c78362350834f5b0957254e8c9660581fe218834d0d8d6c255c8da6211953a325981607f8d520d3d01e208431339d8f8e0bd80364eb815a44a876e2c6973e2f38a225be8c9633283129d084729b18a4256ba6950c4df4a28783610bdc0ca0fa8f8e0bd8a2255880362e38f6244a93ae2468cca1818dba2878d2d0bdc0ca00d83ea2e38e763d8956a2c6912a4eb957a3e387ea2468d52181881e5588126289932e34b854e0c4921906ce3aa20e40cb02094ea00d94f22e292ae4ad883a39d87ea3d8912a2c680ca8eb945a51b81b253882f6536812628994de348897a0c4834e859914636a915a4558c46330914a48f91a626ca8323b88a7201b8e8e370a5450d3cd5252743132e288f62a389722f588ae1b242f733288fa9e7949d06cd46e53a8b8a28894da514a85e3488a1e53740cb020803620e939e8eb9855020cf7a00dcd3e05687ea3d8803620b80820328f7625f94f653a94ca067876e4b294fe8f98e2e4af864e4978b268c687322a5a535067c82e1fa815a25f94ca53a912a53d85f20df8afe51b819e527a3fa353926646da58a5378a1e5388cee20f419f0df840236840cb00d882e34f87ea3d882f63dd8c261db80ca0c494c9032c34e30940833dd80823098082067803620b8d3e1fa8f6253294f60bd92be27d40833d8803620b80ca12e819e3dd808253f8d3e1fa94ca4b294f619387928f9408306c874e032833e06c803620b954a06785623c08e7634f8f620dc91ba1cf83d25148b96089808209f85150f4c4b234f835e0da8b9642d86010dcc19e51b43538a684f506cc33e0f48b7203280423dd8bd20678036158882e3bd8f063c08d3e05690e613d8f2a4da876e73a8309067c03620b815a34f87ea3d881b23098f7606783ea556957e9469bed06cc15a1fa8f623dd897d032c0ca06c834f00d882e3d8876e3dd827106cc03620b94ca0328d3e1fa8f6206c82f63dd876e0c4d4f64af94c106cc0ca1db803620b80ca3d88f76065d2ca5328d3e1fa94f64af8372a9f40cb032803620b815a12c87ea3d8822630981ca0748ffe0df88463dd897e53a94ca53d94de2bf8e962e1949ea5a94e2288912aa51884d032c0ca00d85860658f7606c803620b8f621db827305687ea067897e34f83ea879955906cc42a00d882e34f87ea3d894ca3dd94f61db94c2193a3e64319259065c0ca00d85860658f760568c2606c815a0c2904a51b822602994525379bc275e89a275c41b3412a60d065cf6206583fa3dd85f9065c37e5e59405032cd3e3b38f020ae8a7e00d882e3d88f761db80ca5398d3e5af973694696dd032cd3e0b58f7600d882e53f815a44a8f020ae81961618e7616281b2032888906cc2ba82f8d9e80386a67f440cb056904a2c68f0612c8bd20c9a2b242d836e39680861169092300a826032800a2b941970ae8036161882e3c0815a12c8d3e0658a7e3dd876e2c6904a16281b2131978a20982d629694fe81aa0c609890da42d888906ccd3e056858a5e2839e53941973b38d3d05ad8ce14298a101dcd82718403720d816a0fd827206c8f063c08e7634f815a01d8aae2b28ac62b08b522da819600d82825ef98c60f397fe1488c2600087b21e9952a62ea85a0d483ba027976e25c98c22499561065cb62290815a3ae9276275942247b865e14e8f2e307998d01dc31239d8f023c18ef60fd816a18d843606c856a01d8706309835e0a587461cb81950c4cf023bd81b205a863610d856a01d87b209c8f0634f83122e5853a0d3431310d8c2605a83f605691ee2ac8f063c08ef606c863610d856a01d87ba22c829501dc15a5288c2649d82fa0c48076130885a1954313056809a15f92de9e5831115ac63605a81b23c087a61e894a21c1856910dc63605a83f606c8ef63c18f0205684b22f493e28b38b7a06594a210d87a221e80a615a809a45f857e41a8992086984515acd3e01d93663b586a61954437056863605a81b23c18ef62f483f606594a249da2ce4f88f0212ca3aa3ffa53294987e6021809a95f821a1a080761308c1a50c8f768ab965a32d416b0568e1620d83f609c81b23bd8f063c08e7617f816aab884361ee856a474994e63698ca198cd8244a4437056816aab88436198aae2846808e65389ce20a474746e93ad05acd3e1d18bd23ba816a303952a065416b8b3815a12c87a2609868294c8d1a05a94151d1cc2629f8d3e1d18c0e54a938a065474730984b21ed87b21e884360b1a5b61d1810e049885a29687fe271a45e293908d1d1c2c6309a696271889e1ff45ff0a383f5145c15a12c8c26a2e90b24d743f70fd8ef620d87e21ea941e07986d63e38226aa5a54aa6e4437627850a5e843f754281b210d815a3c08f063bd81b209c86760fd44370f094a10fdcd3e05683f614e84363ae94a26298b960ec87d510dc15a49d8a860f09276148853a3b993e609691ee6cb43f734f834e0f08836)) (q (ReplayFast.packedGroup 6 0x428072009876e068804606c41a300d8d3e4e593821028f95011c1a2035810a01c8026011883a1de884200d876e2c68d3e05685168b190fe1e987ae38da8a64bc835e0d585d63e3823e09c842631a8dae11b849e12086a27d69eca7bb9f4215d806e70844837c19ed27ad9efe15d806e703446f6249385109d0fe3388426624a4f1109cd3e10986a264da4f1109d90293c42736b79b0e1a89b2506cc0464cf41a300d80720098d3e37580d6011876e2c6815a4eb84b62f38eae4e485d6118922e06886b61a79f09068dd521a89d3d035c036011883a0c98bd204280261db8b1a0569ee2068939693b8e5e0358eed068c04600d912e20e410b00d876e011802601c815a3348e3a38d803634fa2c6375835e1b6847617f4073009804620e80361db8b1a05687b21e8a40601c8cd2a878e3a12f802e12081a2042a3aa8b1884200d8d3e4d899464a681b1042c10a1e641b300d8d3e09c93c1068c04620e87a206c81a109cc85ea7086b61299ad906cc0361db815a01c8cd2049879901cc04620e80361e8a406056876ea148b1a145912a01c960e3028c1a3088e32338835645c8d7293c8ca66a24073011883a1e8851634f802600d804620e87a24d887b2373a406056876e8ea83ca180842654185be7559e0a1ad9f65009c04620e803600987a2901a2c601c41a306c8f8d01cc02601c823e011883a1e8a3aa3e34073011883a00987a200da4068ea88421de90ae056904a15b8562033876e44a8072a3c9632a238f4e6e48896541945101cc04620e80261e88036210877a42b815a412856e15880ce1db8b1a33481f609c84be2a0846e068806e2279ddd009c046210856215b815a41290ae20e877a00d876e00986f6334835e38e8e3644aa2c601c92360a5a45203381f609c811e11bdcb23679ca909cdfc63679fbd07de0e6367a0d9047c06e7d79ba683c85961c340cf80b9c6a806806e7e2407300d804a4e64027011884215b90ae00d8d3e00980ce08f804620e91363e340270118842158856e056904a42b883a1de80362c680728b191360098e36a29811e3a0407300d8d3e1fd933a0688072765806e41b9dc2199a06101cc0362048d3d01bc06e0519d962688071068c14600d8d3e840a0ea7798aa276540cf4ce82624cd4047011803609c80ce2c694720688e369118e9e3a08f0e8e18b4207da4f109cc0ce01180361db815a20b926a3348e36052c14a44a40cf056804600d876e033882e47b926a19d8735033c46e581815a011904a98380361db92f616280ce15b9472148827215a857f1508b3915ac03634fa0ce81686a676e42732c68036056835650895ae87da55a2ce9b9209c946d11bc15a01180361db846e15a86f63788cd115ac036011846e4bd815a1db858a033856e34f9336221804600d876e2c68e369118e8215fa385033d0ae00d8d3e05680cd11bd0ae00d8d3e056882e1e887a6033c67611b404700d8d3e033882e15a86da10b858e1e98636011458f34f80ce20b86da10b856a00d876e05693ce7a2a3aa0f2858e180d4f6530886a516458f0fa8602033882e34f86da10b856a00d815a4f3a3aa7a298f263b98e61db93962c687ea55b957e5558aee0b58e2e74d83560d795ae16384823d29e0a397871e1c98ae61ae88f646190c1180c0ce00d8eaaa1c456b033803615a95c24ea8e36903a64915ac0ce20b8eaa00d815a34f912a052861290187a21e986362e5896e1d240cf00d876e15a80ce5818e9e220a20a66e40cf06880cd15ac0ce15a81a3068912915ac76e581856a2209816173c02251486dd15fc88287c942915ac0363a78f0e2d0a4462c68e363a094721db8d3e056857e173856a4db45cf00d8e9e3c38b422c68e363a0876e14894720d58ae693c9606173a44515fe446581aa5a1db857e77a45cf86baa2515fc37a220456b19f85ce302a4f287340cf00d876e4e58d3e056947215a80ce0c98dd6163867e3028c2238c86021e140cf15f856a00d852251c876e4e58b1a0568356163a1f60f3865e37880ce3a08cde195456b1db856a2209605197c3560f3821a190465700d9472180e4f233845ff00d8d3e217a9c21a89b61163cb1a00d815a3008c1693b878515fc03614894721db93962c68d3e15f8dd60d5835e1b6858e88880361db93962c6a45274c83ce38d856915fc03651c876e4e5815a19f8c0a3068c2238c87864a48942338456b00d876e2228b3a34f815a4dc931e4d8454353f80224b2974221496e1148cb4e4df41a306890a9145e2c6140c5023d896065d1a4065b9973a20e81fa2008b81140d6061408f72145957a00894f1145cf722d745033d8a406581883a5818f629018989131d69a3dc9691130cf822e040773609ffa152807512edffe14e9c8d115cc064c3443714d851e756442b1409b3d0fedd621409d790fddff68258d9282943d30c28a7611540d3034a7490dcc6e29f743634c1836d0bdc2f69cf43133ad92450bdcf5a150852e7ff40831229f5100dc03620e80824b140cb) (ReplayFast.packedGroup 6 0x67c00212ea0a9040c0ca60840d7000814a07e8502383819e035888251683ee1db93fd035ce0e052850221f877600081fa052850238384b23d88e9e9108df63818ff6040819e52e94ca21fa74e4b2864e2c68a3242da7520d7862a39b946e0de80d5067c0220fa955a1fc954d065c00207e89762e083ea2e0802255d8f7255e417f1a28c2213c415b0008bb629e40836e680827a6406f41a9ee100dc07e05783dd009c28654240030008c2600d815a00993a201b416b2f48bce223411f16c8465046c1760d4406f05680021dd40472b38cae3f140270008226009811a00894f600d806e0119be253c8e8a2e2863a000837e2bf87ea53b816a5378baa289811e5368dde8b6a27505ac94a84d959d047c026046802200d815a01b80466f894f253d80020df8afe2c2a2fe9598332527811e5308e2e2198315047cbd221c9ce9011c026046802201b8b0a2f48002056883a3e48e0a2eb8332052935a38f8045046c15a1fa94ea03ac0ea5ce406f052815a1fa802625f800201b92c64d6406f00d8002056830a04680261fa897e01b80ce761411b00082ce34f410b7779de23609dd1033d45251b40cb105879e53c40bb3068c0a3fc93f902ace3e9df4073141893501bc0024b18002309883620e800200d815a4e8814a06740470008036056830a2908b0a9838e0a3a0809e291402730980031db806e00080262c6803634f815a9d386ea98487b21e8801e0c8a4069c08072382804620b80aa87192ce180994610b8eca0b5885902acd3e1d2947a0b192ba265844e1804073009815a000a612007a7029d383221ec86ea2c68072210929a0db40733e3806f00082b20094047056a74e984882e1ec950a0768749000c02601180022c6815a19c871202a836d011c00219080ba01c80020098e5600d858601b80ca0ec80ce3be80460c9810a5528f51042c03634f814a44a900a4de40cf000807202e85860ec8839032c0ba01c858600083b2042406f02e807216180020098e6e1db835e01b80ca46e80ce042c6de01140cf1e989a9032cb1a00d815a175882e47a40bb02e80023e340bb01c8576000802639b8e561db8b1a00d815a2f480ca20b85d602e40cb1db815a1fa80ca052897e06540cb01c8576000802639b8e561db8b1a20ea44658d80bb50a86de2f4815a12c8d3e46e93d201f90628ac93caa6e98a20e185da0134073000950a01c83c21d2407300084b201c835e3e393e2418a9b901cc07200988423be8f0a0008b1a3e38bd20c9a11a0d84073210800254280265078eba327854614b87f901bcbd22f296724ee4003032877a2c6815a12c807242d800208f802639b876e04280ba42b904a31d8452aafaa9e158801611c811a4eb8892206816a01b80ce14a8c961659505033c03603385a20479f45033db3616684aa7cc406f224803603385a228389b6118806e7b7416b224803605a817e0339f727da871e283417f12584926ce411b009aa9eaaf90ae3958036046416b6c19ec212a9eb1046e8a60a5a76a08e40bb2c684b201c90b6000876e00d8d3e02e88928b1a78a21b876e2c6815a12c807242d80ba224802600093ae210810a39b803634f988e9e285fa175950646e885e1568a8a16f811902ec07204280ba2c6a46d02ec00221080ca05680364f380721ea82b612c90561db8b1aa98802604290b639b93ae02e8d3e3ab9392118811a19e9d0e6f69dfa366839e53b411b6d8869e75284a66b3410b0328b1a05684b201c90b60008026395876e00d8672046810e0d690020ad85de2109056136874a09e817e5ab8b622d58b6e26387e63408f5222440cb000883901cc0020d780261c4823e39b8e561db8b1a00d815a20e88421de8072a9893ce90387a64eb93d215d80ba3ab939211880ca23a810a77e40cb34f84322a280ca292810b3669921032df4a7069d96051806e41d9f3e3f2a25685140bb00d86c62179b2a1299f5501cc84220e83560d780261c48e6e1db8b1a01c876e00988924eb88420d7871239b8b1a00d815a052912a269a5da175886e0f293d221795060fa855a2a2957e55585ca139407308f834600d815a1fa9a46324814a35d897e37f9eaa7d89baa83f99be02e40030098efa3828e6e1db8b1a0568036000912a032882e052924e04295ae522807218d8472ab8a59647793d20a989ba653410b05284b242d803634f889218da78a4de861265140cb0098b1a12c810a1c480c9042c0261db80022218e6e00d810a0d7804605286de150a5d9042cb1a12c80cb42d8045000c02637d8e063828e6e395876e3778b1a12c8d3e2f3a4465819072a96800222090b60ae87120d786de032810a532816a19392c905ac0366d89e621b09e5a7958d9a5cb410b34f96c2592910611880d5032c0220de80ca035db6277b40033be8f0a05684b21ea87a620b924e18d874a96880022de8d02846832a0c8908e34140031d28d3e000aae20b1869e05a407300d814a18d84cd011c02620d84e9009c0d64eb8026035876e0b44027)))) (q (q (q (ReplayFast.packedGroup 6 0x4f814281f82fe160806267d99fa1e289fa06189d2944414300088460509b7a00da526943414309987dd01ec0fe0009e6e01880b604f8142822807a0bf85827fd99f667e923a46586d69d2838a8b3994e35193121119f1e44e9b7a09982b9061c16e0f187c21af414327380964c440b70009cf606180b66de9e6e05081a600081867fd8062a6c41a70009ff6094849e16e814e40b909e187414f000918e10f81ae82540b7000814201f818616081667fd9cf679b80620539f1e02d848606d904640b81a610f8f9a82241a70008186018853d053c00205081867fd9cf679b8d42018814e82583f612881a9061c0020509cf679b99f667e81a66de81ca1579fa285a906e3e28186078c2da7c7418700099f667ea666123818682541cb0189509069c0020509cf679b806254280021579fa285a906e40c918e82581a610f81af810a089069c0021579fa285a906e40c918e825805e06b844231781a506bc0021229f1e67d99fa102874280f86a2069ce6e82a4143000811304f80ff018864102cc91e1e54063000827a6de80b273d80ae06981ca825820a722811279b806a050823e018918e078902a40e83aa3f48fca3ec95c606b80fe9af958624889260f882063549145018c63601841a700081ca825811279b80621298239044c00267d99fa044830606941130008236769a0969d480020a7828602c9cf609e9b7a02b81120829c8a050823e31ea9d6822892697f8faa3f482062fa83ba3d1a07d0a1c9da0a1829f00081a6000a0a6044806202c9cf657e9fa217495850a1c00208d9da636ba75109ec292018423700081120829c8a0e7946d069df1e000811201880b273d86365618556464411300080620448239047cc6e9d4411300080b273d820a722814201880ae01581128258c6e0479fa215595fa19191ca49a862e7c7a0a6822801a026840e323889a76984fa1b3a0aa80f8c5a0a78dc68998e2233990baab784f1047c002044a09631b820a722805602c9cf602b814208f811e7c785c29d49da60698a5239ba0aa296a08a412a43a1b3899680f829e47284120b141a70008112825823639b80020479f1e31ba752769827a412a08a02c9cf6170961e0829c8a01580ae050823e82a8c5a0a182be0698fc28608e7e85f88ba2a094a50a1c002226841202c9cf60829c8a0508f7e388911641d88ba85a891e8e1a0a509ec00202c9cf6170820a72286ce80f92fe0a7841201580ae0508f7e3ee839e2f7423700081128258c6e9d49da6104820a722805602c9cf602b8142472926a13ea08a1a386ce82a889a80f829e3df8fe244582e203ca239047c00231b99f667e8235044c0020829c8a01580b273d8142018849a7c795fa7e8811e09e828680f8112412961e822889a31189260ac88ba4459066489865213242b3000904a822889a01880b273d95fa7e8811e58799fa67da2620a1a03e104820a722805602b814208f8a520ac9da60d98c629d442b30a782d6aa04113000806202c9cf657e9fa209e828680f811e104820a722805602b814208f86fa1bf9da682a829e044a08a0ac8a5290e89960b1c1ae3f08fba3e190662fe42b3000a03e769829e02c9cf67e8811e104820a722805602b81420e7834a4a982dd044ca5a04442871b393b109ec00247284fa4a5a08a82a9da629681120a7a03e1b38551082c28e018411f00085d217085ca8299f1ea96a07d018c00202c9cf67fd806282985ba04783f6593411f00080b273d9ff6018a0a616e811e59341cb0008e762fa411f0008d9639da0ad018c00267d99fa09e9f1e0728306000a09600081ca09e9f1e0a1851a0a280027fd81ca09e9f1e0a19fa26de80b2018851a0248f9e73d8d762fa8f4681f8ffa047406300084aa02c9cf602b8152167823e2768a22287820a8658fd68228fae0188c3d0a1ccb28448c869b3a769072c00209e9f1e160813e474816615e84f607288be7fd8f9e02c9cf601b811e0aca07d09ec0027fd80b273d827a0a182c679b813e0748bda017807a6dea5de82242c7000828609e80b273d9ff60b19b7a0a5849281085668229fa2018a9ca3eaaa6e247a3850b1c72209e4287000827a0a19b7a4858582474813d0a1c00209e80b2039829648391d2160427b00080b273d9ff616aa096356823e09e8496146858286c909a18780020a29b7a7fda096125823e17a828509ec002825827a6de828a0009ff602c9cf6356904e3f685aa02d823e72281422fc820227683ba81f8d760accf462fa427b00080e67fd80b20a5800205980b273d8d5a86c909a12585aa08f861e17aa08a076c9ce07640b3000823e0a09ff609f82766de851a0ac827a6fa87da3fa91fa281a112320a09681f9f1e12a80b2169846909ec00209f9b7a09d9c8a015828204f9ff608f99f667ea0a644a83f631b83067c7827a0aec49202c85ae41042b30008be90a1d1ca822427b0d2a752769427300084aa127a0964839e6d08ec2926de41db02581e906cc00212484aa068df1e580a095) (ReplayFast.packedGroup 6 0x77941fb7ab82c61ac9d35065d4de0089709052c4fa04f40d706580d62ec8f621428149035c14a13180d6065814a53a970a5ce8f6207e971e0e6a9e65b887f214b96910e6c50221194ea55c8376592a4020c7a20230940d705284c6052839a140884653b94de527853a35081963d894e2035945a07fa77245a8c26425876e530a24251b439b0fa81963d8852e008814a0e6954d14ec1960528e9e3d8a441144d2ea53744c712c81963d884c391184af3588d6610c4197065a2c50e6c39a13a84c10e6c4c21318f6244a84b214088460e694de12b8c26516876e4eb82e29118e0637d8ff6527852a53881fe19b44af3d884c2035c50221e80d60b8439b140884638d81fa3d887f200883a20e983ea0e68c263e395661798b1a4eb953a118860612b872a43590de84f905a93a8dde1ab8cf512bca3e1a4869a93a916e45e905a45384ae3328d9a5588b22288a8c255a44c74958511130c1fa14e868e3d884c2a79957a0fa8b81130c10207e419707e81961dc84c6130973e20394e9130c196130877213181fa14ec80e2e041970658f6264744c7131969506dc9a2152853a0c1419f72b9c6614d819d068c55206881b60b141a30689589154c006068a02d150c5420094547472929613e8031150c20236082d102ec542151400300080b901cc00201c40770008075151c002494454300091c114fc002506452f0009b190bdc0020bd45230008f9d014c002014451f000903d146c0022f945170008cf9037c002037450b000a6f9141c00224a44f300093ed13ac0023da44cf00085ed132c00246844bf00093f512ec00241444b700092d100cc00200c433b0008339127c0024c844970008c49117c0021174487000a44d120c0024fe432f000832d11bc0023d9446b0008dd1119c0022cd4457000878d114c00214f444f000931507ec00207e400700080050b0c0020b041bb00081b9111c0028e344430008bb910fc0025bc4437000980910cc002421442f000930910ac002146442700091d5105c002a5244130009a29103c0024b6440b000aa010fec002a7343f700089590f8c002a4843df000a56d0f2c00284c413f000813d0f1c0029d543c3000a65d0eec00257843b300098b50eac002459436b000a55d0d9c00274a436300099f10d5c00267b43530009f190ccc0023c543170009c810c1c0027fb42ff0008f1d0b8c0023c442df0008f190b6c0027fe42d7000a0990b4c00282c42c70009e790afc00217142bb00099810acc00276b429f0009a110a1c0026dd427b0009ff109cc00282742530009ffd092c0027b542430009aa508ec0027bd42370009c51082c0026d0420700087d1080c00282841ef0009f29078c00280041cb14c853a00941b714b802506bc00206b8026757850a75b41b306c842a6d341b314785366cb41af10d83f906acd2600941a71159319068c5362ef4187738851e73541530008ff2459414f5be80225364147008971d050c00216040bf000858218d80bd04dc0fe3e3412f592802252741130088d3a53940ff376934d034c1d208940c752e80225a440bf00085c6074864216040b70008e6e39d8f1101ec0028749e79018c87a319405b5d68f8d009c0260189235009c00203f9ff601e800203f9ff6009a0a602d8a0601640b700080b602f878a73d40bf00080fe0959ff502dc00203f9ff6009a0a6722851a09291ce73d407b0999b79016c25673d402700980624e9946d009c002018805a02f950a02d9cf601e85567e885d20099c8a09193c502fc002016807a07280be1559fa102fc00201e805a02d9cf602f81ca6de9c8a015824202b806205485d285aa76e41b90762768fae3f28fda2f7a8ce080899628b891e0f880f902fc06202f405b00080b673d807a0189ff604480d26de80ae09484aa09c928682585664b98c6e9d49fa21b39da6104815285aa03e01680c5034c00201e9ff6018812e2ff81367c78496034412f000836a018807a0448092a8a9ff667d99fa04ba096125944e7c7412f000806201e811202499f667e8631044c00202d9cf67fd9c8a09285ba01893c502dc00202d9b7a03f81b27fd40c73f9906d02fd50a15c40b7000807a106806202f808604b80b605780360099ff603180d325aa095031c00201880869c9832202f812e2c599f667e84967c78be2956a52622889025004027009857102dc002722806201e80869c980be04b8b1667d99fa25a894682580b67fd84967c788a260440b7000807a01899f667e950a1559fa205180b685580c660440b7000807a018950a1559fa202f808604b8956822891e7c79112938a98a41ba0aa3159da501ec00279b80b601e80d26de80be044800267d99fa357a09612381e1034c002129848a068407b00080fe04f85827fd8f9e02d806267d99fa01e9f1e034814200d9b7a0998da1050cdea27e80d294981ee061a2b2274a10901ec00201e80fe04f80b60539b7a050a50d053c00203f813e7fd9e6e9f2a252053414300080fe01e80b63e79ff6)) (q (ReplayFast.packedGroup 6 0xb182b10d5c2660939ce50d4c23e3e342db2c5814d076cc72a2d417f12886d9039d06a01b9549016c14204f805a4a384c9016c13e016814205981d9016c17e59880d60688e7603980360b5832e0168579062c38a3e3405b00d85e2146814204f854e94b83522708a26274818a01682d90d4c14204f816607991de07a827630c9ee230943130b5892602d832d05fc17e0c4814204f816647781e609d8e0e1c587be94c93bd0c4c14204f816634c8e0e12042f30fa81f505fc14204f816634c8e0e12091de4ae87161da817d0b6c0d60b642d70f085360b542db3de81a10b5c3c21499e8d0b0d71e0fa94e10aec3ea5b0429749b814d02ec0ba150403718d8035090c166090425b3de8005064c9720534037064803600142430c48d323de4193090802644a8d26064866a05284825cf80263498f8253c4193009819244a8d2a0968a2a2ba815e0869331096d12a04f845e0098d2a0648a260969706151813d096c02634a8d260648a260908b06386aaba5c44243009842a090895244a825a47e815d090c13e865a1922ea9276064814a8e28c26029c146029423744a86121b6420b2ec8d320bf419348d8192099823648d41930828242185819253b426b3a782fd096c58a0b68d9e0b542370968235092c6fe16d41bb6168f79057c296333923504dc326161403739d86da0ae9236450861a00981ba01f822605783fe0f9957204d832609281161618036949864209e8fea36082d9092c2ba48d80261b6914206e822605783e60ff826a55c415f00986da0ae923645081ba1868f62092945a53a815e09ac1464b08f7a158a9b9057c3264ac807e0398182045858607c815e961826a3f791b229c94e60bca2a9092c2ba4ed41bb48d861a19081ba09e8d82092a6460b642bb009912a39d828a1b6828e0ae824a0a1835209e424b367820a12682490aec0260ae86da0a28e7a39682760b080921488362124847d0aec35636782b911fc6da11f874e3fe8c2511fc77611f966225c9d320538cb233282d63628279124c092472904a00281be1da8c2611f8ca90d8c0260a283621db8d9e332814e0a38b1a0b0820a0248772126a90611f82490d8cb1a0a1876e39685961dc80920d88356385845a15c8c0209e9d320d4c4920d445970a382c1163cb16309458b3628d8209e458788d9121160c6ae2fd457b249814d15dcb1aa668ae515bc902053456b8b38f8d153d1ba1b6441f2c4a9950cdc41e9d0833667f400b290800a86443b71db80f507dd3be1b6945a3e38c260a881f615383b66fb454f4c982a244a8d2e1b6854e1818919153c6da3e395722e88f62a17814e288956a54e83c71818d523108c9a15343b73dd83b60f196760ed856a21a8866246456b38b82a20f18ba21c6912a3d883b615a897a3528f3697c834d15ac3c60ed856a55a83ea5c7456b38b82a20f18ba244a8f620ed8a22053856a55c8afa8b98d4e246456b3d88b2a54e43c71c6912a3dd83b60a894ea53d860238b83c63d8a58a9a88a8e053a426142ca2253843b71db92ca1b687720ed8f6244a8f76101850aa9f856339a8445142e97e1bc812d101d4f600897410edc76e0c983b60a88b1a0d1823e07d84064098fbe142812603580ce0de8c927bc9b2a0a386360a09c262f79cd1142d4ea1db92ca053814653d80d653ba6a20f1d1a68b887390a8c5125c241f735580061fc85625b881f68b39a468eaa97e04b971e21181f21b6837a19b91f507dc56215a850a35580061fc85625b88eaa20183a60e889962c6a9f254c89963aaa9f20f184b247d80d66939dc26949ca256ba30a0a390560b782e212f8a3a80682a238189ee93b81f515ac76e288971e0d3d1f654e8d520d3456335580061fc83a21428ba200883ea5568eaa03585622bb8a7246aa13e2988dde0b84563a7c956d14ec126053450b35593262038005125cb3a222849513fcb462db82dd13acfce0cc414704b81461589126035814e1b68cca13a93760dea6c607b8e760d444eb44986da332800639d850a0a1414705384ea234856213f88021de897603591262bea60646c921246ba32e2e286da033a85e212853e3488d420518196287a43e36888f614e456313a912613f877a158821a368860a15a897604084021dc837d15ac14e08686da4498cca190800639d8279158c1f2035912605381463549176455920621286dd13acf763a784b291084ea12b8a29156c12e3a78cba1b68e460de86067bc44ff13f855a53280225b8455b8ee88d1051c14653844ff15696e213f855a158a3ae053837e5ce812e5d681f2086971e45d915e8cb930257045635b8855b00894ca05380d621e8da644985ce2e28d4220786dd13fc87a13f455300894c908ec64e08e453f354884a20792062c7915661b414f5be814e440453b332a811142c6de03c837e0c986de00191262c6876e3328e760de8c920d445036d58209021c07e021813d131c2ba2f4a7420de82490acc2b21ad853d0b1c2c607e439b745853674b42c71ab86aa) (ReplayFast.packedGroup 6 0x48d80f63e3856a1dc8339041c12605692360298e9e041813a32e83e655c413b3dd81270568f8e05689da0298bd20cf8022449a2ce35489760498e4a051887e896a1be0f68b6a2c4813a08b415b05681070088105056d12a35480d627680a6041a2ce5b8815a0d889763ed81265c28a26051415b0298106ab5814b1de876a0ce41270358d763de82d1041cc2e02940ff8b396e1036c0da11e40a744a814a00880d602980fe101a106497a31a570aa66139837e07ca8a903fc0fe48d860a05281462c48e360088bd20de8642131810625d975a0fea3066049e4263e90a62b941070358f7615640ff05281462c4802202980fe0c9a3ae049877232496e2a43837a03187f208e40ff029814a060814600894360c680fe49595c26058a260d880225c78d52035819642f8fb636c96e248184264349156192a1662a7817103fc14a0608146289814a00894365ca82ca5c78d520518b122f480fe58d84729d0a5ca61f40ff05280fe008971e35481960de9436041972a0b281462c48e36035815a5b88fb60d88f7675587021dd415b8ee90be2ed99260f74107605971e0518bd20358cbe417992a06281060e2a3ba21e83fa07c8bb607a81de056418b0358e7607b80b625d41832888145052c1820fa818a0298182218831e0dd814a4d3970a900971e0668f76130419b06290be0d88c261dc96922038025062c1820fa8f8e0d3a345061cbb209a418307d95720358f8e1b686062878a2655a853e053414b029814a55f81f60359572841926646d83fe48d8b8e89d8163289814d052c0d602983760c78862052a656841926640883ea3e383be07fa345052e656035a106353926245892120fa932e3e3a7725c780d628882c605340a74b282ba55540930288c7a90ea5aa092904901dcff20bf4073329912900dc39e1aa980500cc63600d809204f803231e927d00cc636024813e00d808600c807219a82fe31d862d01cc03618d809204f927e18d809210a803204f8c760bf8d3201d803601c923605286da143860e0d180a606683c2717414b18d809200d91ee04f40a70678252152a029024c03618d808601c8452070803210b863600d807207982fe0f28242024876e1258326058409301c822500dc0363aa809201c863600c851a05083b20298d120628b79029c09218d81420ec851a00d80323aa839100dc09218d803601687ed024c0a6024841a01c863600c814a06082fe0898ea619a82fa0c98b1a31ea19224e907eab2418301c8f8d029c18600c809218d842a029816e34c82fe06080721058e0e49da431061c03210b40a7024807248d86363334093029863600d81b201c923609980a618d803606c809201c923609391f2061418301c8182164818201c923618d8032035814a097833205b8d31060c63606080d61104183024852e12d40a7164807318d8072029818205080924aa828a00d81b61fb86fa06841b718d814214880323aa83ca06d84b9068c63601c81820a281ca32f8036070814202480a60d092aa13c852200c87ee59892d63bca7e690e912a068a52e16193bd068c1a205341cb05081ca00d41c306086360358465060c0320608071029ca2618d81c201680a64ef41cb48390f1070c0720a2807200d863607381c2072820a48a84ca28989ce0c4814d072c07218d803205082e60f287ee0a2803501cc63610a81ca01c427f3329129072c03233f81c909de0f26e9892683942375518d5255a41eb2b29a6d079ce0e49341830598d3206041cb13e82fd06dc6e648a41af44a81a333286d9060c2de39a82fd039c41a10880bd01dc31601d81ca0c140770c581ca152a01500cc1a2060803201cc63604f403318d8bae2ec81a207281820358b4e3b180720798efe0219216066912a09f818210aa43a106846e06b81b601d932e5c180e6a6ea5ce00c41af90e81ae00941e7068818203580723bf8bae2eca43a3b1803614c854a06be02a06b83727f6869a0e986fa52e41af14c854a80aa01675e83ae1aca71252e86ce7f641a308d81a22ec81e62eb8b4e188828a09da9ba4be837e00d8bb20e88efe07aa3c206c834a06b41eb00d84ca0bd805a0d280c61ab8399068cbb208d80d607a862206841eb2ec8236079828a08d81ea0538bb22eb86220b581420a8912a1b6920e28242d71888036917814e8f084ca0b5892639d832d07acbb208d8bae0bc845e11f84920598c2647781ea30c809639da52d124c14290e858e3099296483a76111fc816079445f08d82f22ec83a303581a3068a3c211941a303581a10bccbb2188423708d950a0358bae2ec8b7e44a82f253994de53a8a7234a91aa45289b2569897a142814d0bcc236117912a2eb8bb211f82a20e88c5244682f2053a7ba2ec82a217c80d62df897a60c914a4828db2354964911fcbb20bc8ae9117c29200d42f32ec82f108dcbb244a82367178aea34a85110bcc0220bc43177159c9e14d83150f0c6ce1be9c4e2fb9bc10d8d32653c42c721286d90acc65a00d41fb03581fa))) (q (q (ReplayFast.packedGroup 6 0x28076273828e055814230184f501dc09e02c80d6002813e0af85f20a4842213d86da44a8c063058cca079800e01d8a4229983620ba80da01480820cbc9763b68edea1742eb99b89a50b9c12e3538151083ce1a0b941d334882a1028dca67a4802274140930d5863d002d04a1dc800a1b6831a0a880920d88c7a028815603d815f44a812e0f1819e06c40c712f82f5002c77230980c6155830e07480a2106800a41a8386083a839002c30e0ba841a028815e59880a231e800a106a7524d0841ea78804e2b981e604942eb0288aba31e8332058415f00a82e904cc7121b9a2b1031c772309830e07480c659880a231e800a106841e0cb8132083906a0d0413305781320584343002966207480a231e841e0d0841a0ba93450d0c5da085815d0cbcc260748ae238d8e3e10a8de28b587520858d7d0c3c77203d427b807827a3b6a021031c34215580c61b384bd031c32e0bb830e598800a8f480c50d0c32e0bb80c607184da10a40c731e80a2031841a013832a20c8332045433b272a7a10ccc332079432f03d830e59880a231e800a05889ca26f81e62de838a0cb8c250cce8d69d4a3010cbc6fe8e2430f0c38c7a3aa8eb602881460708f7a2dd8b4a1068962aaa430f31e80a213481e50c2c5026d3402300898050bfc02214a40cf00880cd0b4c0222444253008886d089c0222f7420b00894b5081c02243941ff008a75d06cc02253841ab00894c1069c02253941a300893fd054c02253d412f008949d034c02251640bf08185f61e0877e7e540330d8822606a40130d783d1000c03200480be00085660944003034800202f8e0a381830a39a83aa0548b662d68e3a04ba16e07d810504bc90e85b40d300080be00c816207480b2034400302f800200894ba0358e6a0f840c70b68b0e07940bf00480be08281a6412848502fc02200082e252e80c605886da44a861a04b80be32f81b203f84822d68b6612c8bb200c83f604f844e0c281d631f830e1db807688893d104bc02203182e206c80fe52e8482004800200c855e15584860fd81a20658e5a07f40c71b684822d68b660b88186004800200c827e44a80c607482b2121904a04f829239e8e768988d7601c99bd031c0221b694ba03b861a02f85560fd851e0d782d102fce7609c40130088bb202f80c604b8932004800200ca8f24129bde074857252e86da09f82720a1c61a44a427309ea0221a69fd5094d04a034ce6a037401302f80022ec80d2082843e2dc801107fc30eab240d30bd81ca05880020318186120812e3a980222ec80be24c912a00c86da116904a1868c026f78d6a15c8dfe1039f81031ce6a02f8bb20b884fe004c9329c0400300080c607fa11e0ab83aa3a98bb2115801212c80d238f8432041aac9034c01205882da03d4013004800200c84b20348b663aa8ea63a782529d3a11e0ab827203781d207d8e4e3f342730348eaa000a11e0078c7238281e5034c3aa031ce6a000401300080323998e0a3818b1a07fa11e00781e603480dd000c2e239e84b2000820a19f80120ed8161004cbb2145a2fe12c800208286860ab801e19f8012111803209c80c6079848607d81d109cc01e00b82e239d802252e803209c8c7a1b68486074823e03b827e0a19b9a1ac9ad509cc02252e81ae048c36609c9dce1aa9e99045c122045804d08ee2ce0bd412f2d18b6e0bf4023008812e08e431f300910d08ae27208a431b592802253a431759284625b0413317681310c4c2aa0d786d2520420708182f50c1c19a2b941b306ca60d0bec92606442f75b895e615495590bcc21a16142eb08385850b9cc7207942bb0b682ba0db42df176812908fc23e0ba418f08f818d07dc23e07d412b08f81290b5c23e28c422b08f82290b4c23e58a42cb08f864108cc23e08c42c708f9509058c16248d419f06792350aec53a48d41d307492350acca1e48d42830a092350a3c28e48d42930a492350a2c28a48d42170859235086c21a48d420f083923506fc1be48d410f0439235084c21248d416b05a857509bc35e245426b181853d018c38a01842672d08505097c0d611a41530398151094cdca33c424f108940d092cc2a261411b1f28119069c1a6159424305a885508ec02254e422f00c82b1089c032196420b00c89f107fc03249c41f72478a3507ac91e23841e724788ed073c91e239414f233814d072ca1a05341c3254814d06dc95605341b3230814d068c8c6053419f288814d066c946053419724e814d062c8ca0534183336814d05cccde053415b250814d052c96a0534147253814d04ec9660534117045814d048c1220534127242814d041c90605340ff2c4814d03acbce29540c70398981029c85e27984a63ac4023029876e30980a6049aad602980ea313802203180fd03ac106008971e029821a582814a5b840c700880c61fc80e9049c106008971e02981261da8e3e0cf833a051887e10e8f5e2c4917228181e9049c3620358022582876a28180c621d826d041c0a60568106) (ReplayFast.packedGroup 6 0x743805608980ae0d2829900fc0d60298e6a44a876e1dc83220c98d5655183f61a098ae66f823635482c1008c01600681b6070800a1b680d60298e6a002801a05181b606581c21b68016153828e0a0803e02080420488052317802100fd8c600f402312288fe0089aa9014ddfa7339c1a3178021010c01a06d86da00280160708082007854e0a0828e01480d6029819e058a4f630e8dae66f80723dd83623b6867a1ab80a1007c01600681b6070800a1b6854e0a0828e01480d6029912a06581462948a42053801e00f8e6a0208c5e1ab8d5601b86d26d88dc60108ec637c922240d8582017806a6aa404301486ae317804101bc00a00681c206d86da00580520518196153828e0a08a4244a814e007803e03580a639a80821ab8c5e062a2fe96a80430d88eda028403f5dc9cc66fd9dfa6bc80ae01582263f08fae03e834630982fe38f92ed007ca521b6977201480d60298cc639a8e5a189801e309833e1dd868e00d82fe6b79e066f69cbe015822602b8fc23eb921e03e8dee0d28dbe3719d0e9cb9ded00dc4a612388fe0089a99007ca4298695f21dc84b285b804e355a2fe29f80ca13696ad005c01a0058a420678196051802e2f48bce43e8072094a66a68b40170068162005a4f6300847a11d95ae1d9a5c9005c016006816207081b6051800a00f86da033801e3558ba600d403f00681620a0804200dc4720c78475005c01a058800a31ca14600f88f200580360a08472010c7561d382ba1d6403f006816285181c206d800a3e483621b6912a0358e6a074965d00dc09604f402f228a74100aca4a19e401f59c868e4eca262147827212998a1006c01a002801e00a81420af828e273a67100ac01e00280960af401f0078042002802a022802e00d89ca26f844e23688d644a86da0b28cca0ac93be355803e07e8e76048403f00080d601d8dcaa2d8e6ea1998ae0ba83e21f081b900dc02e44a804200286da33280361c281ea31c81224ef8d5500dc18e002804200a809604f82829a7802e44a801e10880d63e488de0d8803e01b82523de825a8329dba7a29c9a7408d1e00d406f2c28a422f28da63fd8d6637e800e087403f1ef803d00bc00a00b806e0a0821a113a69d01bc01e8b3838a2f480420029ee20f5a9ba2b287be1f1803e0ce81ea31c87161dd403f0978d56386871500bc00a06382ca113402b00784220068042002802a013802e01b821608881f500bc422006800a010801e00a804e309832a2c6836e0d4810d00ac02e0e3802a00f82ae3098b1a0db809e08f828a04f403f0ad8c2500ac24e1efa2b1007c01a010800a00a801e29384f635e8c06343815607989ca113a9e23e481020278006096803e06e838203a409f007802e08f829100fd5f2309402b00a808a005801a01080d6002803d01dc002389403f44a86da13d8cca3018c16308800e11e80a600f8e6a35584d61c5402b01d875e00a407700280420068422013839641a954a06b803a0858ffa13d8de23018c1605581e60038076a78803e355407710480063cc810100ec18e07d82229bf402b010800a01d8d5600a81ae027402b03581fa84783e1006c042035800a006803a44a802a06f813e0af828205e84da05d86da332809e00180b231aa2120798e6ea1040b372a9d0a774a0f27a786aa07f409f01d8d5600f8c6a8848e62a1081e501dd66208387161daa81e1f3868a2de8c0a272815500fce6a048402b002818e27382be05b803e006802a02780f5010c00a010844e0b28075027c1360d440770368076002809e01089ce0af84da05d84e211389be00f80b20ac82920388c6a079800e29080b60d881862f381de10ea38a39d80f1073c3ee03440f31b680b2133833203c837d061c0d63de893e0908b79038c6da17c809e27382be00a80da02c80e230081e607380020618d7601c99be1da91e9073ca421b6816e00f80d60ba8e3a0778db624f8f4210e8ffa8e28c25038d12a1b68cca03597da11e99be020805201c81860cb8361010c0da01d803e00a809e02c800a07381568848a422998c023018c0a063a69e06f8bca263821204f82be0a484da07786da11e80423a7a9d60818a1627a8ade0bc888d010c1be04f829203586da00a847a02982be1368ec20878f4201040db02789ca29b81cd01dc0e2063809e03881563048c020738a6688480b201d83ca0028a429a78bca036828201b821d036ca4204f828a036854d087d12a0d880d617c82921b68cca03680820148eda3b78c26a179f4a1db8315038c0b202780760f2836200289ce26f844e0af8422137821e0ac82920a0912a1b6806e332833299b8f7a3ad80e24009409038c09e0f28f7a38d836239d8e7a03883362da8265038c42201b80e230987c209b8d72369433344a86da33280b202780d600183ba9ca8c6a079800e41f8a42328a16e309421f0af842207d8bca0d4824e01b92e21f04077002809e01d818e27382be10884f635e8c0634381e629081f68e082a6a42804e087a6fd01dc09e)) (q (ReplayFast.packedGroup 6 0x2e780d600285f201a82ca0578011002c13e050816602380be898800900ec06a067402f1008319008c68e00080820698b0a3fba2f601d80c61cfa72d002c28a15340070168031000c0d600086fe39a8e6e00183621b680c2597400700180021bf8e561dc966239c800a01f82de0a2400b04f806e0a4400700086fe1da8e6a39b98ea00186da69998ea123a6c664f400769997b212986d9000ce6e39a8e72035803a00081da00b400300e802200180d639b8e6a0d88d56000806602184361b64003355836200880060358e6e39a800200280b602c86aa1a580120298036a1aa06d002c36217c8d4200481a60c68aee028400300e836200880060358e5639b8e6a0258d5608b8e6e39a800a036800206780120c681b204b80ba1b6400b43e84b23958e6a39c8a6a00283e20afa25e04680462b9409708b801617c99e22d28b7e0008f520c680ca02b86da025819d029de9e7aa86627a9403b39a80d6001802200ea4e23958e7235583e289786da0d885f2004831a2e7803601a9a7e0c1408700480367a986aa777403b93898ea0a7988a1aa8d55008c0d639b8e6a39c803a02180222938a42a5e802d021cbd24d59a6a6948ace0be97b5008ce7239a8e561c480d639ba2621b680a6008835e0c480821dd808630940070358e6e39a80060d880c280b9ea605fa0f1001c0d639b8e6a9388362030a02e6e9800683c40db09d80c300d8011000c002030801615b8295006c01a44a40cb0b99129000c00206340c300082d502fc00299c403300c912902ec3c644a40b702e912902cc10a44a40af00082d1028cc4244a409f1399129025c81e44a406ba179129018cb2a44a405f4229129015e77244a404b6e59129010d58e44a403f8fe912900ec0028514037348912900bcac25ec9a4e0be9a65007c76e068401300082a1003c1ce0c6400712a86d9000d12a00d86da01a800200e81f6001814a00b4007003803e03580361b6806a0a1800200e80422f3809e07d82da075809600481922b78ada2b099fe46ea8d60014013027803600e81f60b6800e00f80d61b6806a0a18002010836214889c227481d6071809626583521e2819a0458012007806229383823cf805d00ec00e00f80020d880361b6806a0a1809e0758bca07280ee332803a0129b4a6648b1a38d8055012c0d60128b1a38d823e17699aa6668e62102403b003803e1b68cca00d80ee00080d601a82860758f7a8099b5a0d4823e22d8039027c0f600d409700f8015017c77a01740931de8169018c0620bd408b1de857d021c7620bd40831de810101ee3ba0bd40770da82f501ce34a0bd404f0e282f5012c0d601c4003000830e00d400700b803600f800e03d8b1a44a861a0d8852207589d207180160c280061dc80ee3de843a0648bce2b58ac2049994e01382a60db402f00d803e00380f62c6912a1868362035852207589d2071807203b81ca05c815a06080760018f7a3e88ad6012802d001c0d6001a02e3b6a03501dc0d63988e5266b99aa32a822a02440736d68e620c2405f80981e28069e4a33180ca926404b1029999004c03e00385663b180d614881d6071803604e819a44a80f6186811629383220048f7a00bcbce78040130c88a4e078a02e66b8eda2b9a0369d991c638f8e3604c82ee22280bd003c03e003803644a801201282ca04f8c6e1128c761b68002332827a0d8401300381ca36b805e00380360048c06a3f82ca10a401300f8016004802e072805e00d8abe08c401300f8016037836244a800e3018c0203580361b6806e31b844a31d8d560148cca0728ab603f8e820648e360048d6a04280ba1aca0f901bc2ca04f406b0b28035017c03e00586ee00d80f6a6e8351014e72a080400f1b6803603d835201c80d600381ca0b6912a0b280ce01080521db835203d83268d2820a324805e7b68f4601a405f0de8351014c052a5998120de9ef1010cf7a01b400f00d80f60d483262f48072035912a0b280ce332800e3de99aa8098b1a010400f01d803603d83520c9803e005a34a44a8cca00d82ca0c9a48e1bb842aa6e84f60888c16017800ea05407707d803501cc03e00580de00b800200f80161218e0203986ee5989a820928c3619aaa962eca47a00d8e4207d81060b280f622982da32a835100bc02e3de406f01ca03101ac01a7ba405f0b2808608f4057176823d014c052739824671a405309882566ed404393b800d00fc0360b1803e010805a08b404300f81424a3813d00fc4ee00dd12a0ac81621b680d606c831a09a812d00bc486383800100ad1ca002402301e81ed007c0c20c98129006c12e35481b1005c6da00681c206d800a00791ba0b28015007c0160b2800a006814606581b60709672005912a186802e66498a21299781005c01a070819606d81460028162067912a1b68016153828e0a0801e008803693d8dae66f8d8200a403703586da029912a3968cc600d803e0ae40371b6977230980360cf98f62b940371b687760bf868e00d9ade6f69cbe) (ReplayFast.packedGroup 4 0x46d8e3e1898a720694017004800e035831a2e1a276469a2e28f9801606a401f0048b8625e8049003c00e034812e035801606a80621b64017002801d003c04e04b800a06880d6a6e823a07c92ca02786d9002c00e00480d60c68afe96291a68b8812e0c680d6017803e08e92c9001cec6000c0020d880d6001802e355801200d80260028e76001400b84086ae1ac9ea60479ddd001c00a00a800a001863600540070018015002c6da0028362004803603580020118022447877206981a2014831a100815d008cd56002836200480360098002008a0ee1a686b28199dc60aa809a9d48302302876e9cb40230008362035804600480360098032355800a09f803a0698a423fba2f60c6a7522cf8c0a0088556033812e898a02a02e9ee61a681b20bf9fda15b80a900ec27e355801200d8a52379a10269c9a76396803a6e8849a8989f5900eda7669c8d569749dda0b3835a0c1400b0d8801200d802600086da0028a5200b8d563799ea283b84a61aa9ba29749dd900bc772068802e00e405309f9b09011c0fe39e827e014403b0c6836203586da01181b21b680122e780360338039011c0120d880ba04b400b06980020d8801200d8b0a8bd8b3e0c68fee29086da))))) (q (q (ReplayFast.packedGroup 3 0x688f606c801625ea279006c0120c680d60028152456915648f91a629ca58a0698afe49581a20d887720208041005c01206c88f62b7831a03584b20f38b4e006a166680915604991a61618a7296281a62bfa6e2068400f9118001001c012034800a05484b2035831a00183624958f7691181a604b8a72469915601584ae06c400b003831a00781b2005800a03483f2067400b004800e0c6801e06c801615b8bca2e180d600084b200281a23c9832600881aa0228e2e94d8aee0698bae382a60e189818a127402300281a20c9812e003831a00781b2005856e2f280d600f9266) (ReplayFast.packedGroup 2 0x2003831a0358006002815238d807a3dd9256581842e14b82e22d08d5637780920b38111003c00600281522b680120038a120058e9e000401700281523d480020028f76054400f001801200281522b7890e12c83da0f38b4e2dd800e3588f4613a8001004c0122b7800a0548072)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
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
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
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
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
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
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z686:=zu 13 0 [15,5,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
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
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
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
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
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
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2641:=zu 51 0 [49,55,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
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
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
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
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  intro h16 h32 h78 h84 h87 h92 h96 h104 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33327 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 11 5 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u16 Z795 16),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1529,(zp false [6,18] [40] 1 0 (by decide)),Z1529,Z1529⟩,⟨bk113.1.1.1.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z165,(zb 29 3 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u118 118),Z165⟩,⟨Z1097,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,24] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.2.1.1,(zp false [6,30,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z321,(zb 54 5 (by decide)),Z321,Z321⟩,⟨Z1207,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1207,Z1207⟩,⟨(R u104 Z2029 104),(zp false [29,54] [46] 0 1 (by decide)),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2979,(zp false [17,18,54] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1349 92),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3197,(zp false [18,24,51] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z908,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [6,63] [40] 1 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 36 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1113,(R (R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1869 104),(zp false [20,23] [40] 1 0 (by decide)),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2787,(zp false [9,18,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z354,(m.conC 7 (by decide)),Z354,Z354⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1388 92),(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3241,(zp false [18,33,57] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 21 4 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R Z988 u87 87),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1619 u87 87) u96 96),(zp false [9,54] [46] 0 1 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2575,(zp false [5,29,33] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z247,(zb 41 5 (by decide)),Z247,Z247⟩,⟨(R Z1143 u118 118),(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨bk109.1.1.2.1.1,(zp false [23,29] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2841,(zp false [9,23,57] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u104 Z389 104),(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1304,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1304,Z1304⟩,⟨Z2205,(zp false [54,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R u124 Z3099 124),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1468,(zp false [3,23] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3319,(zp false [20,23,54] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 25 0 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1056,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1056,Z1056⟩,⟨Z1768,(zp false [17,33] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨Z2635,(zp false [6,17,29] [] 0 0 (by decide)),Z2635,Z2635⟩⟩,⟨⟨Z277,(zb 48 0 (by decide)),Z277,Z277⟩,⟨Z1160,(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u112 112),Z1160,Z1160⟩,⟨(R u104 Z1973 104),(zp false [24,33] [40] 1 0 (by decide)),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨bk49.2.2.2.1.2.2,(zp false [9,33,63] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z469,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z469,Z469⟩,⟨Z1332,(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1332,Z1332⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3153,(zp false [18,20,51] [] 0 0 (by decide)),Z3153,Z3153⟩⟩,⟨⟨Z761,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z761,Z761⟩,⟨Z1506,(zp false [5,17] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,9,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3375,(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 13 3 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1539,(zp false [6,23] [46] 0 1 (by decide)),Z1539,Z1539⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z174,(m.conC 11 (by decide)),Z174,Z174⟩,⟨Z1101,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112) u120 120),Z1101,Z1101⟩,⟨bk107.1.1.2.2.2.1,(zp false [18,30] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z330,(zb 55 3 (by decide)),Z330,Z330⟩,⟨Z1214,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1214,Z1214⟩,⟨Z2041,(zp false [29,63] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R u124 Z2986 124),(zp false [17,20,24] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),Z1353,Z1353⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,18,29] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R Z3206 u118 118),(zp false [18,29,30] [] 0 0 (by decide)),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z35,(zb 18 5 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),Z35⟩,⟨(R Z931 u84 84),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1585,(zp false [9,18] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,23,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1121,(zp true [14,26,28] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨(R u104 Z1875 104),(zp false [20,29] [46] 0 1 (by decide)),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2797,(zp false [9,18,57] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z359,(zb 62 0 (by decide)),Z359,Z359⟩,⟨Z1260,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1260,Z1260⟩,⟨Z2155,(zp false [33,63] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R u124 Z3080 124),(zp false [17,24,30] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z593,(R (R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96) u112 112),Z593,Z593⟩,⟨(R u92 Z1392 92),(R (zp true [38,41,55] [] 0 0 (by decide)) u120 120),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk109.2.1.1.2.2.1,(zp false [3,23,54] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3258,(zp false [18,51,57] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 22 4 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z995,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R (R Z1623 u87 87) u96 96),(zp false [17,18] [40] 1 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk49.2.1.1.2.2.1,(zp false [5,29,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z261,(zb 44 0 (by decide)),Z261,Z261⟩,⟨(R Z1147 u118 118),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1939,(zp false [23,51] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2847,(R (zp false [9,24,53] [] 0 0 (by decide)) u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u104 Z398 104),(zp true [11,26] [32] 0 1 (by decide)),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1312,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1312,Z1312⟩,⟨bk43.2.1.1.1.1,(zp false [57,63] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1487,(zp false [3,30] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk45.2.1.2.2.1,(zp false [3,30,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3325,(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 26 0 (by decide)),(R (zp false [33,51,53] [] 0 0 (by decide)) u118 118),bk65.2.1.1.2.1.2⟩,⟨Z1065,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1774,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),Z1774,Z1774⟩,⟨(R Z2650 u60 60),(zp false [6,18,63] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z289,(zb 51 0 (by decide)),Z289,Z289⟩,⟨Z1164,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1164,Z1164⟩,⟨(R u104 Z1984 104),(zp false [24,57] [40] 1 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,51,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z477,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z477,Z477⟩,⟨(R u92 Z1336 92),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3171,(zp false [18,23,24] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1513,(zp false [5,29] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3382,(zp false [23,24,30] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 4 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1545 u32 32),(zp false [6,30] [40] 1 0 (by decide)),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨bk113.1.2.1.1.1,(zp false [5,18,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z182,(zb 33 3 (by decide)),Z182,Z182⟩,⟨Z1105,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u120 120),Z1105,Z1105⟩,⟨Z1847,(zp false [18,51] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨Z2748,(zp false [9,17,30] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z344,(zb 57 3 (by decide)),Z344,Z344⟩,⟨(R Z1223 u32 32),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u104 Z2082 104),(zp false [30,51] [40] 1 0 (by decide)),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2991,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z2991,Z2991⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1374,(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1374,Z1374⟩,⟨bk45.2.1.1.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3210 u118 118),(zp false [18,29,54] [] 0 0 (by decide)),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 19 5 (by decide)),(zp false [24,33,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z941,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),Z941,Z941⟩,⟨Z1589,(zp false [9,24] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 38 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1126,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 Z1880 104),(zp false [20,51] [40] 1 0 (by decide)),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2827,(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z367 16),(zb 62 3 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1275,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1275,Z1275⟩,⟨Z2178,(zp false [51,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u124 Z3089 124),(zp false [17,24,63] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z606,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),Z606,Z606⟩,⟨Z1412,(zp false [3,5] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,24,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3264,(zp false [18,54,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 2 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1002,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,33,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z267,(m.conC 4 (by decide)),Z267,Z267⟩,⟨Z1152,(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1152,Z1152⟩,⟨Z1962,(zp false [23,54] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨Z2855,(zp false [9,29,51] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1316,(zp true [25,37,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1493,(zp false [3,51] [46] 0 1 (by decide)),Z1493,Z1493⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,53,57] [] 0 0 (by decide)) u118 118),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3337,(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,(zb 26 4 (by decide)),(R (zp false [33,53,57] [] 0 0 (by decide)) u118 118),Z139⟩,⟨Z1078,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1078,Z1078⟩,⟨Z1778,(zp false [17,57] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨(R (R Z2677 u84 84) u120 120),(R (zp false [6,23,53] [] 0 0 (by decide)) u118 118),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z296,(zb 51 5 (by decide)),Z296,Z296⟩,⟨Z1168,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1168,Z1168⟩,⟨(R Z2017 u40 40),(zp false [29,30] [46] 0 1 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2952,(zp false [9,54,63] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z483,(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),Z483,Z483⟩,⟨Z1341,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1341,Z1341⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3180,(zp false [18,23,51] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1517,(zp false [5,51] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3412,(zp false [23,24,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 2 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z897,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z897,Z897⟩,⟨Z1563,(R (zp false [6,53] [40] 1 0 (by decide)) u118 118),Z1563,Z1563⟩,⟨bk113.1.1.1.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 35 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1109,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1109,Z1109⟩,⟨(R Z1862 u40 40),(zp false [18,54] [46] 0 1 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2756,(zp false [9,17,57] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R Z350 u87 87),(m.conC 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R (R (R u104 Z2099 104) u112 112) u120 120),(zp false [30,57] [40] 1 0 (by decide)),(R (R (R u104 Z2099 104) u112 112) u120 120),(R (R (R u104 Z2099 104) u112 112) u120 120)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,23,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1383 u28 28),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3235,(zp false [18,30,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 3 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1610,(zp false [9,33] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.1.1,(zp false [5,24,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1133,(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1133,Z1133⟩,⟨Z1887,(zp false [20,54] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [9,23,33] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z382,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z382,Z382⟩,⟨Z1281,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u120 120),Z1281,Z1281⟩,⟨Z2201,(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),Z2201,Z2201⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [17,29,54] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z618,(zp true [35,41] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp false [3,17] [46] 0 1 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk109.1.2.1.1.2,(zp false [3,29,33] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3278,(zp false [20,23,30] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 1 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R Z1014 u28 28),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1742,(zp false [17,29] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u118 118),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z271,(zb 47 3 (by decide)),Z271,Z271⟩,⟨Z1156,(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1156,Z1156⟩,⟨(R Z1967 u40 40),(zp false [24,29] [40] 0 0 (by decide)),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R Z2864 u40 40),(zp false [9,30,51] [] 0 0 (by decide)),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1326,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1326,Z1326⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,5,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z696,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z696,Z696⟩,⟨Z1497,(zp false [3,63] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk109.2.1.2.1.2,(zp false [5,6,23] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3357,(zp false [20,30,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z161,(zb 28 2 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u118 118),Z161⟩,⟨Z1093,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1782,(zp false [17,63] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z300,(zb 53 4 (by decide)),Z300,Z300⟩,⟨Z1201,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1201,Z1201⟩,⟨Z2022,(zp false [29,51] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2971,(zp false [17,18,29] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z489,(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),Z489,Z489⟩,⟨(R u92 Z1345 92),(zp true [28,41,61] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3185,(zp false [18,23,63] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1525,(zp false [5,63] [40] 1 0 (by decide)),Z1525,Z1525⟩,⟨bk49.1.1.2.1.1,(zp false [5,17,33] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3432,(zp false [23,29,51] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 0 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R (R u16 Z798 16) u32 32),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z1536,(zp false [6,18] [46] 0 1 (by decide)),Z1536,Z1536⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z166,(zb 29 4 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z166⟩,⟨Z1098,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u78 78) u120 120),Z1098,Z1098⟩,⟨bk107.1.1.2.2.1.2,(zp false [18,24] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,51,53] [] 0 0 (by decide)) u118 118),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z322,(zb 55 0 (by decide)),Z322,Z322⟩,⟨Z1208,(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1208,Z1208⟩,⟨(R u104 Z2032 104),(zp false [29,57] [40] 1 0 (by decide)),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u124 Z2983 124),(zp false [17,18,57] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [22,55] [32] 0 1 (by decide)) u87 87) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1350,Z1350⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3200,(R (zp false [18,24,53] [] 0 0 (by decide)) u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z926,(zp true [11,35,41] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1572,(zp false [6,63] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 37 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1114,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1114,Z1114⟩,⟨(R u104 Z1870 104),(zp false [20,23] [46] 0 1 (by decide)),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2794,(zp false [9,18,30] [] 0 0 (by decide)),Z2794,Z2794⟩⟩,⟨⟨(R u16 Z355 16),(zb 61 2 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [33,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z565,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),Z565,Z565⟩,⟨(R u92 Z1389 92),(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk109.1.2.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3246,(zp false [18,33,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 22 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z990,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z990,Z990⟩,⟨(R (R Z1620 u87 87) u96 96),(zp false [9,57] [40] 1 0 (by decide)),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z255,(zb 42 0 (by decide)),Z255,Z255⟩,⟨(R Z1144 u118 118),(R (R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u87 87) u96 96),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨bk109.1.1.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2842,(zp false [9,23,63] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨Z391,(R (R (zp true [7,31] [32] 0 0 (by decide)) u32 32) u96 96),Z391,Z391⟩,⟨Z1305,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1305,Z1305⟩,⟨Z2206,(zp false [54,63] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3105,(zp false [17,30,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1471,(zp false [3,23] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk45.2.2.1.1.1,(zp false [3,29,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3321,(zp false [20,23,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 25 1 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u118 118),bk65.2.1.2.1.1⟩,⟨Z1057,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1057,Z1057⟩,⟨Z1770,(zp false [17,51] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨Z2641,(zp false [6,17,51] [] 0 0 (by decide)),Z2641,Z2641⟩⟩,⟨⟨Z283,(zb 48 2 (by decide)),Z283,Z283⟩,⟨Z1161,(R (R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u120 120),Z1161,Z1161⟩,⟨Z1976,(zp false [24,51] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,51,53] [] 0 0 (by decide)) u118 118),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z471,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z471,Z471⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3158,(R (zp false [18,20,53] [] 0 0 (by decide)) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z764,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z764,Z764⟩,⟨Z1507,(zp false [5,18] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,9,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3376,(R (zp false [20,53,63] [] 0 0 (by decide)) u118 118),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 13 4 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1540 u32 32),(zp false [6,24] [40] 1 0 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,18,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z176,(zb 33 0 (by decide)),Z176,Z176⟩,⟨Z1102,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1102,Z1102⟩,⟨bk107.1.2.1.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2731 u118 118),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z331,(m.conC 9 (by decide)),Z331,Z331⟩,⟨Z1217,(zp true [21,35,37] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2048,(zp false [29,63] [46] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u124 Z2987 124),(zp false [17,20,29] [] 0 0 (by decide)),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [26,31] [16] 0 0 (by decide)) u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1358,Z1358⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3207,(zp false [18,29,33] [] 0 0 (by decide)),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 19 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z932 u84 84),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1586,(zp false [9,18] [46] 0 1 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 38 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1122,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1122,Z1122⟩,⟨(R u104 Z1876 104),(zp false [20,30] [40] 1 0 (by decide)),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2807,(zp false [9,18,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z361 16),(m.conC 6 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1261,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1261,Z1261⟩,⟨Z2169,(R (zp false [51,53] [40] 1 0 (by decide)) u118 118),Z2169,Z2169⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [17,24,51] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1394 92),(zp true [38,41,62] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.2.1.1.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3260,(zp false [18,51,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 22 5 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),bk65.1.2.2.1.1⟩,⟨Z996,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R Z1624 u87 87),(zp false [17,18] [46] 0 1 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z262,(zb 44 1 (by decide)),Z262,Z262⟩,⟨Z1149,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1149,Z1149⟩,⟨Z1943,(zp false [23,51] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2849,(zp false [9,24,57] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [11,31] [16] 0 0 (by decide)) u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1313,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1313,Z1313⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,5,6] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,51,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1488,(zp false [3,30] [46] 0 1 (by decide)),Z1488,Z1488⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3326,(zp false [20,24,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 1 (by decide)),(zp false [33,51,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1067,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z1067,Z1067⟩,⟨Z1775,(zp false [17,54] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨Z2651,(zp false [6,20,23] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z292,(zb 51 1 (by decide)),Z292,Z292⟩,⟨Z1165,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1165,Z1165⟩,⟨(R Z1994 u118 118),(zp false [24,63] [40] 1 0 (by decide)),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [9,53,54] [] 0 0 (by decide)) u118 118),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z478,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),Z478,Z478⟩,⟨(R u92 Z1337 92),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,9,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3173,(zp false [18,23,29] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1514,(zp false [5,30] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨(R Z2456 u40 40),(zp false [5,9,63] [] 0 0 (by decide)),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3385,(zp false [23,24,51] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 15 1 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1550,(zp false [6,30] [46] 0 1 (by decide)),Z1550,Z1550⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,18,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z185,(zb 33 4 (by decide)),Z185,Z185⟩,⟨Z1106,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1106,Z1106⟩,⟨Z1853,(R (zp false [18,53] [40] 1 0 (by decide)) u118 118),Z1853,Z1853⟩,⟨Z2749,(zp false [9,17,33] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R Z347 u87 87),(zb 57 4 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1224,(R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1224,Z1224⟩,⟨(R u104 Z2088 104),(zp false [30,51] [46] 0 1 (by decide)),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2997,(zp false [17,20,57] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1377,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z1377,Z1377⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,18,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3211,(zp false [18,29,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 0 (by decide)),(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),bk1.1.2.2.1.2.1⟩,⟨Z957,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z957,Z957⟩,⟨Z1590,(zp false [9,29] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1127,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 Z1881 104),(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2830,(zp false [9,20,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z370 16),(zb 62 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1276,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u87 87) u120 120),Z1276,Z1276⟩,⟨Z2196,(zp false [51,63] [40] 1 0 (by decide)),Z2196,Z2196⟩,⟨(R u124 Z3090 124),(zp false [17,29,30] [] 0 0 (by decide)),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1442 92),(zp false [3,6] [40] 1 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.1.2.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3266,(zp false [18,57,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z87,(zb 23 4 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),Z87⟩,⟨Z1005,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,23] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z268,(zb 47 0 (by decide)),Z268,Z268⟩,⟨Z1153,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1153,Z1153⟩,⟨(R Z1964 u40 40),(zp false [23,57] [40] 1 0 (by decide)),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2858,(R (zp false [9,29,53] [] 0 0 (by decide)) u118 118),Z2858,Z2858⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [13,22] [32] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1317,(zp true [25,41,61] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,5,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u118 118),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1494,(R (zp false [3,53] [40] 1 0 (by decide)) u118 118),Z1494,Z1494⟩,⟨bk45.2.2.1.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u118 118),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3339,(zp false [20,29,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,(zb 26 5 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u118 118),Z141⟩,⟨(R Z1089 u87 87),(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1779,(zp false [17,63] [40] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2681,(zp false [6,23,63] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z297 u78 78),(zb 53 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1170,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u120 120),Z1170,Z1170⟩,⟨(R Z2018 u40 40),(zp false [29,33] [40] 1 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2965,(zp false [9,57,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z484,(R (R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84) u96 96),Z484,Z484⟩,⟨Z1342,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1342,Z1342⟩,⟨(R u107 Z2241 107),(zp false [3,17,24] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3181,(R (zp false [18,23,53] [] 0 0 (by decide)) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1518,(R (zp false [5,53] [40] 1 0 (by decide)) u118 118),Z1518,Z1518⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3415,(zp false [23,24,63] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 3 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z898,(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z898,Z898⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [6,54] [40] 1 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2521 113),(zp false [5,20,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),(zb 35 2 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1110,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z1863 u40 40),(zp false [18,57] [40] 1 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2757,(zp false [9,17,63] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R Z351 u87 87),(m.conC 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R (R (R u104 Z2100 104) u112 112) u120 120),(zp false [30,57] [46] 0 1 (by decide)),(R (R (R u104 Z2100 104) u112 112) u120 120),(R (R (R u104 Z2100 104) u112 112) u120 120)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [17,23,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1384 u28 28),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3236,(R (zp false [18,30,53] [] 0 0 (by decide)) u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 4 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1611,(zp false [9,51] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,24,53] [] 0 0 (by decide)) u118 118),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 41 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1135,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1135,Z1135⟩,⟨Z1890,(zp false [20,57] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [9,23,51] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u104 Z383 104),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1286,(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),Z1286,Z1286⟩,⟨Z2202,(R (zp false [53,57] [46] 0 1 (by decide)) u118 118),Z2202,Z2202⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [17,29,57] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [35,61] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [3,18] [40] 1 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk109.2.1.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 Z3291 124),(zp false [20,23,33] [] 0 0 (by decide)),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 2 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z1015 u28 28),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1754,(zp false [17,29] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,54,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z272,(zb 47 4 (by decide)),Z272,Z272⟩,⟨Z1157,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1157,Z1157⟩,⟨Z1968,(zp false [24,29] [40] 1 0 (by decide)),Z1968,Z1968⟩,⟨(R Z2865 u40 40),(zp false [9,30,57] [] 0 0 (by decide)),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z455,(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),Z455,Z455⟩,⟨Z1327,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1327,Z1327⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,17] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z724,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨Z1498,(zp false [3,63] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [5,6,63] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3359,(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,(zb 28 4 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z162⟩,⟨(R Z1094 u87 87),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1784,(zp false [18,20] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z310,(zb 53 5 (by decide)),Z310,Z310⟩,⟨Z1202,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1202,Z1202⟩,⟨(R u104 Z2025 104),(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u124 Z2973 124),(zp false [17,18,30] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z500,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z500,Z500⟩,⟨(R u92 Z1346 92),(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3188,(zp false [18,24,29] [] 0 0 (by decide)),Z3188,Z3188⟩⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1526,(zp false [5,63] [46] 0 1 (by decide)),Z1526,Z1526⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3433,(R (zp false [23,29,53] [] 0 0 (by decide)) u118 118),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 13 1 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1537,(zp false [6,20] [40] 1 0 (by decide)),Z1537,Z1537⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z167,(zb 29 5 (by decide)),Z167,Z167⟩,⟨Z1099,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,29] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,51,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z323,(zb 55 1 (by decide)),Z323,Z323⟩,⟨Z1211,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1211,Z1211⟩,⟨Z2035,(zp false [29,57] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨(R u124 Z2984 124),(zp false [17,18,63] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [22,61] [32] 0 0 (by decide)) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1351,Z1351⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,18,23] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3203,(zp false [18,24,57] [] 0 0 (by decide)),Z3203,Z3203⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 2 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z927,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z927,Z927⟩,⟨Z1583,(zp false [9,17] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.1.2.1,(zp false [5,20,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 37 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1115,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1115,Z1115⟩,⟨Z1873,(zp false [20,24] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2795,(zp false [9,18,51] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z356,(zb 61 3 (by decide)),Z356,Z356⟩,⟨Z1254,(R (R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u87 87) u96 96) u112 112),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [33,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1390 92),(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk109.2.1.1.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3252,(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 22 2 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),bk65.1.2.1.2.1.1⟩,⟨Z992,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R Z1621 u96 96),(zp false [9,63] [40] 1 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z256,(zb 42 2 (by decide)),Z256,Z256⟩,⟨(R Z1145 u118 118),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨bk109.1.1.2.1.2,(zp false [23,30] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2844,(zp false [9,24,29] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u104 Z392 104),(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1306,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1306,Z1306⟩,⟨bk43.1.2.2.2.2.1,(zp false [54,63] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,30,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,11,55] [] 0 0 (by decide)) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1477,(zp false [3,24] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3322,(zp false [20,23,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 25 4 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u118 118),bk65.2.1.2.1.2.1⟩,⟨Z1063,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1063,Z1063⟩,⟨Z1771,(zp false [17,51] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨Z2647,(zp false [6,18,29] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z285,(zb 48 4 (by decide)),Z285,Z285⟩,⟨Z1162,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1162,Z1162⟩,⟨(R u104 Z1980 104),(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z472,(R (R (zp true [13,55] [32] 0 1 (by decide)) u78 78) u120 120),Z472,Z472⟩,⟨(R u92 Z1334 92),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.1.2.2.1.1,(zp false [3,6,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3163,(zp false [18,20,57] [] 0 0 (by decide)),Z3163,Z3163⟩⟩,⟨⟨Z767,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z767,Z767⟩,⟨Z1509,(zp false [5,20] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,9,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3378,(zp false [20,57,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 13 5 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1541 u32 32),(zp false [6,29] [40] 1 0 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.1.2.2.1,(zp false [5,18,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z178,(zb 33 1 (by decide)),Z178,Z178⟩,⟨Z1103,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1103,Z1103⟩,⟨Z1833,(zp false [18,33] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2736,(zp false [9,17,24] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨Z335,(zb 55 4 (by decide)),Z335,Z335⟩,⟨Z1220,(zp true [21,37,41] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨(R u104 Z2076 104),(zp false [29,63] [46] 0 1 (by decide)),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u124 Z2988 124),(zp false [17,20,30] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1360,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1360,Z1360⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [3,18,51] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨(R Z3208 u118 118),(zp false [18,29,51] [] 0 0 (by decide)),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 19 3 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z933 u84 84),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1587,(zp false [9,20] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 38 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1123,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1123,Z1123⟩,⟨Z1877,(zp false [20,30] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨Z2809,(zp false [9,20,23] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z364 16),(zb 62 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1266,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1266,Z1266⟩,⟨Z2175,(R (zp false [51,53] [46] 0 1 (by decide)) u118 118),Z2175,Z2175⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u92 Z599 92),(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u96 96) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1395 92),(R (zp true [41,55,62] [] 0 0 (by decide)) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3262,(R (zp false [18,53,57] [] 0 0 (by decide)) u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 23 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z999,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,20] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,30,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z263,(zb 44 2 (by decide)),Z263,Z263⟩,⟨Z1150,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1150,Z1150⟩,⟨Z1949,(R (zp false [23,53] [40] 1 0 (by decide)) u118 118),Z1949,Z1949⟩,⟨Z2851,(zp false [9,24,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z406,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),Z406,Z406⟩,⟨Z1314,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1314,Z1314⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,5,18] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.1.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z674 16),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1489,(zp false [3,33] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3327,(zp false [20,29,30] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 2 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1076,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1776,(zp false [17,54] [46] 0 1 (by decide)),Z1776,Z1776⟩,⟨(R u124 Z2662 124),(zp false [6,20,29] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z294 u78 78),(zb 51 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1166,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u84 84) u120 120),Z1166,Z1166⟩,⟨Z1996,(zp false [24,63] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2942,(R (zp false [9,53,57] [] 0 0 (by decide)) u118 118),Z2942,Z2942⟩⟩,⟨⟨Z480,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),Z480,Z480⟩,⟨Z1338,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1338,Z1338⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,9,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3176,(zp false [18,23,30] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1515,(zp false [5,30] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3388,(R (zp false [23,24,53] [] 0 0 (by decide)) u118 118),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 0 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.2.1⟩,⟨Z883,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z883,Z883⟩,⟨Z1552,(zp false [6,33] [40] 1 0 (by decide)),Z1552,Z1552⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 33 5 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1107,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1107,Z1107⟩,⟨(R Z1858 u40 40),(R (zp false [18,53] [46] 0 1 (by decide)) u118 118),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2750,(zp false [9,17,51] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z348,(m.conC 2 (by decide)),Z348,Z348⟩,⟨(R Z1225 u32 32),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R (R (R u104 Z2096 104) u112 112) u120 120),(R (zp false [30,53] [46] 0 1 (by decide)) u118 118),(R (R (R u104 Z2096 104) u112 112) u120 120),(R (R (R u104 Z2096 104) u112 112) u120 120)⟩,⟨bk43.2.2.2.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1381 u28 28),(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.1.2.2.1.1,(zp false [3,18,63] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3232,(zp false [18,29,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 1 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.2.2⟩,⟨Z959,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z959,Z959⟩,⟨Z1591,(zp false [9,30] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,23,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 38 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1129,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1129,Z1129⟩,⟨(R u104 Z1882 104),(R (zp false [20,53] [46] 0 1 (by decide)) u118 118),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R Z2834 u120 120),(zp false [9,23,24] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z376 u40 40),(zb 62 5 (by decide)),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1278,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1278,Z1278⟩,⟨Z2198,(zp false [51,63] [46] 0 1 (by decide)),Z2198,Z2198⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [17,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp false [3,9] [40] 1 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,24,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3267,(zp false [20,23,24] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,(zb 23 5 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u118 118),Z88⟩,⟨Z1008,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),Z1008,Z1008⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,24] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,51,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z269,(zb 47 1 (by decide)),Z269,Z269⟩,⟨Z1154,(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1154,Z1154⟩,⟨(R Z1965 u40 40),(zp false [23,63] [40] 1 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2861 u40 40),(zp false [9,29,57] [] 0 0 (by decide)),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1324,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1324,Z1324⟩,⟨(R u43 Z2225 43),(zp false [3,5,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.2.2,(zp false [17,54,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z686 16),(R (R (zp true [7,13,55] [] 0 0 (by decide)) u78 78) u120 120),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1495,(zp false [3,54] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨bk109.2.1.2.2.1,(zp false [3,54,63] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3351,(zp false [20,29,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z149,(zb 28 0 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z149⟩,⟨(R Z1090 u87 87),(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1780,(zp false [17,63] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,24,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 53 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1173,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1173,Z1173⟩,⟨(R Z2020 u40 40),(zp false [29,51] [40] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2968 u60 60),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z485,(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96),Z485,Z485⟩,⟨Z1343,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1343,Z1343⟩,⟨Z2242,(zp false [3,17,29] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3182,(zp false [18,23,54] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1519,(zp false [5,54] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3417,(zp false [23,29,30] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 4 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z904,(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z904,Z904⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [6,54] [46] 0 1 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨Z2522,(zp false [5,20,33] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),(zb 35 4 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1111,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1111,Z1111⟩,⟨(R u104 Z1864 104),(zp false [18,57] [46] 0 1 (by decide)),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2759,(zp false [9,18,23] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R Z352 u87 87),(zb 61 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R (R (R u104 Z2101 104) u112 112) u120 120),(zp false [30,63] [46] 0 1 (by decide)),(R (R (R u104 Z2101 104) u112 112) u120 120),(R (R (R u104 Z2101 104) u112 112) u120 120)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,23,33] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1385 u28 28),(R (R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u96 96) u112 112) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),(zp false [3,20,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(zp false [18,30,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 5 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1614,(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),Z1614,Z1614⟩,⟨bk113.1.2.1.2.1,(zp false [5,24,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1138,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1138,Z1138⟩,⟨bk45.1.1.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z385,(zp true [7,14] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1301,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1301,Z1301⟩,⟨Z2203,(R (zp false [53,63] [40] 1 0 (by decide)) u118 118),Z2203,Z2203⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [17,29,63] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1466,(zp false [3,18] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(zp false [20,23,51] [] 0 0 (by decide)),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 24 4 (by decide)),(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),bk1.2.1.1.1.2.2⟩,⟨Z1042,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1042,Z1042⟩,⟨Z1755,(zp false [17,30] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,57,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z273,(m.conC 10 (by decide)),Z273,Z273⟩,⟨Z1158,(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1158,Z1158⟩,⟨(R Z1969 u40 40),(zp false [24,29] [46] 0 0 (by decide)),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2866 u40 40),(zp false [9,30,63] [] 0 0 (by decide)),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z459,(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),Z459,Z459⟩,⟨(R Z1328 u28 28),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,18] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1500,(zp false [5,9] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,9,17] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3372,(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z163,(zb 29 0 (by decide)),(R (zp false [53,54,57] [] 0 0 (by decide)) u118 118),Z163⟩,⟨Z1095,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨bk43.1.1.2.1.2.2,(zp false [18,23] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z319,(zb 54 0 (by decide)),Z319,Z319⟩,⟨Z1204,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1204,Z1204⟩,⟨(R u104 Z2026 104),(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R u124 Z2975 124),(zp false [17,18,51] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z501,(R (R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87) u96 96),Z501,Z501⟩,⟨(R u92 Z1347 92),(R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3191,(zp false [18,24,30] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨(R u16 Z790 16),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1527,(zp false [6,9] [40] 1 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3436,(zp false [23,29,54] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 13 2 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1538,(zp false [6,20] [46] 0 1 (by decide)),Z1538,Z1538⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,18,24] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z172,(m.conC 5 (by decide)),Z172,Z172⟩,⟨Z1100,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,17,18] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z328,(zb 55 2 (by decide)),Z328,Z328⟩,⟨Z1213,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1213,Z1213⟩,⟨Z2038,(zp false [29,63] [40] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u124 Z2985 124),(zp false [17,20,23] [] 0 0 (by decide)),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z509,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),Z509,Z509⟩,⟨Z1352,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1352,Z1352⟩,⟨bk107.2.1.2.1.1,(zp false [3,18,24] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3205 u118 118),(zp false [18,24,63] [] 0 0 (by decide)),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 4 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(zp true [11,37,41] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1584,(zp false [9,17] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zb 37 3 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨Z1119,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1119,Z1119⟩,⟨(R u104 Z1874 104),(zp false [20,29] [40] 1 0 (by decide)),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2796,(R (zp false [9,18,53] [] 0 0 (by decide)) u118 118),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z358 16),(zb 61 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R (R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87) u96 96) u120 120),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [33,63] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1391 92),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3255,(zp false [18,51,54] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 22 3 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z993,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z993,Z993⟩,⟨(R (R Z1622 u87 87) u96 96),(zp false [9,63] [46] 0 1 (by decide)),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z257,(zb 42 4 (by decide)),Z257,Z257⟩,⟨(R Z1146 u118 118),(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87) u120 120),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨bk109.1.1.2.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2845,(zp false [9,24,30] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R u104 Z395 104),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1307,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1307,Z1307⟩,⟨bk43.1.2.2.2.1.2,(zp false [57,63] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.1.2.1,(R (zp false [17,33,53] [] 0 0 (by decide)) u118 118),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1484,(zp false [3,29] [40] 1 0 (by decide)),Z1484,Z1484⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,30,53] [] 0 0 (by decide)) u118 118),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3323,(zp false [20,24,29] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 25 5 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1064,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨Z1772,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),Z1772,Z1772⟩,⟨(R Z2649 u60 60),(zp false [6,18,51] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z286,(zb 48 5 (by decide)),Z286,Z286⟩,⟨Z1163,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1163,Z1163⟩,⟨(R u104 Z1982 104),(R (zp false [24,53] [46] 0 1 (by decide)) u118 118),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z475,(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨(R u92 Z1335 92),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,9,18] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3169,(zp false [18,20,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,25,55] [] 0 0 (by decide)) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1510,(zp false [5,24] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,9,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3380,(zp false [23,24,29] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 3 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1544,(zp false [6,29] [46] 0 1 (by decide)),Z1544,Z1544⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u118 118),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 33 2 (by decide)),Z180,Z180⟩,⟨Z1104,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u120 120),Z1104,Z1104⟩,⟨Z1837,(zp false [18,51] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2745,(zp false [9,17,29] [] 0 0 (by decide)),Z2745,Z2745⟩⟩,⟨⟨Z341,(zb 57 2 (by decide)),Z341,Z341⟩,⟨(R Z1222 u32 32),(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u104 Z2079 104),(zp false [30,33] [46] 0 1 (by decide)),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2989,(zp false [17,20,33] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1371,(R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1371,Z1371⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3209 u118 118),(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 19 4 (by decide)),(R (zp false [24,33,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.1.2.2⟩,⟨Z934,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z934,Z934⟩,⟨Z1588,(zp false [9,23] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 38 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1124,(zp true [14,28,62] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1879,(zp false [20,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2810,(zp false [9,20,29] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z365,(zb 62 2 (by decide)),Z365,Z365⟩,⟨Z1267,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1267,Z1267⟩,⟨Z2177,(zp false [51,54] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [17,24,57] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u96 96) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1397,(zp false [3,5] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk109.2.1.1.1.2,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3263,(R (zp false [18,53,63] [] 0 0 (by decide)) u118 118),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 23 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1001,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87) u96 96),Z1001,Z1001⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [17,20] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z264,(zb 44 4 (by decide)),Z264,Z264⟩,⟨Z1151,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),Z1151,Z1151⟩,⟨Z1953,(R (zp false [23,53] [46] 0 1 (by decide)) u118 118),Z1953,Z1953⟩,⟨Z2853,(zp false [9,29,33] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [11,31] [32] 0 0 (by decide)) u32 32) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1315,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1315,Z1315⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1490,(zp false [3,51] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3328,(zp false [20,29,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 3 (by decide)),(R (zp false [33,53,54] [] 0 0 (by decide)) u118 118),bk65.2.1.1.1.2.2⟩,⟨Z1077,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1077,Z1077⟩,⟨Z1777,(zp false [17,57] [40] 1 0 (by decide)),Z1777,Z1777⟩,⟨(R u124 Z2668 124),(zp false [6,23,29] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z295 u78 78),(zb 51 4 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1167,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u84 84) u120 120),Z1167,Z1167⟩,⟨Z2012,(zp false [29,30] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨Z2946,(R (zp false [9,53,63] [] 0 0 (by decide)) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z481,(R (R (zp true [19,22] [32] 0 0 (by decide)) u84 84) u87 87),Z481,Z481⟩,⟨Z1340,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1340,Z1340⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3177,(zp false [18,23,33] [] 0 0 (by decide)),Z3177,Z3177⟩⟩,⟨⟨Z776,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z776,Z776⟩,⟨Z1516,(zp false [5,33] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk49.1.1.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3395,(zp false [23,24,54] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.2.2⟩,⟨Z894,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z894,Z894⟩,⟨Z1554,(zp false [6,51] [40] 1 0 (by decide)),Z1554,Z1554⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z190 u84 84),(zb 35 0 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1108,Z1108⟩,⟨Z1861,(zp false [18,54] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨Z2754,(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),Z2754,Z2754⟩⟩,⟨⟨(R Z349 u87 87),(m.conC 8 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1227 u32 32),(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R (R u104 Z2098 104) u120 120),(zp false [30,54] [46] 0 1 (by decide)),(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1382 u28 28),(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3234,(zp false [18,30,33] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 2 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u118 118),bk1.1.2.2.1.1⟩,⟨Z960,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),Z960,Z960⟩,⟨Z1592,(zp false [9,30] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,24,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1132,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1132,Z1132⟩,⟨Z1883,(zp false [20,54] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [9,23,29] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z380,(zp true [7,11] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1279,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112) u120 120),Z1279,Z1279⟩,⟨Z2199,(R (zp false [53,54] [40] 1 0 (by decide)) u118 118),Z2199,Z2199⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp false [3,17] [40] 1 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk109.1.2.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3272,(zp false [20,23,29] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 24 0 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u118 118),bk1.2.1.2.1.2.2⟩,⟨(R Z1011 u28 28),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87) u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1731,(zp false [17,24] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z270,(zb 47 2 (by decide)),Z270,Z270⟩,⟨Z1155,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),Z1155,Z1155⟩,⟨(R Z1966 u40 40),(zp false [23,63] [46] 0 1 (by decide)),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2863 u40 40),(zp false [9,29,63] [] 0 0 (by decide)),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1325,(zp true [26,28,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u118 118),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z688,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1496,(zp false [3,57] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3353,(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z160,(zb 28 1 (by decide)),(R (zp false [51,53,57] [] 0 0 (by decide)) u118 118),Z160⟩,⟨(R Z1091 u87 87),(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1781,(zp false [17,63] [46] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.2.1.1.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 53 2 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1174,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1174,Z1174⟩,⟨(R Z2021 u40 40),(zp false [29,51] [40] 1 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2970 u60 60),(zp false [17,18,24] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z488,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),Z488,Z488⟩,⟨(R u92 Z1344 92),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3184,(zp false [18,23,57] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1524,(zp false [5,57] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3418,(zp false [23,29,33] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 5 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.1.1⟩,⟨Z906,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z906,Z906⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [6,57] [40] 1 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z194,(zb 36 2 (by decide)),Z194,Z194⟩,⟨Z1112,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1112,Z1112⟩,⟨Z1866,(zp false [18,63] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2760,(zp false [9,18,24] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z353,(zb 61 1 (by decide)),Z353,Z353⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [33,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [17,23,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1387 92),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3238,(zp false [18,33,51] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 21 3 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),bk65.1.2.1.2.1.2⟩,⟨(R Z986 u84 84),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1617,(zp false [9,54] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2574 u118 118),(zp false [5,29,30] [] 0 0 (by decide)),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z244,(zb 41 4 (by decide)),Z244,Z244⟩,⟨Z1142,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1142,Z1142⟩,⟨Z1913,(zp false [20,63] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨(R Z2839 u87 87),(zp false [9,23,54] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u104 Z386 104),(zp true [7,28] [32] 0 1 (by decide)),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1302,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1302,Z1302⟩,⟨Z2204,(R (zp false [53,63] [46] 0 1 (by decide)) u118 118),Z2204,Z2204⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [17,30,51] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1467,(zp false [3,20] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨Z2329,(zp false [3,29,54] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3317,(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 5 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1044,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1756,(zp false [17,30] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨Z2628,(zp false [6,17,18] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z276,(zb 47 5 (by decide)),Z276,Z276⟩,⟨Z1159,(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1159,Z1159⟩,⟨(R u104 Z1970 104),(zp false [24,30] [46] 0 1 (by decide)),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2893,(R (zp false [9,33,53] [] 0 0 (by decide)) u118 118),Z2893,Z2893⟩⟩,⟨⟨Z465,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z465,Z465⟩,⟨(R Z1330 u28 28),(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z750,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u84 84) u120 120),Z750,Z750⟩,⟨Z1503,(zp false [5,17] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,9,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3373,(zp false [20,51,63] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z164,(zb 29 2 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u118 118),Z164⟩,⟨Z1096,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1096,Z1096⟩,⟨bk43.1.1.2.2.1.2,(zp false [18,23] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.2.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z320,(m.conC 3 (by decide)),Z320,Z320⟩,⟨Z1205,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1205,Z1205⟩,⟨(R u104 Z2028 104),(zp false [29,54] [40] 1 0 (by decide)),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R u124 Z2976 124),(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z505,(R (R (R (zp true [22,31] [32] 0 0 (by decide)) u32 32) u87 87) u96 96),Z505,Z505⟩,⟨(R u92 Z1348 92),(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,17,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3196,(zp false [18,24,33] [] 0 0 (by decide)),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z792 16),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1528,(zp false [6,17] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨(R u49 Z2505 49),(zp false [5,17,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,(zp false [23,29,57] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
