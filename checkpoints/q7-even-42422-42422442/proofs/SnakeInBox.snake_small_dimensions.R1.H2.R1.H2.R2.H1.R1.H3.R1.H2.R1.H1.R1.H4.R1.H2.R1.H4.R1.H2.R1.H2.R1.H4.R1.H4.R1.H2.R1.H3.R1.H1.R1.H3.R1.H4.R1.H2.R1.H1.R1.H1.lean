import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 109961363914776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047669808) (lf 116009618112550) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 96766553096206) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 352293) (lf 131953878499386) (lf 352293) (lf 352293)) (node (lf 13893214411) (lf 14161412144) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 97867272945714) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 16107724912) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284441139) (lf 8855446048566051340318) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728707) (lf 8707601867903835865096) (lf 1728707) (lf 1728707)) (node (lf 132507124990184) (lf 1062939679261327396) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573011789929414664) (lf 1080980471888609364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638497305) (lf 8855355995265201438784) (lf 31339638497305) (lf 31339638497305)) (node (lf 614427) (lf 738667310071709708) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 1071953475719856176) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 92369580261406) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 130856044986478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 6494019607249497178132) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (node (lf 12819243179) (lf 138551887888456) (lf 12819243179) (lf 12819243179)) (node (lf 130305886871693) (lf 129756532932688) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 13154648132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97317584773257) (lf 954870333990141982) (lf 97317584773257) (lf 97317584773257)) (node (lf 1482805) (lf 8265006128515753967656) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 93467615510536) (lf 974937) (lf 974937)) (node (lf 13724936101521842143284) (lf 792724797640802342) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3959676955) (lf 109960827043856) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 8265096221399022469198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 8707628891700623392780) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902398014) (lf 9003074054247129382960) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 113260972589096) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 1062972118612672548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 90170691354660) (lf 16577847527) (lf 16577847527))) (node (node (lf 918813498284261508) (lf 878294296514854936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040386703) (lf 139652204838996) (lf 16040386703) (lf 16040386703)) (node (lf 100948774286038799349235726) (lf 6051162634893771505672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194347) (lf 8707610890496253411364) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840614172431630340) (lf 1144021519816441908) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 9372080995515052818484) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 9127460872) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 8781695105466144456742) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 9297969740255699828752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 950340894631034892) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 1062926485121597452) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 15838576696) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 139650057355316) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 14161362986) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 882798996190953514) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671497359) (lf 12215148598) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446953) (lf 7600878300367170224158) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 738678308946083848) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 96768029491236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 918841539252813888) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 8265069186607118663734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 792721504743063564) (lf 14564368585) (lf 14564368585)) (node (lf 135256306680024) (lf 8707718980185845383210) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1008911880453079192) (lf 8265042144118633463824) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200686117023) (lf 14161117196) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 8781713105571002810380) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522841) (lf 1071984262045827152) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 1026919682362613922) (lf 138548666662936) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12953567392) (lf 122607358967856) (lf 12953567392) (lf 12953567392)) (node (lf 1597603) (lf 1062927584633421838) (lf 1597603) (lf 1597603))) (node (node (lf 110512261177481) (lf 3506557) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315218445) (lf 112163071557696) (lf 7315218445) (lf 7315218445)) (node (lf 13893197963) (lf 127558314950712) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 10738073656) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750796) (lf 16913031292) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 100617462112403) (lf 8264952085320225423400) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957360) (lf 8707908128071660404772) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 88520954929301) (lf 1135039060579942512) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341803) (lf 9298086860234290741312) (lf 4228341803) (lf 4228341803)) (node (lf 1810643) (lf 90169349013516) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 882802289357127728) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630585349) (lf 3539273) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 105563719991326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 1728672) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 801722101290909716) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 878300893047848976) (lf 11476787339) (lf 11476787339)) (node (lf 11879637135) (lf 123158993305676) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629901) (lf 1728592) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 134151156957264) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 792721505079378060) (lf 1135014319085289502) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3557187605) (lf 7527172394363048755240) (lf 3557187605) (lf 3557187605)) (node (lf 679959) (lf 8560081958509419560968) (lf 679959) (lf 679959)) (node (lf 139104664576213) (lf 801731996895559718) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627475) (lf 123154966773776) (lf 12550627475) (lf 12550627475)) (node (lf 8389140539) (lf 950336496316022792) (lf 8389140539) (lf 8389140539)) (node (lf 6510321749) (lf 6567833600744187363340) (lf 6510321749) (lf 6510321749)) (node (lf 140204578824383) (lf 855781791104483378) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 138549740404776) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893181639) (lf 950356289538883622) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 1062939682751217700) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 900827138058944536) (lf 1171471) (lf 1171471)) (node (lf 1071953479747289230) (lf 138554572243056) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071978770998051014) (lf 7231754255613330292744) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114734831) (lf 765702100364902436) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283283) (lf 918841538581725238) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517749035156) (lf 8264979114614571089974) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826967) (lf 129751499767816) (lf 1826967) (lf 1826967)) (node (lf 2089207) (lf 792726998274670634) (lf 2089207) (lf 2089207))) (node (node (lf 88521357598865) (lf 9371765723749927010320) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216705591) (lf 1004392886252634124) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 104463000387596) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 1062953972912488510) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957412) (lf 112162400469046) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485861384) (lf 122607358115888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241481) (lf 1071950180540858410) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460905) (lf 7084387480700872769566) (lf 12953460905) (lf 12953460905)) (node (lf 62127843418185) (lf 87970057486344) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 90165322645540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671562903) (lf 1080971125838446656) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161174) (lf 7600923351756606799930) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843417) (lf 87970326118412) (lf 1843417) (lf 1843417)) (node (lf 8523849851) (lf 1044928579018293290) (lf 8523849851) (lf 8523849851))) (node (node (lf 303139) (lf 8855355968876922372112) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 1004393985898496014) (lf 12819325087) (lf 12819325087)) (node (lf 942183) (lf 792721504877281294) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 15838576720) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 6715371531134182948888) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 122608298491966) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 765699907515662356) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 401421) (lf 131954281152576) (lf 401421) (lf 401421)) (node (lf 59928820162629) (lf 116011228069950) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1310776) (lf 1941613) (lf 1941613))) (node (node (lf 88520417992845) (lf 878300893987373086) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 8264961092519480180776) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771141) (lf 91268592222216) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846332147) (lf 9003074047650059616292) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969714099905612644488) (lf 6862873421732043227152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 9298239982621621616704) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827027) (lf 91268860657676) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703836) (lf 1044931877553176624) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 131951999451166) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 1004396186398179364) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1098959680723943444) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 900827137522073616) (lf 1155085) (lf 1155085)) (node (lf 16040468623) (lf 116562057658446) (lf 16040468623) (lf 16040468623)) (node (lf 1062970472097464460) (lf 15571083368) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135037413930598604) (lf 1071986464424575084) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3422724115) (lf 900827139132686376) (lf 3422724115) (lf 3422724115)) (node (lf 3825639445) (lf 9371873823335123632168) (lf 3825639445) (lf 3825639445)) (node (lf 974871) (lf 1062924286098341896) (lf 974871) (lf 974871)) (node (lf 16980549845) (lf 855775194034716710) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960965571011592206) (lf 9297870661063897497616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532533) (lf 1004393985495842824) (lf 532533) (lf 532533)) (node (lf 8389369941) (lf 792710505600253964) (lf 8389369941) (lf 8389369941)) (node (lf 1148553160883421374) (lf 134152364916786) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 105565196386356) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 1062965521677123622) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040712) (lf 792724804620124198) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961376916589078724614) (lf 1080971123154092056) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450033) (lf 6715371534432717832222) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 76974940848136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 8781415881189735350308) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 878307492936286266) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566636692) (lf 7600923349557583544374) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002143725928598) (lf 720657313635139596) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 9002803834970951778346) (lf 16577880247) (lf 16577880247))) (node (node (lf 123705863954577) (lf 8264979093723850162192) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575611) (lf 950357387305697292) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 130854635290686) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044931881915941000) (lf 138550679928886) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044953874296258756) (lf 116010288545840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145129) (lf 855780696961564720) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892837519) (lf 13691805772) (lf 13892837519) (lf 13892837519)) (node (lf 16174817457) (lf 9371783745845017919518) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418129) (lf 1071944681372106760) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 11006312484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159251) (lf 927851487487967304) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 8265069188806141919290) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777817) (lf 1098966279404814348) (lf 1777817) (lf 1777817)) (node (lf 8523833403) (lf 127554758180906) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351843) (lf 9371954874934276915216) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 1062972117136277518) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 738668409583337486) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 7084369463003828371480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 14966587472) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 6567779561946705330196) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 1597475) (lf 1006739467) (lf 1006739467)) (node (lf 892965) (lf 113263120072776) (lf 892965) (lf 892965)) (node (lf 100344237589254090412032012) (lf 116011630723140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 12751994942) (lf 8389501005) (lf 8389501005))) (node (node (lf 97317584773263) (lf 864780749256523806) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061901273753084066) (lf 7379562412976084877352) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406036) (lf 765686708812726280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 6494019617145101828134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711117960) (lf 98965710602256) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 855786745484361882) (lf 8855446071655795523656) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 7010528436916257636364) (lf 1728715) (lf 1728715)) (node (lf 1139548161054703836) (lf 8707908134668730171440) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 102265856147496) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 1004407181514620964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 9932767252) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 1135014318145765392) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819193999) (lf 139651802185806) (lf 12819193999) (lf 12819193999)) (node (lf 61028331806735) (lf 15839518828) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 6494001601647080685604) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 1135014319756378152) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 8265042163909842763828) (lf 3557072917) (lf 3557072917)) (node (lf 1777863) (lf 107761266884616) (lf 1777863) (lf 1777863)) (node (lf 16443416757) (lf 1062940778772955174) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572064459407374) (lf 7379454313390888255504) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 1062965519663857672) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 9002803818478277361676) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 130849266335800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 1004407181917274154) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 11141382182) (lf 16175145191) (lf 16175145191))) (node (node (lf 113809185431691) (lf 11275624488) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477585) (lf 9371702681051725103134) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 6272532570977943535624) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 7231916400593078714404) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 1080971125435793466) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 9298023804341949300790) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 81373255860236) (lf 6510288969) (lf 6510288969)) (node (lf 16577896681) (lf 1044928579018096682) (lf 16577896681) (lf 16577896681))) (node (node (lf 123708011454617) (lf 7379562399781945344016) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691372703) (lf 116007872626700) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 1098955282677628940) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 8707908145663846449220) (lf 3408153) (lf 3408153)))) (node (node (node (lf 84122371432581) (lf 3309941) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 112162668904506) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1044953874296258696) (lf 1062965522348212272) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 1062946279820984368) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854093) (lf 14227767363) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030800529) (lf 8855301933377975222302) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192721) (lf 6493992579054663139336) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 882795692287361060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 927853686511222860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 9371954898024021098554) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 6493992581253686394892) (lf 680011) (lf 680011)) (node (lf 16980598971) (lf 97868346441776) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 122606285127700) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 6494019603950962294798) (lf 1990887) (lf 1990887)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 116558433779736) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 122606687879206) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925283) (lf 855761998687174670) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 2885984269) (lf 138550948364346) (lf 2885984269) (lf 2885984269)) (node (lf 15772262603) (lf 14966718512) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1062947379332612146) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 16912449571) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319406406334308386) (lf 9371954882630858309662) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1990867) (lf 8781388844198808289288) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 1071946878650286116) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573028832560988180) (lf 1144030866671910996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 9298077853035035983936) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007643) (lf 8560027917512914272268) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 11811618864) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 98966650126366) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 130856850292846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 8707628896098669903892) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (node (lf 11879669903) (lf 139651399532616) (lf 11879669903) (lf 11879669903)) (node (lf 130306960629957) (lf 129757338239056) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 127554087092304) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6493974569610265067656) (lf 1008913529518686238) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639475) (lf 8855301938875533361192) (lf 3825639475) (lf 3825639475)) (node (lf 729111) (lf 792708304966385672) (lf 729111) (lf 729111)) (node (lf 16980549875) (lf 792724799251415078) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579283) (lf 112159850332176) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 8855446074954330406990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 8781415867995595816972) (lf 2056347) (lf 2056347)) (node (lf 14093884496544365527102) (lf 129754184122416) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 1071979317867429924) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 882795697656070180) (lf 16040911047) (lf 16040911047))) (node (node (lf 112159850864778) (lf 878301993096364056) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040583311) (lf 131956428636256) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465358) (lf 6272523563778688778248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 8781397866791225835556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645083369476) (lf 878304194132918326) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322573477) (lf 7084387493895012302902) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 8707908112678497615880) (lf 1728663) (lf 1728663)) (node (lf 8523800691) (lf 129753513033766) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843104910) (lf 7084369458605781860368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 116009215295500) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 9395699724) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 882809985938522174) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3342697) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 102266795671606) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 14966669354) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 93469226434602) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124972175) (lf 13087719478) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695639569) (lf 8264961087021922041886) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412305) (lf 747685508200841224) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 801730897383931940) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730988573316399126) (lf 9371873831031705026614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777877) (lf 87970325921804) (lf 1777877) (lf 1777877)) (node (lf 16510681304) (lf 882798990822244394) (lf 16510681304) (lf 16510681304))) (node (node (lf 1008911880453079184) (lf 8855337954478412857360) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819325111) (lf 14966423564) (lf 12819325111) (lf 12819325111)) (node (lf 1013431976714764448) (lf 9003074034455920082956) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 15570108496) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 1026913085091496068) (lf 139648178307096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115624206496) (lf 122607493185586) (lf 106115624206496) (lf 106115624206496)) (node (lf 8929278100447367282850) (lf 1071934784022380558) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 401445) (lf 113262583201856) (lf 401445) (lf 401445)) (node (lf 15772246155) (lf 129756532932664) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 127554087092280) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750792) (lf 17046986878) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945179827) (lf 9371756729744811786280) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632900) (lf 8560036922513145774088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506990739632) (lf 8781695104366632828964) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 88520954912905) (lf 1144046259834699888) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840811) (lf 9371873836529263165504) (lf 3959840811) (lf 3959840811)) (node (lf 1810635) (lf 6272640659568023879692) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 8560172052492199690288) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 109961766567966) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 1826976) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 9002812830075578630164) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 878301992559493136) (lf 11476885643) (lf 11476885643)) (node (lf 16040468647) (lf 131955086458956) (lf 16040468647) (lf 16040468647)) (node (lf 1062970472097464516) (lf 1826896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135039063399416036) (lf 1310800) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 792721505079378056) (lf 1144021518340046878) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 7852171315) (lf 7600959370658021179432) (lf 7852171315) (lf 7852171315)) (node (lf 778263) (lf 8707655911099364409352) (lf 778263) (lf 778263)) (node (lf 139104664576181) (lf 91264834273318) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550627467) (lf 131951059927056) (lf 12550627467) (lf 12550627467)) (node (lf 483381) (lf 1004379691844468744) (lf 483381) (lf 483381)) (node (lf 6510321741) (lf 792710503989641228) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678942) (lf 882803388868755506) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 139649252048936) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 1004399485067329574) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1098968479770247204) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 918841536568459288) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731369614) (lf 139654083887216) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 999912930287337614) (lf 630578719991365640) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 765702101975515172) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190661) (lf 1008913531129298998) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152566751396) (lf 8855274924974350483510) (lf 134152566751396) (lf 134152566751396)) (node (lf 2023623) (lf 720654015100207116) (lf 2023623) (lf 2023623)) (node (lf 2023655) (lf 8560081977201117233194) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910169) (lf 7084387473004291375120) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216705567) (lf 950350790235832332) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 882782498147827724) (lf 1827023) (lf 1827023)) (node (lf 3293455) (lf 12751339582) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869319544422404) (lf 3457393) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 113261912113206) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 950363986791481392) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241449) (lf 1098971778305130538) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892706443) (lf 13087801408) (lf 13892706443) (lf 13892706443)) (node (lf 11879653521) (lf 7600896314765679738910) (lf 11879653521) (lf 11879653521)) (node (lf 44535388905489) (lf 882793497022201864) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722499121) (lf 1044925280483213348) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 8265006138411358617658) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272217) (lf 1044923083876270092) (lf 15101272217) (lf 15101272217)) (node (lf 8389615675) (lf 1062942977796210730) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 8265069165716397735952) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 1004396184921784334) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 87970460336142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 15972810832) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 10846928731713944436742) (lf 6862945483724127797272) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 565315) (lf 116011631378500) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 792721505279934484) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3473791) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 892977) (lf 138551351017536) (lf 892977) (lf 892977)) (node (lf 44535388872717) (lf 122608297836606) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 104464342712382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015053) (lf 819744752982736926) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 7084387486198430908456) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 6494019600652427411464) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 129753378816036) (lf 16443662515) (lf 16443662515))) (node (node (lf 972865490711134356) (lf 7084234350616960499728) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138001528610987) (lf 7600977402648716738632) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 6494019602851450667020) (lf 1827019) (lf 1827019)) (node (lf 139105000128748) (lf 1062946276331094064) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 138549069316126) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 950356289404665892) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 9932570644) (lf 7449944167) (lf 7449944167))) (node (node (lf 42332338626571) (lf 918841536031588368) (lf 42332338626571) (lf 42332338626571)) (node (lf 12819194023) (lf 123159127523406) (lf 12819194023) (lf 12819194023)) (node (lf 8707854107422429315212) (lf 1071986467847127148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366860) (lf 1099008062188847212) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10134659219) (lf 918841537642201128) (lf 10134659219) (lf 10134659219)) (node (lf 7852204085) (lf 9297978767246163886132) (lf 7852204085) (lf 7852204085)) (node (lf 103367511432038938879508502) (lf 9127264264) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549813) (lf 882796791798988838) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777399830) (lf 6715371526736136437776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140533) (lf 1004399483054063624) (lf 8389140533) (lf 8389140533)) (node (lf 8389369933) (lf 8560081960708442816524) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 104458973855800) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 109963242962996) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503777927) (lf 1071979318001647654) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040680) (lf 91270202982438) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9961593089371192508422) (lf 1135014318682636312) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4362477609) (lf 7084306415907579953182) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 720654014831771656) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 93469494558756) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 900827140340645946) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 6272559594774731063308) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 96768432144426) (lf 17114783975) (lf 17114783975))) (node (node (lf 123708011454623) (lf 8855274904083629555728) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405471) (lf 116007872430092) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 1044912086343876620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522833) (lf 1062957271447371844) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 3178869) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 122607358312496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789159081) (lf 882802294725836848) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600770206283894702214) (lf 13826023502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 7527136360068471586846) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 10738532360) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 855774094523088932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546503) (lf 1008916280780783688) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813353) (lf 8855364999165921312826) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 10738565132) (lf 761931) (lf 761931)) (node (lf 17114833147) (lf 129753781469226) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368227) (lf 9372080975723843518480) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 1071979316391034894) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 130857453863016) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 12282306727) (lf 7379535382582227583000) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 127557510103144) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 738671706507608084) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 107213658325027) (lf 2885787659) (lf 2885787659)) (node (lf 7315169293) (lf 116561655005256) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939109294114947084) (lf 122608700489796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 107762877595716) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417976457) (lf 878307491057238046) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 7527136365566029725736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 8560054936911655288840) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 8560054953404329705510) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 100065222246416) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 8265069198701746569292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 7231889365801174908940) (lf 2056403) (lf 2056403)) (node (lf 139104597410012) (lf 8781695110963702595632) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 105564391079976) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 122606553006116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 747687708834709540) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787525) (lf 1144021517400522768) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583339) (lf 123159530176596) (lf 16040583339) (lf 16040583339)) (node (lf 61028197556239) (lf 15973638254) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 747687701855387684) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 1144021519011135528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171301) (lf 9298077846437966217268) (lf 7852171301) (lf 7852171301)) (node (lf 2023641) (lf 1044909887320621064) (lf 2023641) (lf 2023641)) (node (lf 139104664461493) (lf 1071947978161913894) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88521357615247) (lf 7379508356586416799760) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244535) (lf 1071979315988381704) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 96766418878476) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 655416) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 123157382692916) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 122606955659306) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 792727003643379754) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583834161) (lf 9297969747952281223198) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412361) (lf 8559928836122088685576) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 792723699739787300) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 1135014320964337722) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680295) (lf 9371810780636921724982) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 738678309214519308) (lf 6510288921) (lf 6510288921)) (node (lf 135256306680024) (lf 1062942977796014122) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 123708011454609) (lf 7600923328666862616592) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117047) (lf 1062965519932293132) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 9395896332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 127556503011396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (node (lf 401451) (lf 113262180548666) (lf 401451) (lf 401451)) (node (lf 1044953874296242312) (lf 1062972119417978928) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 1071953479075741744) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 14228676692) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607889) (lf 9371810767442782191646) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901283135817486237712) (lf 738665109437841416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192107185) (lf 8560172045895129923620) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 1080976073842098252) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 9372026955618059157562) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007699) (lf 738667308461096972) (lf 1007699) (lf 1007699)) (node (lf 17114816755) (lf 96762392412208) (lf 17114816755) (lf 17114816755))) (node (node (lf 3557105701) (lf 100065759117336) (lf 3557105701) (lf 3557105701)) (node (lf 4362592313) (lf 1062965520469164052) (lf 4362592313) (lf 4362592313)) (node (lf 1892547) (lf 93468018163726) (lf 1892547) (lf 1892547)) (lf 3162419))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 123155503644696) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624206496) (lf 122606956314666) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990851) (lf 882783597659455502) (lf 1990851) (lf 1990851))) (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 352269) (lf 139650460008506) (lf 352269) (lf 352269)) (node (lf 13758980235) (lf 1062965522482430002) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 11946688562) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 16912769148) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 6715425583125804515368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 90169080578056) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 1098968476817162276) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573028832560988168) (lf 1080987068958376032) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511056563710617616424) (lf 9371864829330008408128) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 104576584825608356753915930) (lf 8707601870102859120652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372081034555501134010) (lf 8707718983484380266544) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 100066161770526) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 134154579869812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 8707655917696434176020) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 878288798419763216) (lf 13624254603) (lf 13624254603)) (node (lf 16040468651) (lf 113263388508236) (lf 16040468651) (lf 16040468651)) (node (lf 121509793800333) (lf 130856044576848) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 129753110380624) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 720655664502898824) (lf 1080971123556745246) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579237) (lf 9298023796645367906344) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 7231916385199915925512) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 8560081975002093977638) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 113259361976336) (lf 10671579275) (lf 10671579275)) (node (lf 4362559541) (lf 9298167932724164952142) (lf 4362559541) (lf 4362559541)) (node (lf 9224371956932425629850) (lf 9002776796880513089548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884494345342271550) (lf 130853695766576) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 123156577386536) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 14161313828) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 90170691551268) (lf 16040911015) (lf 16040911015))) (node (node (lf 112159649513604) (lf 878304192119652376) (lf 112159649513604) (lf 112159649513604)) (node (lf 855780697633505422) (lf 138553498501216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929432590) (lf 6493884492663606050824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 91270471270436) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 878307492667850806) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 7379535399074901999670) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 8781695088973470040072) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 792726996664057898) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843072142) (lf 8264961079325340647440) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956063) (lf 122606285062156) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 855760900383555596) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 107764890763326) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 105565330604086) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 950357389721616432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145189) (lf 1044928582776586282) (lf 16175145189) (lf 16175145189))) (node (node (lf 13892722831) (lf 12483584058) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446929) (lf 8855256897381701435422) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434513) (lf 765699906710355976) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856716849) (lf 9002812838871671652388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 954870336271843392) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 8855446061760190873654) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368537) (lf 855771899526365196) (lf 14564368537) (lf 14564368537)) (node (lf 16376463576) (lf 8560172049193664806954) (lf 16376463576) (lf 16376463576))) (node (node (lf 8265006124671624741008) (lf 7600977371862391160848) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911309471) (lf 122606285078542) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709958062240) (lf 129751768203276) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408159) (lf 1071986461069115472) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 7084261376612771282968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624206496) (lf 14161281080) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 9530114062) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288637453) (lf 116561118134336) (lf 3288637453) (lf 3288637453)) (node (lf 8634004080183119200394) (lf 130856849883192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 129753110380600) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605734408) (lf 17047249022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816485367955) (lf 7084369471799921393704) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762089264516544363790356) (lf 8707610875103090622472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307817394325) (lf 1144052856904466556) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124557991190806554) (lf 9371900858127027437632) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056413) (lf 6494001588452941152268) (lf 2056413) (lf 2056413)) (node (lf 139105067245805) (lf 8707746005082144538672) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 116558836432926) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 1004393987374891044) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 97866467393556) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 878304191582781456) (lf 13624500363) (lf 13624500363)) (node (lf 12819243151) (lf 138552156323916) (lf 12819243151) (lf 12819243151)) (node (lf 990904631520952460) (lf 1062977069569114216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994218402152652) (lf 1062977066146562152) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 792721505079361672) (lf 878301994170105896) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 64324987412517) (lf 8265042157312772997160) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 96766150443016) (lf 974919) (lf 974919)) (node (lf 134706483601589) (lf 1044926379994841126) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 837756402512576650) (lf 138548129792016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389091381) (lf 116009215262728) (lf 8389091381) (lf 8389091381)) (node (lf 8389402717) (lf 7010555458514021908492) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443547838) (lf 11946033202) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 100067638165556) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 122606687027238) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 11007164452) (lf 1908841) (lf 1908841))) (node (node (lf 43432789794827) (lf 954870333587488792) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176731336846) (lf 139654889193596) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1071978770998050958) (lf 8559919828922833928200) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114718443) (lf 8560054952304818077732) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235077) (lf 1135014320695902262) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152566751380) (lf 9371783759039157452854) (lf 134152566751380) (lf 134152566751380)) (node (lf 1630359) (lf 639588118269378572) (lf 1630359) (lf 1630359)) (node (lf 2023607) (lf 8707655929791062081578) (lf 2023607) (lf 2023607))) (node (node (lf 123705863954585) (lf 7379535378184181071888) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216672799) (lf 950356287794053132) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 8560172032700990390284) (lf 2089183) (lf 2089183)) (node (lf 3326223) (lf 127556100358206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 116560447045686) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 1004407182319927344) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 11409817642) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 13423108168) (lf 10671480967) (lf 10671480967)) (node (lf 16174686377) (lf 8264979101420431556638) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 87970057682952) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1062939679261130788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282175639) (lf 1144021520621748288) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 8855301948771138011194) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777865) (lf 1062937482385784844) (lf 1777865) (lf 1777865)) (node (lf 8523833459) (lf 11409162282) (lf 8523833459) (lf 8523833459))) (node (node (lf 352291) (lf 8855364976076177129488) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 1004399483456716814) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 1071944681774759950) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 16375513168) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 10847144912192706764834) (lf 7084306412609045069848) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1614019) (lf 122608701145156) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1062937482922655764) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 3506559) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315267597) (lf 139650862661696) (lf 7315267597) (lf 7315267597)) (node (lf 59928551661581) (lf 1062972120357503038) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389533805) (lf 1062953976402378814) (lf 8389533805) (lf 8389533805))) (node (node (lf 88520417992841) (lf 878301993499017246) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213598867) (lf 7379535391378320605224) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 765686707202113544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 130852890460196) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 86871082516496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 8265060189303468556360) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 6567806579146423091212) (lf 2056415) (lf 2056415)) (node (lf 139105000128732) (lf 1071953475720052784) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 98967321215016) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 1004399484933111844) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 107762072190996) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 1008913528579162128) (lf 5167521805) (lf 5167521805)) (node (lf 11476983951) (lf 131955220676686) (lf 11476983951) (lf 11476983951)) (node (lf 1062970472097415308) (lf 1099008065611399276) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 15839002732) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 954870334661230632) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864357) (lf 7600923348458071916596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 7231979435594699227144) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 107763280150566) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777399822) (lf 6862945479326081286160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1024065) (lf 122604673761288) (lf 1024065) (lf 1024065)) (node (lf 15101305045) (lf 8707655913298387664908) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 12751192120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 112162266251316) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 14966636582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 91270203179046) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365067) (lf 1144021517937393688) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288670225) (lf 7379454321087469649950) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412365) (lf 6051171642093026263048) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 792723698129174564) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 918841538850160698) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930803) (lf 8265006136212335362102) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385289) (lf 6493920523659648335884) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 882798990016839722) (lf 17114783927) (lf 17114783927))) (node (node (lf 106113677861009) (lf 9297996761853464100880) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117051) (lf 1004407179904008204) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 1062926485121794060) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 1098986069003206724) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370119) (lf 3195253) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550758539) (lf 105565599039546) (lf 12550758539) (lf 12550758539)) (node (lf 1044945627757707400) (lf 1044951123838697520) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638012073) (lf 96767761317936) (lf 15638012073) (lf 15638012073))) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 7600923336363444011038) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750363153) (lf 6125057697579801018376) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488242360368) (lf 8707718976887310499876) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282224791) (lf 1135017070347386952) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813337) (lf 9371873833230728282170) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007709) (lf 6125057699778824273932) (lf 1007709) (lf 1007709)) (node (lf 16980599027) (lf 130853293113386) (lf 16980599027) (lf 16980599027))) (node (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 14966439950) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 90169483231246) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 130857722298476) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 7379562404179991855128) (lf 11342766215) (lf 11342766215)) (node (lf 46734412161093) (lf 129756533358700) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 9002749779680795328532) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 138551552344099) (lf 2885804043) (lf 2885804043)) (node (lf 892941) (lf 123158724870216) (lf 892941) (lf 892941)) (node (lf 130305886871749) (lf 1062965523690389572) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1062957274937262148) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 97316510998665) (lf 900827138461597726) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061900174174208146) (lf 7600923341861002149928) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 8707628889501600137224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 8707628905994274553894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080595987) (lf 102264245534736) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078618) (lf 8855365009061525962828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 765688907835981836) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 127555160834096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 109962437656616) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 1044957720103157796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 765702107344224292) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174300680324) (lf 10939990040) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040419471) (lf 131955623329876) (lf 16040419471) (lf 16040419471)) (node (lf 61028197523471) (lf 15973736558) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503521126143666995278) (lf 747687703466000420) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220629) (lf 878301994975412276) (lf 1220629) (lf 1220629)) (node (lf 7852171285) (lf 8265069185507607035956) (lf 7852171285) (lf 7852171285)) (node (lf 1777815) (lf 1062924286098538504) (lf 1777815) (lf 1777815)) (node (lf 139104664330421) (lf 11140726822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014166282383) (lf 7600869285471334072336) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244511) (lf 14966390792) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 76971183112204) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 15570108472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 1062965521945559082) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 801734202898137130) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956871) (lf 12080930868) (lf 9731956871) (lf 9731956871)) (node (lf 7583703057) (lf 6863008537417445982238) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434569) (lf 78074452492296) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 8560081973902582349860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087250813060) (lf 1144021520219095098) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 9298059833138968330294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 747685508469276684) (lf 5973286937) (lf 5973286937)) (node (lf 16510779624) (lf 1071950177184972842) (lf 16510779624) (lf 16510779624))) (node (node (lf 864779649745617040) (lf 8265006115321614434320) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575583) (lf 1062972117002059788) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961569) (lf 8707908114877520871436) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473689) (lf 129755526299716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288686605) (lf 116560715481146) (lf 3288686605) (lf 3288686605)) (node (lf 1663051) (lf 1071972721602969648) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1098975076840013872) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 15033983072) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080969475564830864) (lf 8265069173412979130398) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 696403) (lf 7231862342004387381256) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 107763145932836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 1135019269370642508) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 7600959383852160712768) (lf 35737953542185) (lf 35737953542185)) (node (lf 679963) (lf 7010501415318493364236) (lf 679963) (lf 679963)) (node (lf 17114816747) (lf 1044931877552980016) (lf 17114816747) (lf 17114816747))) (node (node (lf 2751766533) (lf 102264782405656) (lf 2751766533) (lf 2751766533)) (node (lf 4362592305) (lf 116009483894820) (lf 4362592305) (lf 4362592305)) (node (lf 1892515) (lf 792711605111881742) (lf 1892515) (lf 1892515)) (lf 3195187))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810740302977712260) (lf 131951596797976) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953567408) (lf 116010289201200) (lf 12953567408) (lf 12953567408)) (node (lf 1990819) (lf 1044913185855504398) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 892971) (lf 109964048269376) (lf 892971) (lf 892971)) (node (lf 15772278987) (lf 122608297689144) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 104464342564920) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 16912449603) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619602099) (lf 7600869298665473605672) (lf 102816619602099) (lf 102816619602099)) (node (lf 1744981) (lf 6272640657369000624136) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 11006509092) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10330573028832560971784) (lf 1144037463741677664) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1531963) (lf 8265069192104676802624) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 8781388846397831544844) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 104465416306736) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 102265185058846) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 134155385176180) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 96766955749396) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 878294295977984016) (lf 10403045515) (lf 10403045515)) (node (lf 12819243175) (lf 116561923440716) (lf 12819243175) (lf 12819243175)) (node (lf 130305886822541) (lf 130856849883216) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 130852622024784) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 792713258540826760) (lf 1134996726899245086) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3557187621) (lf 9371810772940340330536) (lf 3557187621) (lf 3557187621)) (node (lf 974931) (lf 792708306576998408) (lf 974931) (lf 974931)) (node (lf 16443662517) (lf 96768163708966) (lf 16443662517) (lf 16443662517))) (node (node (lf 12550660251) (lf 116557896908816) (lf 12550660251) (lf 12550660251)) (node (lf 532539) (lf 9371954909019137376334) (lf 532539) (lf 532539)) (node (lf 1810525) (lf 93467883945996) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 134152230699056) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 131952670539816) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302181895) (lf 14966620196) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 1044925284241702948) (lf 16577781927) (lf 16577781927))) (node (node (lf 112159850864772) (lf 878307490654584856) (lf 112159850864772) (lf 112159850864772)) (node (lf 1071961176731369638) (lf 139653010145376) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644899552838074382) (lf 630578718380752904) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 6494019616045590200356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108257235091) (lf 900827140072210486) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 7600896327959819272246) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023647) (lf 127552476479496) (lf 2023647) (lf 2023647)) (node (lf 2023667) (lf 7231916403891613597738) (lf 2023667) (lf 2023667))) (node (node (lf 8191210140077751713934) (lf 9297978747454954586128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 950349690724188172) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 8707718963693170966540) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 1044939574134571070) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (node (lf 792726454291169416) (lf 109963377180726) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485877768) (lf 116010288349232) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 1062942981286101034) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480971) (lf 13087752250) (lf 10671480971) (lf 10671480971)) (node (lf 11216124835161333628944) (lf 9371765731446508404766) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750395977) (lf 792721504474628104) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 97867541135396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 1008913531800387648) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 9371954895824997842998) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272265) (lf 882793497290637324) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 107763548586026) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453030032) (lf 8265060158517142978576) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200551866551) (lf 1004392886386851854) (lf 140200551866551) (lf 140200551866551)) (node (lf 843877) (lf 765699907113009166) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 1099008059235991632) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 6641584554839210524696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953452704) (lf 14966587448) (lf 12953452704) (lf 12953452704)) (node (lf 7852597349) (lf 129751902421006) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267621) (lf 123158187999296) (lf 7315267621) (lf 7315267621)) (node (lf 1679437) (lf 1826872) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 134151156957240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 878294296917508126) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 7600878305864728363048) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632852) (lf 8781397851398063046664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 8781713118765142343716) (lf 16577896691) (lf 16577896691))) (node (node (lf 720660063086346376) (lf 83572547584016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 9371954901322555981888) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 747674509326467084) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 107763951239216) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 123155906297886) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 950352990869733412) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 81369229623316) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 878307490117713936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583345) (lf 139651667968076) (lf 16040583345) (lf 16040583345)) (node (lf 1062962225558880396) (lf 1071984269629177960) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135039063399416012) (lf 15570567272) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 3825639461) (lf 9298059825442386935848) (lf 3825639461) (lf 3825639461)) (node (lf 581655) (lf 1044909887320424456) (lf 581655) (lf 581655)) (node (lf 16980549861) (lf 11140530214) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 1024059) (lf 1004392885984198664) (lf 1024059) (lf 1024059)) (node (lf 6241820749) (lf 7231916387398939181068) (lf 6241820749) (lf 6241820749)) (node (lf 1148555359906676926) (lf 129754318340146) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 57728186064937) (lf 102266661453876) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503843527) (lf 1044957720237375526) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 765703206855852070) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789794823) (lf 1008913529116033048) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176328683662) (lf 6641584558137745408030) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1071978770998018190) (lf 8707493781512778776584) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 8707628904894762926116) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136316053) (lf 1144021519950659638) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 7527136373262611120182) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023575) (lf 8707502790911056789516) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 8781442906086034505770) (lf 17114783987) (lf 17114783987))) (node (node (lf 106113677910161) (lf 7600896307069098344464) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405495) (lf 1004399483322499084) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826975) (lf 8707745985290935238668) (lf 1826975) (lf 1826975)) (node (lf 3375377) (lf 129755123646526) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044931881915957384) (lf 131953610063926) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595131529) (lf 950367285326413872) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 96767761121328) (lf 16175145161) (lf 16175145161))) (node (node (lf 13892706439) (lf 13423370312) (lf 13892706439) (lf 13892706439)) (node (lf 12953460881) (lf 8855274911780210950174) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 1062937482117349384) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 1098968476816965668) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546515) (lf 918844288233209928) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 9371810782835944980538) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 1071944681640542220) (lf 14564270233) (lf 14564270233)) (node (lf 8523833451) (lf 8707908131370195288106) (lf 8523833451) (lf 8523833451))) (node (node (lf 417827) (lf 8855446040869469945872) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 122605076414478) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 10738581518) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 8781713156148537688168) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 9297969744653746339864) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 14161281104) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 10738630676) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 3539327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 303117) (lf 112163608428616) (lf 303117) (lf 303117)) (node (lf 100344827939109294114947140) (lf 14966833214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 1071961175657136190) (lf 7584194637) (lf 7584194637))) (node (node (lf 97316511015049) (lf 878304192522305566) (lf 97316511015049) (lf 97316511015049)) (node (lf 6863008549520194945170) (lf 9371783751342576058408) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 7231889363602151653384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699))) (node (node (lf 972865490711134344) (lf 92368640737296) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001260109995) (lf 8855355999663247949896) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 765688906225369100) (lf 1826971) (lf 1826971)) (node (lf 139105000063196) (lf 11811815472) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 100066832859176) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840311429) (lf 122606552809508) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 1062930883168305172) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797105876965343236) (lf 1080971122617221136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040419495) (lf 138552290541646) (lf 16040419495) (lf 16040419495)) (node (lf 61028331806791) (lf 15839420524) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 6272640672762163413028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 1080971124227833896) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 7600959377255090946100) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 8707745983091911983112) (lf 1827033) (lf 1827033)) (node (lf 16443547829) (lf 1044926379995037734) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777367054) (lf 7084306408210998558736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1024053) (lf 1044957718224109576) (lf 1024053) (lf 1024053)) (node (lf 15101305037) (lf 8781442889593360089100) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 129749620490296) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 113261777895476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 1004399485335765034) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1062940782262845478) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956875) (lf 13087522846) (lf 9731956875) (lf 9731956875)) (node (lf 7583703081) (lf 7600815249972386922526) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 6124958618387998687240) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 7010555471708161441828) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954862087250813074) (lf 954870335869190202) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772796967) (lf 8855301946572114755638) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 8707529812508821061644) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 93463857528874) (lf 16577781943) (lf 16577781943))) (node (node (lf 123705863905425) (lf 9371783738148436525072) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575607) (lf 950367282910494732) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1071933684510752780) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375385) (lf 13153992772) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261111943) (lf 3277173) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772115115) (lf 109963645616186) (lf 15772115115) (lf 15772115115)) (node (lf 8560262138234951729288) (lf 1044957720908464176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 1044931881311469616) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9346855575561) (lf 14228414548) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607913) (lf 8265006123018195828766) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843385361) (lf 6272631650169745866760) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312604388730732592) (lf 104464611000356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159239) (lf 1144024269602144328) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 8855446063959214129210) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 6272631652368769122316) (lf 761883) (lf 761883)) (node (lf 16980599019) (lf 801737494453698608) (lf 16980599019) (lf 16980599019))) (node (node (lf 1466531) (lf 92369177608216) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751548574) (lf 116009215361044) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925351) (lf 7010510423617259749390) (lf 1925351) (lf 1925351)) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 7822320290746845429784) (lf 15503532199) (lf 15503532199)) (node (lf 55530505183301) (lf 129757338665068) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443580645) (lf 90169885884436) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 878285499884830736) (lf 9597722763) (lf 9597722763)) (node (lf 11879669927) (lf 131954818023496) (lf 11879669927) (lf 11879669927)) (node (lf 112713566560397) (lf 14161576004) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1071964474192019524) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97317584773261) (lf 918841536971112478) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929061901273685835922) (lf 7822284270745919422504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 8781415865796572561416) (lf 729159) (lf 729159)) (node (lf 13724936101522781798452) (lf 93469628776486) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080595979) (lf 105562780467216) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998013082) (lf 8855446073854818779212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 8560054939110678544396) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 8781713125362212110384) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 112161460944936) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 1062965521542905892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 792723705108496420) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 13087473688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583335) (lf 138552693194836) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465414) (lf 720652915320127496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 8560036937906308562980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 878307492533633076) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 9298086853637220974644) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 1071931485487497224) (lf 1728711) (lf 1728711)) (node (lf 9298262528114529304756) (lf 8707908129171172032550) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191075032088930599054) (lf 8264952072126085890064) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956091) (lf 1004380791624548364) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353229) (lf 1044912086343680012) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 1099008059235991608) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209157) (lf 3211625) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104447402121) (lf 138550545711156) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 1071979318270083114) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 93469226237994) (lf 15638257865) (lf 15638257865))) (node (node (lf 113809185431687) (lf 13087703092) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 7084369466302363254814) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 666607515399782408) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946225) (lf 8707655926492527198244) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 9298077847537477845046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272277) (lf 765699906978791436) (lf 15101272277) (lf 15101272277)) (node (lf 16510779608) (lf 11408965674) (lf 16510779608) (lf 16510779608))) (node (node (lf 1008894837821472912) (lf 7527172381168909221904) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114341567) (lf 1098994316951322636) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095064) (lf 127552744914956) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490073) (lf 1062977062656868432) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315267627) (lf 123157785346106) (lf 7315267627) (lf 7315267627)) (node (lf 5302231115) (lf 1071979318672736304) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 11812470832) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 16107462768) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 9371873817837565493278) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 8560027915313891016712) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 1044925280483409956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330428896601853558792) (lf 1144026468625399884) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 8265042170506912530496) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007691) (lf 7231862344203410636812) (lf 1007691) (lf 1007691)) (node (lf 17114816699) (lf 1062946276330897456) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274414891845003001860) (lf 105563317338136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543153) (lf 122606553661476) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 8707655914397899292686) (lf 1990891) (lf 1990891)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p35171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x405c89151738b9e0fb48034519829e1462865d03f21950cde19b81808ba7156427985d2a2e3038c814516f8a061692865c3e3073a0e7c18990caa2db18fc33b516b89ea45a60318d40a2cf3fe401051658eea1e528b1c52d08cd45863a6875ea2bf1da4866515d85de101a8adc52f03014566151839ea2af018c0c051558d361ddc3c851538c4608228a7c5cf229d44ee3b4913b1ffd45462ac84f50ba9453e1e99006a29b16f428c510581ca40a242ac0e103cd1f8e4078813111a215c3f18855220a06ca8a5c58f0b461e628a4c1450041427627f909ca18f431c0b0885903661fb640b87eca28f0c1c3a683e306d145162db85e0a287168c3ca514186763b9a400c87d100144fe42887db90fa1f6a89ec74b0e8e182a85ec88d217944ee0cc90cca2731de43ca513787d20bfc1ce5135901e204c44688570fc621540d985770bad4296852888aa267173c1f49006a263173c851c3e9214544be2e683e10382168c3d650f1a1e21f8a896c77d0ef6182a895c03902a644a600c80c4a24f140c3bd8718a24b187433b51238b9a1dfc1f687b2a243038c265511f89fe16ec28c511d89fe146228ac4270a29446e24084aca233059486151178c3a1aaa88ace8707fe39c2889c4ff0a29444642b8854a21f19f437c8212a21b04dc18b5011a022060a885c1612185025e2e683f50d921ec204ac0950012025a884c5cd07ea1eb2883c5b90f2942c633290b0a20b148c2eb51038d9a1b4430551018e4e1cdc30550ff856e0e6287ec6c90f5543ee1838398a1f30c1c1ce50f78d7e1b0c30550f58ae2064a879c37506b943be2e290eea1e3223442650bd8b8a42f2877c5d7109a223485ec7e3111642f2876c571215d43ae0d280d5037d42fe2ab84fd217d201640b8804a1d3215442b8812a1a316a486850e78ada19bc3b150e587a21022871c76920024334870c84d21bf223444550dd8cde1c2a86dc77921b316fc3528796a1af1d340ba90d5860e0da2869c5c50e8a0f0c3d050d1827e4302867c18506620602866c5c50e8a0f343d050cb84ee182a864c3e502ea401a863c55b0bad42de2e490b6a18b112423c4885910e2212861c5c7077a06840d9483d907a208e4438822a16b15c485a483f90fa20fa860c4fd0aa6143c81a9000a17f143c0c187d9907a221c3ec50bd836614c43d050bb87d61eb285cc77f0e9217341ea87aca16f15a485450b5839605a40c950b38c721eaa818d031110942c63a485cd0cb2182c3be86bf0f5542be0b68192a15b13fc39a86870c1542ae391872f0c151fae42b87eaa15316e42f150a78fc64296446880ea14705a4803448b8356122c2d246b38b921aca850c74910cb1ce4404c5630ebd1fc62dd84270a2d192603487f110fe1efa323c6490c8e1542403c77f0fdf1d543d6405983e6192402c47df807203122f3c8570fbd08562a684728427187435641ff822602f2063c0ab0b49030e061800b018d07a62b887490ec100060f48807101221fc43287f10fde085410985e7000207fa84fc1f7026e0d1482a509d8b6a146284dc74d213315b433a8760a12f16947fc849f0189207e425881ea12b128425485a4a127112c23c50918072054a847c6350cad416e051905aa11b12942d2508b8c76182a844c44d0041421e209850908451d9630f867680b30164114475d8eba14ec3b250858cfa1aaa841c1ab03520082840c3d107311ede3f887b7100e0e1283fc5bf0f291ed63da8006a0fb06a41ce507b83d60d5c18147b98f72001a83cc6290d5541de01d84a70189419683282e6888310542538440884b104c30c8509084941d6251849d0b491fee43f87fa8fc306143dec7bd0fc11e6e2cf84b08f271e4c2c6879aa0e710542205071807e0d32837c0590aa141b631c867690ef219443b505383e2414a835c87f0fe141a60f880430c5e0832833c67f0d021692832c7f110fe1fe2831c1f10c5a1c4c107800d063541863c48720a0bf1054021862f0879417620a80430c5e10fa82dc68304f1416634186ac8ffb1fcc23dc8810ff900160f7823d06ae11ec0028304896b14f41b644af896a162c2575057890a12c243dc56f08f11f1e3e3881b90f6206a82ac71306391a360f880430c5e082a056c68d015a09e2829c62d0e260c74006820e8d6716d42af85e08d5f1abc2f786b2a0a307b40258216a09f22343f1504d87f63f2a825c0490c6a085a413c86d104d41262e485670bc1411e11c822d19fd41162e485690bc5409e2e49026a087172c812446d814602f2235c46d08d61542820c6870dad40fe3c187810c1540f680681c720770694010447b8c6a086223ac47b0a7211d2343c6870d0a169281cc56f032940de2b78196a06b213c819c887107940c6443884ea05f1224268502d83b228a2815c14f032914ae298852b0f4140a62e58449204f120426550258892133a811c4490b92132a810c77f0f5d407e2e485b70bbd40763bc8798a037120425550198b9a1d543bf87b3202f0af41cf50158efe1c5c18e5013830a40463f1888d0fad403e2b8819687371e840ccc7eb10ae22520c7c1990a7a063a1ccc39b0b460e62806c16f0346071a805c69f0d4e182a804c3a714fd401e0d381c0a00b022c23b500387823ffa800c5c10aa616a42eb4fff82ca06ca7fec5c109f2156c2ed4ffb8ab6174a7fcc0a1014a16927fbc039017d) (ReplayFast.packedGroup 6 0x145a860c0530aa110ce2199112a177090474550ad849239ba825c13d0a35411e31286270eb6152c238503d8b6a177a816c171004140ae26b86932033125c25f88311055223639290ac910f170c91448818ae242ea43fc5c122691f8e2e087e290fb173c81e48758b524302436c3e32031219e2e0915090c708dc823485d847e412a42dc5652055176e0e6902c836b171c0da43058b82176a0f7c1ef06090c0e0f78302842f07ac10b442188261082211c413084513062e184c08a1f13f4287450b89fa142a2ecc5c10bb11e862e287a08373171c0dc41b18b8e06c20dbc5c7036d1e8e2e287a28f3f17143cf47a78b8a1e9a263c5c3098d13162e184c4897f170c25f44c38b86130a423c881108d1ee644087b89097220443a4819910220623e8c86d0fa114ce43e8532908b221c422482d910e20b22c2c88d0b0920364068866909320344314821901a20823e5c84b0f951f0e42587c28f6b21fc3da45eb90ba17aa423c85b0bd516164238584908b21242c24533908a14ca8d4c771034246a291fc635043307ac10c45d38b82174a91ec1650367171c0d9523b8ab617562e085d48a2b15842dd8514a47305a40e047a58b8a1e92801c5c7200542ce2e690b2a3db15c48f6510d83ee4432212c02d084941560fb9054a0a70d0c82950638686418a810c5cd204140be2e5902ea02b07dc80a420f83e2083a106c1f1041910e620a8438887f105421f47198a061c6209dc505027508260f88208841707c4105420783e2081a114c1f3045117862e485e08a3b13fc28e451789fe145a28dc4ff0a35123620c848c8877105421d443d882a10f2265c5cb099517962e485e488ab105c22a427983ea09e2266c5cb099913262e584c8899f172c26744d18b9613423d9c5cd0f651eae2e687aa8f5f17343d7431d83ee0c7218fc1f7063d0c6e0fb831a862f07dc18b431983ee0c6291bc16d201d07162e781c4837f173c0df41c18b9e07020e1c5cf03851eb62e687ac8f6317343d852358ace215a8d2c3e5234948ce3b991baa2fb0f6c8be51278e9e449a82dc1f520b502b60fa80aca463159c80f500d8b9e4032917c77d0ef61b0c85891010eb948b60ba83ef038f173c0e3522b89da1a4c7f4522983621604260522782c63fee2ad85c1030a44fc7fd52258ab640043f08858a44715b4337875aa443089c325521f80620232859c753216548762e584490aa145163278466a1d7173c87548578b924512417c857105d205e40b88889047208c416521b8e92036a8a3c16d228d48660b68194a1771d243af87630e4e42c206dc5cd0efe42ea06ac0d501b6008290bc3072329175e2e085d6a42b153423c521385e6079a908c1cd219146660a79198a41f171c0b081b2a41b136c8ef515383e2454a8bbc73122ed482e8528400a4131ddc3ba860a904b21f441251cfa39e1d728fec6a123f9481e2ae8184a40b1ad416352038e6646d2900c77321b147fe2dc9180a287163c8a151fd8d36182a8fdc77323cd222e44685c511161e82854c5c92151479e2e686c923cd43f62e690fca3f31dcc8fbc5cd0e9243f28fac74d23e71ccc3af51f18ee217141e487450f4143be87791ef8a4614841cd51ed8e9a1d8a8f5c7330eb947a60e481690b9e0bcc070812b037e01b403c81a3207544862e78449224114662b285188fdf173c1f987eea3cf0fd43d750258b9e40928f2c0bb0041409607890248a1b13f428645e38b9e16e42b581cd0bc5177e2e485dea14f171c85351e38d6a410a8f0c8690de9477e2228466a29b158c8a651dd86ee0b8420051db8ae21d7a8ecc1f10695475e3b1863d0aa121063a4875e8f770d2c420834c800f001c42587baa18f171c863519d860e0f8c8e381a90356467228cc73d0a31475630e860aa3a705840c151d1835612142d251cf8df21e4a7ffc5c7079a3ffa403c5cd100d343e1298d04908300fc105481790ae21023e9c8170fa5340e6a28d030466343a418c88d106147363bc91cb8e661e528e4c6390dad471e3bc90f8830f00c405e417f830e148c0bf50a38b92073485151c58b9a47128a6c4ff2299145627f85148fe313fc3f851c58d921eba435c86d10d5470e29e854f0ebd47063a586590eb546fe3bc83eb237546f63bc83ed237717343a487aca00f0f940ba9006a36b1e4c8da875ea29b1cc48a65007834e173c8038855038d1ffe3ff888d2373203c200451989fe16f428c51af82d2173c0e481bf032e064c06a91aea36f00d41a851b58d421a6c89e51b38e9a46940ba82b506d946c62df8796a35f05148c851ad8b7e1e628d5c4ff0a3146a61e5839b8b8a0e6a8d3c151029200828d2c5cf02ea069c0e351a38b7a1e628d0c2f1080d467e24085a4a33b05b41b283690a7646441128195029600828bac5c10b5a1da48ba436787320a7c1b2c3650a9e0d9a8cdc161217d0e6e1cd81b2a2fb1d548be519982da465e2b28192a2fb17348be51958b1a163c1ce50c98b9e4322403c3e7100d429e0d990a70801464e0439036a32301e40368020a31f0bec207480b910e202a8c6c4fd083a142a8c5c88d0ffd46263669184a30f1114421c88d108614ca8c2c74f0ea6182a8c1c583219946062e485670bbd205640b8814a2ff224c41ac86d106945f63b987aca2f7018c0c251798e7a45de2de8794a277171c1e6913aa2eb1e8487085d6a02f)) (q (ReplayFast.packedGroup 6 0xa0414b8d92a81f503c6bc82851d8d503e13d82911aed3d466dc82851ea1503601f940b8c5a083a8cdc5a9233550261e38b02a0230584808920ea80f018c7fd54058aea175aa01c63d0c761542a00c5a90a1d4f7636984cca283187c9ee4fb185020a2c7a94f179e2e0cac8a04f179f623c5a9ffc6a50181222e44585d4a7fb18a4107418382c6060a286c41d0a194fee2bb857507353ec61938fb0900b201444b4d4b9a96334c0818de8a7f313e42ec53f7a77211c29fac73b0f254fce352901aa42f0f3c90b53f18e9a439a445c88b109905762df86a50955055e0ae800d02ad4fbe2b6866f08e14fb60ef93eb85f6101a917c7490f5a48bc3d853e986260c1c39f53e78016023a9f2c56922c145660d3915923494f8e17781dea7c300ec05e53df815200829eec61d0f254f6e1548406a7b30bd420353d78c3a1d729eac3e124654f4e07884d0a7a30f6486b53cd879e4f329e7c68320f14f363a690bf060e1d841b2834d069600fc311825904154f2e3658708a7931d549d853c7a5b613129e2c58b0bbd4f0e399840727834eec3c953bfa0024ef695d884ca7771bfc3ae53b9806e41ca9dbc4190b494ed61e78406a7670bdc20353b18d921ec29d7c3d5275b1b2481053ab80ca042a9d4c2f126e94e9e42c87d302154e9617893a387a2101a9d0c5a90ba94e7e36384c8a73b43c4800539b87be1eba9ccc66b0eb94e5e37a82d1080d4e5632686f4a7270f7c36a87b0a7231d3442083db0ec61eb43d887370c7244b29c7c7ad0f6221043b1877d0ef618e430f860aa71b44b43d5538b878e0684426904f247942fe29e853b079e43527ffc161027e0dd40c190bf0fae15dc8278ffea713200c40087eb230722448c15387834e471a9c2c1a107961dc487753838076083a336c6630cda182a9c0c21d04cd4dfe312867d0c150d9e1e7830706ce101a986c0cb261a130a9bec6750ec54dee13b839e86bf21443ed884d2316058c0c18185027a01741a6826f05fe08441af537985d2101a9bbc3db225a1eb297dc1a125f54dd61eb8406a6e7090c7c1522780c2489a9b8c0610b5a489a9b7cf8f0a12389a9b6c627087903a60d280e9037d115622a8550a5cb0594972536b8196211a9b4c82f112916163b58584a6cf05948af87450a66224219acdbd066a36029adc6a726b54d963158438a6c7027c05e53618efe1eca9afc16d032d4d7622484c8a6b71d7c3a3874b201648243c853598afe126a9abd1110bb14d5623f8584a6a71d1c38c41918a76153c0c8443b807a10ea9a8c54f03254d3e2d084b0a69b19c48f5534b807a18ac21f5349819606d29a3c44524b14d162b893438ce21d8a942c5a90aa6139c20e9284a683037c010533f8ce21d7299ec43f0c4e12c299dc1c701db039c0768020a67312049465337a63e153c3b153358e921d8a999c6cb099d4cc610e805aa65f1dcc996c7490f554cae0b49329810a065a993c3130e314c960f18169263d4c8e29c854d03294c86335860aa63f15c40ca531d8c5e41ca98dcea31caa08cc72253198a9e065a98bc83510a54c560b48196a627135492c5311878e068491e530f8d6e1314261852f261b16040d8530ba1be20c43b486b70f3e14b426253098da21b3485553078cfa1ab2982c6710e621d72981c54b09a14c061f981c0a5ff20d444987a4a5fb1ad43cf52fb8796483a97cc03d0879205e40b878aa5ef1b2c26452f5897e45fc3cf52f38a9e0702978c445019620cc4128466a2b711a4233850922b54bbe2d8813f0e3a143a976c73122254bae2cf84b2a5d3158439a842d22254b9e3aa83f30f6544263b99108a5cb068493952e3809a023a970c3f525bf1dfc3d652dd8f5a1eac1dc86b5036e130c96dc8350fd14b6690485a4a5af1da43cf52d58a961d8a969c64d08ed4b4601b8031095d4b3e01e843ea36f00cc8db52cd807202f2965c4830c154b261f79266a58f4b0c962d00b0f314b0e3a8830b0e314b062bf879ea57f160c3d052bd84ea0e7a95dd04f21be460e8c18ffea5731d541f887aca07b157c81e52b78afa06c295ac1a7038d20f6234850b907a142a419c7e71066221a959c3cd252a4332958c52f08c94abe009808ea55b1a4437952ab8892132a954d1c124121e52953c16306ea0612952c4850959211e22284c08ca7194c423885ea54700dc21d52a18c4a1aaa94fc4830b494a7604f80c4a53715a42f252998b724a4a816c17720594a5e2b48856a52b22543f581b6a52715a42ef529181ca1332947c0e502554a3636584cca5171da43c5528781124a1a944d0e10bad4a1e2b6867521894a162869033109e1752411c4631046125a941c16f00414a063b487a0a4ff1a4c379527d87ea48ca93dc74124f319343b052778902132293ac445098949ce3b883c7073549c62c084c0a06b175481a850ea4df05bc09d526d8a3a417c1a845eb8ee61eba003c0070bd549ae3aa87aca4d3086c166526784360db2932c0a30189498e3da87d4a4c31a2413c525da4ba061292fc0430c5e083a92ec7db10a20c1292dc6c70ee61eaa92cc47f097d495e1838364a4ab03848d252538902132a3ecc7d90a19494610d8364a49f15b433a8477249b152c3b0524b8d6e12fa924c67508e9491e3108438a48b1d343b0524385d6049a920c44908e1489e1bd9226a45318943ae51518e361e2a89ac033006e) (q (ReplayFast.packedGroup 6 0x416c62c5535852231b2a82c2b907412f3ea828bcf05162f22a82c297052230d2a5fd5072a0a0fe4a5f94f92a672f8c14b8c46a9f3165c2ca94e1024253a41a094f8aa5317242e7952903c554c63119530a9d317242a485cf0a6e53a2a98c2652a3954be2a385370ec1547601a820a84bf097ca8e552d8b2a165c15d83a0a9f353e4a95c2a10741546614b9518a9f3151c2e685490b9e53e2a94c08503c152fea5f8c96aa4f17dc3565519853a3102a82cbc52a0a303ca8c83fb1821546614282a1180952fe1fd8c8e976f52fc5db8243187952fe122951898d329b453e83c915812ed61a3875e976711fc3b494be975f2ed45d78c35048e2eca5d7c24d04822eba5dacc69186e090c5da5525986a2ecc1258c76aa4718fc114552180a20134164551f8b9e28a2a84c0cb17c953ee2e685cf2a12547ca7f8afba9f62beaa8fd5090b9a173c56f8b5b16870f2c5a14c4baa3e31a461a822f1895547ea8f8c2d04823132a8fc235045a30daa8ec63f2a370144114551984a22ebaa8bc403185554562a3854906d92ec65d88c4b176608c461a4bb1976208b411b8bae97632ec41218c2ca1f3165c2ca90f8aa2700cc048551186861d82972c74525c9321e63683ff190d543e1fe83fb18d1329e35b84e1194d32f635b8cbcaa1b16b49c2550b8e1a1c7aa84c5cf2a122b761e283c3077e2b72a84c5cd0b9e54245a683bd15cd54262e685cf07760f045785507991e0ffc641550598120ffc60755038b524e12a80c3cb164d53fe1e683c915d153f602494eea9f70f1c5b754f987ee0a9c1b554f78b92173c09081e2a9eb1c34181421980920862a79c359191953c607a80be96c7012ca774aff8b9617342e78b6315fe0f245704b638b9617341e583c716c52d1e2e585cd16ea0f345a34b17878a2c5aa77c637042d53b636c94caa9d7012c31a8216a9d306540f054e78bb20c142b9851f098153963378478a9c71d8c3af8659220152f639c94bca743154c9d054e18b92173c0f154df81962c3aa6ecb21163a135458d54db842e536632a94d790921fda3e3c7c7191231a41228c36a71315ac2f0436382ca0f349c483629a4715c43b147c78f8e31dc1248c348f8f09041278c3c816f09141258d22805700ac21087c7016d535682f843d006e09c2212c02708ba109403488210f8950ae1ee942aa9a7111426d84c0a857073ca1554d181e24692a67c2ef03aa1012a66c713063551ce018810f28e52e4e27684e109e62e4aa65c67d0d514bb62b185bd25d94b662df92d890e320a443884670dea110c35a84d088df11bc3108037087d52f62b8814f223e52f428d54c98c3a18943ad54c78ab2136c2ea40a7826a029c01054c58ab20c12a61c51f0a5e175487881b2a98305d41ec81cf038952fe27086b725fe1e7c290852d0baa4c5c25f52ff9126225441a9111097e147c2ea524b8d6e492c3a292fea97b1d340b68761032a52ee01b862108de10f2a5cc6830c521ab2a5bc03b018952d64358852a96716f42df9072a907003c00d80bc9a13189c315879299eb3424122823904a233d2684d483049608cc68454b1a96252caa41d48319f152ce77082971b7552c614582911b1152bea57827b05163b32a57cedd05023d2aa56d4ad1b660a2c6c154ad852e0a4476e54ab8b7e1a9c3cb54a9a94e3b4c14b8da6a94f0a141408d88a94b0a141408d80a947367414b8ecaa9430d44a4fc137063d52766b982971c99526ea4d8285052e3b3aa4dcda1050236127b0c113099536666cc8f61050a371a6ccc287053a3662a4cd49905160a4c77a54999dae0a647c254978c52082a81ac553206952563e98858a927072c0e0549183b242a2a47c62d041152366af82811ab5522e4ce80b514f1522601d8206a90f3fe4966548580e60082a41c23f1d7152061308206a8ff3fe4a2b80bca8fb18a4104547b898651e62b985d4a8ef16ac2ea54758b5613b42ea5473813e02faa38c03f0a3951be01f80430a2d4ef69de85d696771a5434b8b3aa8db19743628708a8d716b42ea45798fd220d43f385c7019611142998579098151a62bf84bea6d311fc35b849b26d21e7aa31d11328c64472a33c1a703bd519688e9113026e518e0208152a8c316342c7839ea8bf19cc23c545d89120082a2dc4cf099a15342d081c68fe315843f8448d8d021232a2cc56108f1515e01c803d0a2d515603780dd02450356a1c80d4a8a7187413540d581aa40eea1c81c5038605cc81d5451a30a1ec2a27c0d701ba0082a26c07b00de0082a25c03b27f946263d691890f5d501e27a9406a893497c13554478ab6175aa22cf970206376aa21c4e11115509e0e79426a83b073ca0e54418ee2222aa1fc59f095550f61e981a707394e760d381c2a47b4e7491e40df88a2037c265541181125042a1dc74522e950e60d1816f038150de3a2835ca4df068c937543583461692a19c47f098550c63bc839ca85f167c3d7542d8d6e1e92941c1732505492e274847f088a492aa15c0e1038550a61e8840a944b058c0b08a24a84f0f74a12c0e103894bce97985e10a7614f489752f38b1e16341f092f328470f843d6542187ba07128c3c5c3230d507e2b385e4a83b0f4c205541b81e2070aa0cc5ff0d5949ce3a29272a78f4f1c0dc541787be1ec2a0ac3df0815504e16e8e7ea82319cc23a5409a8122de2a07d40f0516) (ReplayFast.packedGroup 6 0xd4430f827093a31ff448c806f270127263fe891913922744159826715c22b8e08d954695c31ff448c94e12a8d2b4661c828b18d928362e585c916a22d5426a8b4e93e3172c2e485cf15ea2bdc26a8af293af172c2e685c9171e2e2c26a8b8493a7550461d49c58d8a1b0430547fd938a1ff44e9952929d1274e3fe89c50402080c0f889190b92173ca708341068e27244eb841513a6046c08880a32a8a45240f049d383e2274c2ca8597073a54b420a85470e322f74341860b0a8a151c15982b90c9654c409349d393e2283413c89d10d062f724e4c5970b2a151c2a483a113a628341b494fb13923162506c5470b9a15242e783f704360daa4e9c5950b2e0e8448c85470b9a15242e789d113a60dac1fb49d7868e0d044e2820303e224642c9858713ae27c413c868317ba12aca5b49f18a8e165438c85cd0a92173c00e80a317ba1a0c305821f06d60fdca7d953517a9275e13a83410b2a165c1ce87fd138a0ae410081f1185617242e795292a8a07840a288eb00411ff64e2822b12320c8460489cb04f60a4c6028c1f20b60e1c60789d706820d1c60589d1184e0acc15d82b90e1a300c6118be520f61ff45b149d7923230246158293183e272c13d8c05014641dc6078c1520b6172c2c385370a2e30644eb83431816274415982bb05720f8c6018c2317ca0d5c25c8b5093af30aca8f8bf91232302413d8c0513960a4c60f905b0b9a0d34613838f060e14246088b8d079a2d4a4e8c5970b2a0e744e849d39232165c2ca85cd0b9e0e844e8821b07ed27462a3854906d253ec64a8c6c938b24644e2820b007600fc01a94e9139730241488bc4938b18b4311952e9233274c17789d11396246415094f91389274e48c951712320a844e594e1138b301414289c493a324641508c3c9397246415082e905d6272ca708c4c939f317c1408c429397098c2a385370ec5246648c8c9693930a145ea49c5980a0a1c1408b6893870d0c3ca49199856271448c85cd152924664e589d7138a0ee461585cb0b2e16542e789c315ea2724a7d8adf073a0e7c18682a5054609d448c8a0d139e0bac1798ad315f20dec35b8c8c939f173c2e481e513a1246661585cf123624642a28549139e052c1a0802100b601cc8c88ad305fa02f46168bc8939f152429b819529ee064a4e4c3b92a29270e4e283b91856151c2a4836d079a0ee42e585970b2a53ec5a8839f054a0a8c4e48b5705e6270c0658bf4939317241e68b550b96329c5a849c593960ee417782e913a627144eb951513920f2c1e68b4713e127261dc89d72a2a0bc417485cb0b9e318c15289cf15a22b8457286b718a62b8c64649c593a627144e589c913af0a7c63149c985d20bbc1dc85cd2a2a2bac57689c909c62ba41518c5a9393275c1e389c895db172c2e68aff16e92bae1dc95150b9a173c57649d38772165c2ca85cd0b9e43e41cf829f13a62bac576c9cf15cd2bae2cb859507720e7c14f82a321f20ba41778ae9939e27c24e9c5970b2a0ee41cf829f05460a9487c82f105d20bbc4e983cd13e12b8e11d822f047a2eec6219531195d27c62e58bf518aa323c4f894df136527c611d822f047a2ef24e9c5cb0b9e274c4e78ae093a7173c4e78cbd15c9274660783591805273e647835918a9271617882ef13960ee42e585970b2a17242e789cf21f20e7c15282a3053e27444e28b0115fa2b8c35b94f318a527162e585c9079a2d945b089c50d6e032c5f949d18b9617342e485cf160627c45d38b6701962fa41ac8bee939f0bbc1dc85cb0b9a17242e789cf160627c4a048ba716ce032ca8a82a9053e2faa4e7c2f10772172c2e485cf139e2bb45808afd07921adc571951505560a7c62f49cf85e20bbc1dc85cb0b920f2c1e689d116ee2dc45a486b70196545415582a917e5272e1dc85cb0b2e16542e685c904e60e7ca8c89cb05de0bc41c48aeb139e2de44e88b71079a032c5a48aef177d273e2cb8595077209cc1cf89cb05de0bc41c485cd139e2dec5a589d6939f165c2ca83b904e60e7c4e582ef05e20e2457595190b962d1c5df8b6d139e2ba44e94b6d8b96032c5b98b4b89f232aa5a3c3cd05e20ee415882a92a2a2d1c65e8b4a96d32ffc5e2953d183d2bbe154951495d7172c2e485cf15de2bac5768ae989c232aa4e5c5970b2a0ee4139839f0a8e1524a7d836d1856165c2ca83b904e60e7ca8c82ab05522efc1c485cb0b9a17242e78b6f15d22dac5b480cb13960bcc6538b6c977f0a04143828517ce2fc4a9e8bbeaa330ee42a3854905d2499ca7d4cb984c6082a61bc34107392f8e14f864a97bb2f8c14e8cb8979354645e4829917b930ae61b8c2aaa0f00eca9f4c37986e541aaa7c2bf04dd55362cb85952a9707dc0fa83a086c71d141b15549986a0a0462b554798120a2c5ff485d83d62172aa2c5450a924cc2a95c5970b2a5496a95839c976f2edca9255438b2e16541ce82b3074155061458c729907320c1458c46a97f21fc2004cb1876a29225decc47177a54c46584c8983ea09e43008020989f003c0624c4d980a0a045ff4c3d98c60a046234c3787f25504a5f4c2d8dfe525c61b8c2d187a08bc6274c2d847a09246164c37989a32241198c36aa83047ca70553f8c5a082aa9ec03b292d3256149827b192954ee2a993bcaa1f047c0f14c87aa1e321aa9cc6232a6f00ec1054c95992a)))) (q (q (ReplayFast.packedGroup 6 0xc72a49c22506d952463aa87b0a90314dc2d254698c4a189c28e545d85e2103a2c2c5c70b09515697f87a4a81b113423c540989aa51da9f7c0a301814d0606c9340a7930bec20651838fce460a9cecf5305163b4a9c3c7730f2d4e063659290a6d302a4166535981de00829a8c3d520414d26225864a8e9f1d3c9d8533187b6101a25ac53b09694c861ef93b0a6030f6c9e452f59eda0a1c7f452f385e2102a977c699016a126a959c3df080d49fe3b4888a95df1124577526d883a3f5a8eac6991789452688e856124d944560f8834893c7139c4f150f993e21e82877c20306a143162d59446a0f744fca234b4d8a7614f45744af182c246a2573c3c1077a2d3256ecadd15ce2bc2823c56721893f9e23f80cb03624b6c2604e379fce38dc2848fd2a06b15d49ac502b87c6495a417c82f10dd406676f82811e99401620b85010aa13f8634b86f29f7f3efc26a8a989f7f134c2738ab29e830aac15387b29e2303741128c969d870a8414f836c9b730c3409d4d459b7214246aa413b82ce04ea685c53b26a1340e0b5805a99eb037465ec44d266132bea3e8209195718b43c84ca783ee07cc1b54c97889a016a573c3bd15cd325602680310121323e7b6838b1f5927ae27884ed09ae27aa646c4fd0b5e211263fc8f711f6008263dc8e311c20082285c50b08c531b6365935c8b0b06842c24c6382da4ca262fc3f10eaa05b4933491586a20d24389831e9227244c48a8020924f249c494802098b30fa49ce4c5781ca4aaa62ac6b725e9314e1df83bb14e531360ba83ef0389312e2f085390a7a132c2d081be8a1b16bc2864ae787760efc5734c4385d65152620c165256530f630e904698770f0ca7f40b7849202da61cc5a920692f962e68be48a2718ac2894c358ed2434a618c169292530b605194b6984f00d4a404c238ad2210260fc175260130561f293869823155c977475382d21d4a575c55f15d5303e2b594909817074c9794c09868e5032602c30f224d300e35b94690f452ffe3b483c521dd2fe626784cd08a251725fac5d309e6214c43586f68ea7072c8a7474f8ea61d3c89690f70f5d2fce26d8445097d2fc623f901897df11fc2d9902a97db069c2e787790b7e16925f5c1a7037d2fa60e48169032e43ac8c84be788fe534a5f2c501082e15c43a4855097bb44541fd83fd1cdd2f561ef923297931ccc3c94bc59ed609ec7c94bbf85de10125dec2ef081d2eee2a7876097632ec4199833b1dd92ede5c7897d0d2e26225d8cfbf065e3c425d3c0850ced2e3e34c869512f52e3626b93689717157c2da9112970b106420b80e509952d2e5a58d03047e092c7614b7b8e92348a5bcc7850b492dde7ef8f910dbe3f825bac26104152dce2d18796969735147a082311e15218e67a8b4b10c63afc1218d0a96e3105420b856f08ed2dbea5294a296db0f2c5b4c7a1036714c40d94b6780c23fea0aec011003a05740624b6585ee103a5b0c1f90532526a1c8c3910b492d5e3bc879696ab15bc20a84170ce640125a9c5cd0a02105c57fc75515fd2d461e5934892f32d240ae897192f21354273897092f325e426d896e82bb105420c815c969f105420b80870ade11ca5a5ccf51a523b741188f249693105420b93ee968f15c48fa4b2384c61eea590c2632a712c0e2b18516960315c428084170e9a2bfe0b6855095fb04fc47d4af98e662bde2b88840930725fc4bb841d13052bd6051827895e740fc1ce4aef81b212242654817a9961aa433f87aa8b6316c440b850e95db13c493f4aeb8b6a145a574c21b07c60db2289c513087d2b9633093208d0b18e4342860a95c715a4570c749271d2b4616e8a0d8d2a1bca4f8c5750b06431a4ebc43f095527461088919179e0d8c4e48963080d2726aa4827b051630c24b1c3d120b51ff6004801301810d8e1b1828b053231ea1b1cc3505263102108c9190ffa2f3c4e88363042255344b189c915c2551c08d8bb1176e550c31f827b05160a4c18782291862310400b827723a9272648c87fd0b92173c4e481e32a8d272648c8c2b0ffa2f3c4e882110b922c842e58b1d0a8a14dc4e984e109b62c8c58c8aeb010e53924b1c91918561ff45e78c350502315c4b182bb18fe0ae45f689d10422172c4e48b1d0972274a4e4c9190ffa30d41408c5712c60acc6254963923230ac3fe8bcf186a0a0462b80a313a20d8caa682110b2e16541ce8ad1061a2ba44b189c915d646445d749c98b9a173c4e48b2692c724643fe8bcf186a0a0462b80a312c5272656983cd1619110601e86270881258e48c87fd12c62f3c0c389c893a324643fe8bcf13ae30d4140829918ae274463d49d792321ff45e7828b04f60a4c6188c4113a3416c1f190f8842324643fe954712321ff41b1821112c654a44e449cf89d62dfa4e4c5490a6e53840cb49638b92173c0f2954686c717342e783f729f62b42108cc2b12321ff457689d1139207dc2e585cd061a2b941c782110042258c4b68ae304e2099c15f89cf0d6e19c44b442118ffa24645758085185624643fe80b913920bfc133821113a6275c4f8836314192bae2e485cf15d52bb62e485490b9e14dc01c807b032a2bae0f0954695cb2724187830d13a207dc3fe8c2b1232165c2ca8ad1073e028c13b8ae900422b9403d821f04cd2ba62e685cf12da246c1e6894495cb0084305803900f6) (ReplayFast.packedGroup 6 0x593ab2fc671012959763988514acaf158cb2b565b86865966389873e88cf193c085846701924bf258ac06116294bf6221852d25fa1342b2bc73122c159562d6855b10a21f6c42788850f1637f419e91d2a5ab14e496a4b6d8342437c827877116d958461e286b703654ab608480b1255952de0b29610a5b7032c2719647060a15dc2b9851f036a4b6ca5b5505aa0a0e7241bc523106d594e2bb85d8906f032c41b84c2aca31d24aedc6d52c7d4c3606584e32c8e17641dc884d0f66413c41886b526194b763d683b90196138caed85230a3e4b742c093c6ac674aecb19564f888a13029fdc3050bb2148c29093faa17b0f1485e564d89c649c2b25c1b5036e160c295564989ea5312b23c4e30bb249c442656458cbe112c2385643827e30e2b20c4e3019615644338445109a13044188886ac7f0fac9b0563d89c217620d9d04f21be1e8c3d28583036558ee35a95f4ac7318b439f5637878a203c409887f21be4444a02852a97eb193c5fa56358e961d8ab19c84d0bb158c601f820eac5f087c137562d8cbe1d8ab15d13f030158a61888368ac4f106420a84b29bfb0ccc3c54337866e0612081cd4d020637f2b12c5050a060c6ab11c6d52be958861bb8400ac3f1e942968c02ac3b1c6c43a561384ea02ba3ebc7d70fb6413c4289612ac370174927560b85e6582ab0cc7d70309585e81482b12bc158260309608ac2b44443f59613a88e15dc907439b8ab605841e68745277a27c42bb839aac231d141cd560f8e9a19c45a68760ac1b158c88f560ba89e049a9abd357112958261bd8184ac0f19943ae52719062413c06581b7036a14bc938560582c206dab01c55b2b0558063108704abff0a2c78353ef80764fbaafec53d06dd1cee963872b0c161cec96353b78a024edaafdc18b04dd57e627c8304aa7f54fc4264b7d89c62df209dc311027557de112902aa22b07dc88a503980ea40e2afac0e52be5340e10e8d02abe71204266519f8b96467a21ac4350a2d497627a806324b94c3e065930eabe31fc484f8514abdf1284264535981d64d62af2c54b00b54c36af2930cabdb206442f530d89c64c32af5c0cb2bcd57a616e8fe0a55b1204af084b10d6a4ab2af3d30d2bcb14bc26255e385ba1bdaaf0c48126b9577e1f59188abbb0f44ab2547987ae4de2260c7e9209e20d442694790981576e3d587ad0d6a0ee4a3d81b50aee16042ea9317098545be305903f22dd57662bb85d4abaf1d541ed87b08363032c0d8947b8fd2413c41a884d28f54e7e240939ea33704fc8cd4f3788924cca69dcd3b1dfe08c479b4f4187e23d041b655d5844a340a8b3c54302d6459a0dcc19903714c6629d9318a57b420c95e55d38d6e2a2aae8cff90189573e24080deab9b189c839552985ae54a2ae5ce6d050e3ad2ae4ce4d045a3962ae3c137007e056a1ffc3ff1d21554610d95508a27010428955c5883a29a283dc4f306090ffe1ff8e7ea02340448e9857720f5570e40687f6962f0ef458b55c1888a53144268831262556fe1f18bdcab7b33cc72682311cb136e60a28db894e70f041e28a72ab7705941e081b6ab7315bc0a68044ab6f0ac4aae4ae7878a2b9aadaca77074a294aad9c729264d56c61d88a5aab5f08dca7e4f1180e205dc78855ad83ee07d41cc55ab807a342483951a38e7a468a8a4c5bd22914cce0729332ab5316343d655a781be420aad2c0d7025543de22284d308c940861f5902080ab01541144c058f56301487b55a38c4e189488955a18072055241bc8370fda06c2acfc6270d55567652895611475566e1e390c6ab3317dc35555978c061aaa809c161202606c2acac4270959564e03d8122a18f16b4863559195064b94538558f957e2a8420e8aac9b7306a46dc533da67a12b2ac6c07f0296063aa2bc58b20454af695e8020885f06845a84045885e44d4a2b946f0089562e1d489fca68f134c9a3558984361d541f8836caa27065c0c9836d044a544aac3c60b0d3a561624182770d1d560e2d685d6ab031b24aae557f85b62832abec3a9149d55ee1d99576aaf3135c55b5577874a2a0aabac44527592d0e1e68b42aae736ec69680f71c0155c61f1821b05da0b329d6c0cb08fe4eb2ab7d13503290f9e3aa83e726c110e63138438aadb022c81c556b8e761cac305484588fa2112ab4c2db1fc14eb60db92db2759559e35a9360a75b1364260536b89d611fc9b5509d87d64eb22afc55f2139422620b9088aacb1de41cf82770d59558e3e7810aaac3086c81553f78892159c9fb9046aabf2044200555d8eaa0fc43d9555b8eaa0fc49d855598436099aaabc6cb0e093f9e27880b50d2e126a292c5c708fe032c26c8fe70362149442287e4aaab1d541f887b0aaa7114c325555187c60b32777c3391ddd55362cc84d0aa93191413755458c8e08a2a57c1f5295d2de6302860108322de2aa1c2612a0d55061b683650ea20c72a9fd0df0f494c76021931caa6b018c679552f812a33caa96c03f041954a634b86f6aa3f08041a85519807e4ff2a50d4a10695545e09b831caa2b3bc41408f5ea9ff17d430186aca9f71a5c16e80b51b6950662f89418a9f31a0c13c51498e7a4522a7bc53b0a7a0daaa79c137073953a61748404a9cb14ec29e8368a9bf1c443c254cb843a09aaa5bc0cb098149ae1ed926aa94b3a3470a817d19dd528e1b2836d02e2)) (q (ReplayFast.packedGroup 6 0x1d24970570d82be5c32b89d1a722395c460eb90b6ae1f05a4b86c3e925692fa62b88be8a1cb0754872570b80fe06528d5c73923555c261cc839f03525332b83c3b9299d5c161ef8571271d4c26984932eae07038462c555f8fb6557ab80c1a1218d5bfe2b68762a43b15b490e56fd8a9611cab3cc5a10b1e10ac05d84aca0d315b423c43478c5a0d1c1cc946106861c4c8349678adf718b41a355a98e9256a482256f983ee07cc1b24e318c2238c2b7bc1a70efe0fb41cf4d3b83f2092c69d4d199ec6117c68c56f58b76109c255549187b6101c1559490acb31d342b891ed0ebe187cb2c56f3ac4a169287ac167028a43d2b78c0ed057250e2b77cbe512d95b1e18383cf24ae5b1c1cc40c7815a1a0c0638278addb09c41378201043a4af2b75c1f703ea0e8ab74c50306395b9e15684d0adcb125c36d8462aa2705b4a8956e39ac203dc6734aff8b9a2bfaaccc5ed2b31459e0b39166adc30f9486b56df8ac610fab6ec11f022606fab6dc5630b7a18eab6cc0e329815b5e0d281be9ddf003418f4e1b9c360cf477756d584c6454ab69c3d5246520f6275841d10794fd635093f4a78f111426f80cb278d4d4e691861f15ed273e0e689ce8c1f182c81f8727061e4d4a211c0270c1e117c28484232bda195ab68c6b709ca1da4576886924b320c486f92590a5a1e7ab67c74d06d15b362ad9174ad9705b41b456c987a24de2b63c29f080942fe1e7830724ae0e64113827722024f32579c3cf21aa05b492b874d060e42fc8b084090ec61cdca33863f15e55b162df91ccad8713b42ec56c1a1da48dc019815aa7d31d341e7816d06d215c48b091ed0c3e4fa2b5fcee507415af61e794e8a5e70f749794c318ad216e45e487332d5e18ea053c17507ae072c6188405038a029c154853b06d95a56b4a81c4ad7707644e752038ae2480a80bc1a70efe1d2480b56b9a53e182a86ac74d21a942c6858877b265958deb40884c8fc7203cb1b87e321be4afe29092bead6f0fa41ce463b8f2a1d743af863b24115ad685291f0a3df47bc5b6884cad67150c29a8194ad631a8c30556af8e6e4f5aa34c17510ab070442a81c69dcb0f4413c4e2b8e921ec270cd4690a3a4474253856125f12dfe310843e93bb124422e8420939f15ac2f244fb8dba12e427d405780b208a402b85508673273c4ee432b96fe137c5c343298026002c048432786520ce419d83271c550ca61958329067a3b92195ce1906563872b56ce7f1bde03e46b9549b8026002c0464d77a9360a741438d76ad571c3c38a834ead530474b53c03108d90506098814083df1c340f756a58016082a2f4c3570bd15a8e2d181c683070de40c156a183ae4e228bdc55d22f55a7e2b79089004201d4239541b87ba506aadcc1a3037d4a96043856f0b76109c3f895b908e6051c84480b9254938b611882431e4d387e7168e1f06523b9a716c339064e38b2060c01d00220302b4ec6b72d015a6e2d485ab154d5a660f881f304cd5a5e47388e3078e235aa4acaad09aa2ada824c1d1209142ee27780b510de525408450ada15a42ea2f4d06b0ff608642f481ee937b13844de512f839605a43a4912ead2b15c4053c1970326013401980a6ad2700d4311820cad235a447ce86e11f2d5a4637286e31fc550860b481cb284154b63898318868f0d1ca96568f8c222174b46c42110321fca6c2c4e32cc535e66c28d78ad1701942758d40a6d34da413c5689834e1dfc80b51ab8aca46aa022c56100895a1e3458278ad0b305c60c85a49e530c041b98f28987313e461c56838e9a2ba2b40c83121be312a0ccc199241d59fe1ec8408acfb0f6c3aa8563271d581e3a587470c1642acb03567b8d8e4cbab3ccb030e7d59de76a8eeb04723aea85dce3f1c82093c7234d8585160a6414b8db49af33614149829d1af1361676f82911b0942b68568245217542b68568e76aca7191c22a55eb8e8a0d82956d02901920b94956486f8b5613bc2ec44bf90d221bc41891110bb20c142b9851f097d4d562e185ab26a945fe09a8152a08f19d4045904698971314261852d258120de0718c4b03a2162c2c784cb0a9a06fa263c6cb2be906de27195eb109a594c41b41b5836e06d429785310b02160c263917f0f4d51ee271964d28f6576642695d88167104c3f987f510321ee43e18421016601a2b3ac0250c1a1254718c45f0841386e718833b1c3559ce2de91af8e6244e25f4d1af03462fa2b38c7492689318e0ea8c62acdf06841de81b4acdb0f14b25566b8ee61b549964ca782da1d3465342c3a052578416082c306d959a63a49392accf19a432f912ca3df06843b891ef0609592e86f904f2c9557660db81b50a465762af5c831209e57aa9d5c2df275551ee3f4947b2ccb20d428f84c4906f17641828573106d598e2d685d8abcf032c827883124e20ee43d886b52bcd59861e2959f89c64b6e938884d25b533d6572876288671cd42b18432997b01dc65e4ae7811233d256ecae715b9312e0e88c4a987b15b461e51c587be4712a00c553280104ee0d4813aa64f1d44993450d8aaa143264ac10f1929456e2ae915aa8ff13fca3f4bff8b5a2ffa2bcc4df0af14d9e2e29366907b155441e4fff8aae3ffa9bbc75526ed4c86acf84aca6071d249904b67a6061ec25a8c38116cd13061e581a10196138c5a894c30981593e2ac84f50196) (q (ReplayFast.packedGroup 6 0x1fd43d64805900a43ce0b1830121e54bc63a8831306d14aa60a7851aa5470f3ca675207ad8e0f3c0b696c106225b3a7a0c7551e8143fe18390ff24ad45ce0a7971ea2db05a40e49132a2af0f0c95d8379237144a62b49342a11f1394847455f8e72157a84bd0df10621adc272961ea11f0f140da47e982d203840df41b58d6e1fa406581b4a10f069c8b983ed0a9e5a240e1507f81e23162837c03922520552835c6b70d263fd2830cccb2546372a828c1d125353fde0ba874d25913dee1bf813f23a53b8e2b491810cde439c2da875d0a963b8a7bbc55d22ad3cb6a37940a9e47157403192f09e4307cc0f882689dc711c4834862b27713a0e83796528a17155420e84d3088a142a6eccee3045a3dda19ac3351bb1397e28294349cbb1d1c8ed4e53a68a19c417696070d361b043814e4f8b7e4fca71dc58d0d1d38c6178840d87ae103270ac0cb2c9e5934aec4cb98e9619643b14b2f8e961d1c5974c1f983e3dec795822d1dd1307e60f8edb046a3af260fc22f04823c8a597c70b26fe1c221d1c27707452c8ea4f831f06a2003465c487996460d2a43bc77520fe5062439c7332781101617d84049097027c7fb483d879e1022410c1d5231d207e0148e30903b0754994480d802e007c0bc90048ff70f6c1b647f58e9215b4b338762848b3cb41228f208fab1d24b8247cd80ce481a3e5c2431c751f160eb929a8f830184ab147bf8ab61ed60b196088e434bb439885bd1a124aa238fc2f12851194600e801f035a4eda30ac4ef244d108e2d7883c884351f4a4787928827074c864427f839e307a13ec61d0df21aaa068c04b20a203443e587f48433184422d86e1084257b432841ef8cfa1bec95041418cfa1bec3564131807a425a035c6dd0c6e12e406986bd101a1f32016c23f1ca5001611f8004804700c408e936280070a1c00140058c6a117c01486172d1e217434b94d88007397c348827d1c7a050422b806b1cc2185c01181311cd65d1401d953906661e2410582071cca17b40168e1106823974386871f10e621e483587fb103e001472782190842000c01481ef19ca0d4ca8d421980d639842488e62805b00b43da41318c5a082c01d9744804701ac730814108ae09f471e869104560a4c72d826104aa33947278029009204c40118c0906860c84410413184fa38f41498e5b00d60984927814080d709f471e862f00d633945ba841280d7397c13e8e3d008618bc10783210d1a08ac0a0845700d639ac60483431c223974013817d052604c472d82551c9e01243df406b84fa38f4346806b1c9e0954209406b8c2a09f471e868d0456050422b804904323844013817d00d61f1442482931cb6098c8478e648433185413e8e3d0d1a08ac021862f041e050422b83411cba0a4c1ab8e5b04c6399431a94d7247d050613e8e3d04fe339420987c10456098c12a8e651c9e397c3068635084639843178043087e083c2838321028239ac3ea83411cba1e241ab8721043241ac43947d5808618bc1078141087e583482f41418642010c317843f0a0e144c1a18e111cba009c0be8131028217a43ea4423882609f471e87c104c6399412a8e4f0c6a09fc67280491cbe08ac014845f103a0c842118e6b18120d0c410ce111cba05f409887bf80d617a43df44238642117c30687890846195c708885f0682212ca858e5c903b1a4413e8e3d08261f0413180230eb91f0613e8e3d0d221f0473295392e891f0613f8ce504fa38f43468e610d22117c3e08c091cd6397c3c482530f262cba3e0c27f19ca09f471e868d1cc2117c01486911c225d143dac68d1cc2185c01d9507040e39ac1908509210e207443b906084ff09fc209c2931cb509fe13e8e3d006a1a441309745023a0ca405e427d8d225d5a0ffc2330c6a012ca6d41ed84ba45b204dc09f03fd008ea478c090c5a502c9c1822b0046010c01a827f04fa5d54b6a82550f82399c70a8e9d2e923ab4a528e5703da026c2098635009201ac3df906b0f6a0864098835320c63a0a3e0c2891c2239847328e5f1c9e117cb3a817d009220843e2806a84ff08ac6a8827f1ada359c65f96d504aa185c6b58d5d1ac6117c31a804902fa01ac3e087c51032212421086970ca95d16ba28d5f050e35b2bacce3d050e3922babc2990502399a109c6ff04255d56677828919c92dd601a8b74aea7124c08289deaea30a1414b8e3cae9f17fc39f54d7a9ae195aba6c2851cd95d2e131875cae933ab422f8e9cae8f0a147325745853a0a14733574388ae023a13ec27d052a0a2472d427d9cce09f473c427f9ac235b413f8d5ea01f0214807562185be5882ba0c1d12e5d5cfe076887cae7b1a3428d573b8e9a499a574c16d15d1312e1e281b28fd31fb444b87e9106a032c35b8c4aae73159c9e2935cae6f223c3f287710a56430ab9ac3c5036646e2b99c5312e6314840c25471808651c2b97c0e118995cb60f381e302d24ad2b95d2830aa158de3a6857123da1d943af54418ee21e8a977c47f25dd42c6b1b93a098cf154c2d48745288131962b8874921621d6a624cc6718ca0d5c62457298eea4b0a960d2c117e55c9e3998c22ae4b15b4239572383b64112202c1cf080950be2dc91cc96cf50bc5b3404582a20112b90c56322255c7e39c960cae3b023c6a0571b8b6e12b2b8cc67520d15c5e2b481d30bc95c560e990a8a5c3) (ReplayFast.packedGroup 6 0x742fd801714de25a4489912f0396253c36b86b71d4d20760b6973a868b0d4c2b883870022181400f8017103a227c4c5892d02da1d349f8916106d2024418e8345032924b62fd8017125a08a44c2498b83964bca4c2c8ab085e252c4798011003e007400b80f3122626141e59303129d261606584e31c0637dcb26823b046a558a44fc81d06a610bc4798011003e007400b83b907ae252c45584e3113e153c0b490e7122638544a3489f86a620741eb88ab085e252c1dc88f30022005c44f8b490121227e27185710022007c00e8017032e072c4898e15128e19bc5b8481d86a615c4217838711e6140420b881d130a22d44a584e515fe593c44f898712460ee40da481d86a615c41c388f30022007c00e8017103a227c537892d115613941718969122644bc0e58169262a07144a7805d01921adcb40956292d34b6c0db83cb0d6a38ac4a7489f8022181400f85f302da2c043a68369063a082c4e8481d877223cc008801f003a005c1eb8a6f11561394287d2db07ba244a1a9c3a7070e23ac44f83530a1e207441083d714dd20760ea93c90ae2181400f85fb0be629bc0b6874d21da0da48c9831d068a19dc3b0450f8ae2318c40e8a6e86a70e9c47581d5177e227c1d388eb082a004400f801d002e143c5bc898b05f620741a98941a55231fa1a9c0110be608341a983df12810d4e1a985fb002e08a41c3801f0c0a0c7c18083df127625a4794498b87be262a5bcc3b916f210bc47989651a69249e20a8011003e007400b892125da249a69acb4f1a6a1564477450f96f2154c1dc842f11e60e9c4758965070e143c3b88dd9010e34d63a287711a6a23ba6ecc7450aa6141c27e835312ca07542b888f30022007c98a818f02b6509c5a78dd911de242422293669bb3247469ac4db1115143e5bc842f074e23ac4b2889f1a6a24340ea818f027a15c498a855315ee1c6c287840f10760bec8279311124934d647983a711d6227c6ec8b790bf617cc04280870cee34d498189769a6b37643268d349bb307545bd918f131534d626d805d241a209442893a096f310bc1d388eb113e07548c7898492d30dcc6ec481d8ae24d142a7881c92cb2de447e489f91e6227c426896509c241ac9d08d3492cb25a42178965130d41ae44f884d2c7a23ca4b4c89f109a10bc47983a711d6075447e84e1274234d42e9896920d605b48c988eea0d72d3c4a34d358b5a5d5a4b4d1f109c24e8435b86090ba64bfc23f88fb11e24a944774965874e23ac36c8b4f12c9227e47983a711d625a444f4b798b5a43da4b4d0df2e0e5d624b2c1d50bf617cc5bd867705ea505244fc3a711d6075448682ef2829194615787ac885f0e9c47596bb0022007c00e80172e5231fc21783a711d6194421788d7074e23ac2b490a9113e22fc008801f082a007400b8c0b2c9e31ec48683c912ca41445a488a3011e23bc20e806307ba34d24b2c90d1212123c47986010bf617cc36b86a920d6240244fc42f074e23ac47885b7208a19460e988d6885f0e9c479976712ca23ac85b85b9082a4bb43c381af0b920e1c0ed86510ece1dcc217975708fe06842e185af191a14943f292fb117510be23f81a10b86233444f88d5191a1f94217496592ca22fc5f785c916f206bc2b4896924d716342ef4b79803a007c0d78387035a0684280976316f2169c29288a297df076c94d49698ad217243a4926b101925964b585c3034211fc46397690fca4bec907896d07721d243d687b12762163435a89692e5246045f78964aed31dac646972912c914960b08524aecf5d74478576592c2076c45957638ee21dac4c6500f8392403abb0c3bf2eb15d7ea6393a1119213845a488d0a1ef16a4bab498182d22f924bcc8f309b625e45a48974904f10544c092ed13111f76008801f003a005c63d8c7f114623c4477816306f2155c8bd8063083a1f7441390f6aebb15a480f575b888a136c906818508ca18441c18652aeb31dc435b87a2aeaf1054008801f003a005c63f92ed12115d560d0923cae930fcc91957478e92025ab94c4150022007c5758b8b2e2b1ce40a953b78ef24edab82c5630e9a4012954c7392551145e2b28516a76f173c0d393b6a5531594954569387b205d4b67568984ca5a4ab3fd7572eb159d61f08408accf0f740e78bbeacb7073cb975653839e59fca13541d839e507266fc06719bd593e3a685cf02ea4012906c5592419587e05d807d02592dce2c78b72ac1b16f48894f2382c23c8a90ac71d2c8519ee2dc85de80d719ec0355037a06e15bc90a4bef950e111420e8beeac1318b4b2d55ed807e082aaecc14f0fe1557eba38d6aaa1703e465f5197829e465a390c721082a4bb2a6dd5830a424a02390c5630e4153661dc943aa84f1ccc5e4918f081e5abc3ae887705ea2c8c3ddd1d90f750b2e0e785cf01c25c0ca15942705de53642ce81a50a7a153c02b85f70c8a09e416554d9839e0384b81942b05de0b1416681a524c1535e1208f26a01f05a480754a58b7e467aa0ec1a70ef20f4c0e1839f05465072858c4e10d6e42c2402c3c90e8a20148f8549f837e1684890546f83a242da8a7d7150a7a453aa1ac16300c615741bc955f030946e617283c3212e46e2a14c56923e9506604a8d32a67303c499c53f3845e3df29dcc72b2e514dfe3a69128a6871d349a153298b4212aa3fac3db0eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x25ac4a683c321a6425c2bf8989169225d41f494d301925cb246dc981121a1d4c27185d112ca176442690df0ae2593c3b4894f21a623aa467c8bf11b6209c0088017011e24f447984e312863fdc467494391e625a457e89431279253e008801f003a005c63d49438022007c00b801d18f6156c27185d112ca175442685c30022007c00e801702c631fc47784fd088a4b8442187451219236e49e856d2c9e2d2420c850115fa2fb42ad88f309c6174420a8011003e105c00e801712ca1754426885121be1f6c480890918f6058c3df88db0cea11dc02e818506f223ac85c890d0d6e1d1496b493d904e1744479801d002e03cc0ef88d7019637ba262c1b112b223cc4568aff118a13144269648898b11142718831127a1314a6986b7129e15cc4ae895112e6261249ed0df106215c406480cb122e2604b27942112ba250c49e895095ff115c45684e30022005c0bd80632e392bf60d888e692e725cc42680cb2c8259b40af8be512b925ce27184151b0a25ca4c2c981122d209e0d8882711cd25ce9d0895b25da255a4a7c6b50d6e253c4ae49678d6e4b0249ec3c31805209e479921b12ce25cc49e8b01104e243495188eb078a0f8c649493d8ba224f44b3898503c2274617793b4930f304446f498591e6209c75549798c9e477a4b3d21b0ba223cc008801f003a005c4b28973104e243463d83cd0e8a25e43b4888b0ab2259a4bcc5d112ca54ecbab4973927a235a4b4c4150022007c2b185bb22265c542dd8b02927b24f4b81496791de156c5a788be929712fcabf493f8e361d8432686950ddd24f60e788eb083214045f68937876a2422496c3d7299d248e7a4828b1d9522de1dd9754903b0724a12442f89c24e844288825109e20b42d48559088a11fc20e96e52b8110360e8929686ab23344604353819638321a2c1c92e5d0cde5758c09171506c61d388eb11e60d4c20684e301ea0d1400880170362023c19b88c9116e10ba19bc81d06a603d41a28011002e06c4047833711e6103427183870c0a007c49183df2b12350418f8063128e3f2c7dd83551f59248e07a8011002e023c47984e3119f23346a0481d83620cdc3a485fb0be614f43b188b7103923360318061126122de19b83df26f120769818676885f23040328d4083630cdc3a485cd068a15b480281b1003e005caeb87b107c205e20d8c3370e9217342b6900506a603d48738417082a0d1400b8011103a023423b864d11e61034271842f0d6a0f7c0d888d1119a23020d8c15f09c622dc0d88925121e233617184bf0de906c62ad84e3034206c245bc4e32c9e22dc4c4893726e229ba45bc4bf272d20762b6937c901b0b040e3442f866e1d242e68353068a10bc1d388f324664cbc1dc86b5103a259c467917d27aa252c491880d02c606842b693c712e5207619b8353074e23cc99786b50ee61d245ea92dd24fa246a19bc81d066e23cc1a9840d09c603d41a28387082a24b446992ed17921ccc45b88cd0d221d7446885a92ebe1934429886b2bc524b640e833711e60d4c20684e3070e156c182885310d603d44848bc90e6622dc348875d0c9a578c480481d881a24342d6938511ae0d1445f840d0b5a23cc1a9890d09c6004400f801d002e207463d840d11e60d4c271834501ea004400b964f0ada023c8b488ee92230f7420348b78022180400e85f317921ccc9ff933f04f2082c5b748ab91e618042fd86d90d6e1b5c7f544c18e721452206c42f11f90cde47983a7085e0d4c486833712ca23f4271801f070e181418e9385103a0eb449f89112d2624f219bc42f11fa24344848345117e23cc1a9842f074e2594475841525da103400f83870c0a0c7446f84e30ab61304008801f003a005c57e964311ae0cdc0af816318f60f74b6743378e3648ec42887db0ab610545a88f77066e236cb0d88ee881b004400f801d002e31fa1a9c353121a1034451889f87be4572413c4db09c223bc5a48900881b0e9c4754353874e23ac1a9840d11464574008801f003a005c1ee83d712250d4e1a98827081a228c1e487450ab61dc421788f312ca510c480850f11ad209e206842f116a599c491440d86a606840b0840d24e610bc413894a881b0f2c0d08353085e23cc44f896525f6413c42688ab0ab6431c2ea84e112f2103445b48ab916a1036177840c904f0f2c0d0855b218e483c82787ed109a225c479975920020c144bc8826913f0f5c0d7842f068a45740ef450f839e4bca1a9c8bf068b0d4c451850f115610bc1a288f311fa44bc44f890c915710bc4b2834506a623cc4968969068a24b4455842f06a6259447988a326221fb444b91f12c8e261a4b4c923114a24ac271881c925b143c5ea801106a6007405e83870c0209e42878b7b125a25145bd80110be6082c13192b2929f1d24a0b494596c235da496c415083218042f986b104fa12b42c6932c91570f1c1e4892a8a1f0e9c479842f068a0d4c457850f123605a4b778967113f138c4b2881da6ae47c2287c96709c60f1c96d434586a615c421783a711e6007400b8345115e2514580964f123603cc0f19508868b0d4c217834507ae0ee44798011003e007400b894b1156138c2874345868a0d4c21788f30022007c00e8017103a252c45584e3113e59c45aa898b129e251c48983cb1c29227e479842f06a60d1440e894b1156138c0088601003e) (ReplayFast.packedGroup 6 0x1bcc37788310fb61934989852f0a3e0d4c463895f0ada11dc02e8089030a093c497435389aa252a02fc7492c7e1ad485c84d500be25aa066c0cd1201033e1759550819b18042fd86d7121a23cc35b88f309aa3faa02fc4bf2ad1001e0608827036223cc008801f003a005c5a4897106a6001c48f8917123a11fc2ac82f328122134427883121be20b45f380c900be244cab8890f019a4ed448d40cd85a610547c7841d076a249a02fc2f3204224ac5a4891d0b56105446d891b186a017c493400791e606c441380c1169225c41a9876d124a239c8108007121a209c5a48971019a25bc4a385ab2c6503365a48971298a213495d894e80bf10747c78499052a125a003d02116921b643e3855b02c224a400380cd060a213402f966c819b25fc4bb9409088a21348278831110e017e0649570800f0584003897f12ee24ec2d5806707063fea003c1610ab6104435d86b9078a27c4182887f2c2a1f5c426884f10a22254b3690bd105a209487c80cf019a12f425d8577033a1d0c49a89331262226c329975b00be001c20f8462926b0e0c1698400925305842ad817b002217cc00b895f12c211142d59409109a21448278831104a0bcc44380c92ae224bc049820b00ce477c7fd88c1849e092467c47c7969200442f988c112be25844638559160205b4a04968310a20bcc1f1892f104a43541068baf0f8e235602e864d23bd23068108b491252232446a94c5078a2134b2582f307c60324aa888c105a63e1a494cb0105e60f8c643492591ce236e17d93a28edb1314ae088f0898b2d24477435386a623c2217d4c5189621321a9cb4912e223cc35a8b492b8223ba060c827036223cc00e8017114613140798353085e1db406086b511b606dc48b48db8d6a23cc27188db0e924b7c1dc947b123e24a4a1993171b09236e35a88f309c606dc48f892912561da444e40c189c60304494895b2042263449291a112d60f1496d40c18182236c2d684e32cc6213c41692ee924b138c1dc92da91b7255490d897e818316b43b684e30182598c427882d25de255427192db078a4e944b040c18c0217cc48f80c10d621a6405a8d4e8edb032c48f89290eda0304455c699016a379244ec5ab08fe4bfc92c879f109a14842ea476d8c0217cc358442f86a6005c00e80f3114606c4479841525da138c5a488d7019638146f5896712aa255c20e895286a723cc45184e30362105420b8353113a1e1c3b680cb123e245c492891b124e46fc172842f274224ac48e88530d6e15b4238886b27291db600b801d01e623cc3b688a2913b0d4c00b801d01e623cc45184e3036218042f986a9113a22ac3a4877f11b6382449a892512f616ac986493589c624d496d81b70772559a49ac91f0d2624a246dc4e30196247c4928929123658fc17286b5097e2bb2455c5f30c021aa400b801d01e623cc2718b4f12e648ac70680cb124922762f986010d5225544ad891712b2032c3498e0886a7005c00e80f311e6228c27181b1113a0d4c48b489d802e007407988f31146138c85c876d01962494455892a8edb138c70644c5904e228c47984c515fa25743b6893d113a1de40d383d3073e0e74302801f0be655945e491b306352276271898d12fa262435b84bf2bd11db63b688ea91335cb462c476d904e257457e88f31146138c2e884150022180400e85fb113a4bb4b4d80bf11b61db436b890d0bb2213444c897b12920f0c84b489989c60fa405a8dd71b8a1adc1e18a6e8edb2574486889d0ba2209c57e88db082a4bb4b4d88a311e6138c2ec884d21be1db44a7874507861e923b6cafd113a174446d8011003a007c00b8c7b11e61ae435d8827082a4bb4b4d88a309c6176442c8815109a437c1e190d32c421db444c86d9104e2bf449a893307d219c458149358db22bf420a92ed11e6228c27189390cde19c4498926d126924e61f48b02913b209c451895d15fa131447984e30822263444e897d08fe16ac2ec884d109e216441890df105a20544b986d9128625343a283c321a61e94b10876d0ede1aec49c83e90ce23f1c329c6530c22183424b4b03882a10447e28fcd0c22194a4b9c98d115626224aed2e115f913160d888f3082a004420b8017160625cc4aa8959098a233c4a9895d0ada11cc238898116a319d404649738f0e17cc3008b030d5223cc45184e312e62e3c7524973960623cc45184e312e642e45a78901119e24324b9c9730ba2079a5a7c97b115625fa4b9c7870be6180458186a90b5a173c47988a309c61054008801d13021d4c5808fd71fd2176405f884d1bb6437c24a897312c12c0e49e88f3114616b427185d9109e20b458192ef12c12c0e3c388f30362228c47385ad09c64b842ec884d1062250c427882d21be4bbc4b94aff8ada11da4b9c97f186a25224a1c5cf11e6228c27180110c0a17cc00b964f2dc2469458085630ada1cfc064808f2c1e350446688cb17ce232249ec1b1274a239a46dc5cf21922c040f348cf8b562eca413c8cf104e228a467cafd104e174446788db127a25cc4868827127a174446d8afd1286078c9d288f3036e261635b890092e742e40f149678ba24e940f149518e8a259a49ec8f3127a032c4a1c8db11ad24f600b8827003a236c0798dee91b72bf441388f3226215c44c084190a022fb43a9964f09c617444b285d9109a20c486f88db131a)) (q (ReplayFast.packedGroup 6 0x289a5a7c3ad04fd219e1d68a748feb04fc54646858342566a335c21b146909fe5b3875516c61dcc3428a09120a242457e8a9316c21dec3bf8e2b2cfa1fd457194a302ae2afc5508ac50c8a04fc9bb8b4f2d9e405400a800d04fe1c6c3ae866b1492024c1c08cde84ff16a409f87730b465004819884f16e228cc13f886713592dc68cd83812b1229225a7c53d169e470a5b3cb630ee61a14504877f15062d843bd831914e20dd41808b6702ae2afc09f8e2896cf38ac3a48773120a24242e6845496c71dcc57e83df15251a163b98afd15260f7c3b9890512121dec7158b7b123e1a1222ac5a30b1a158c40487630c722232099c5ed0b361634a319113002a04cc216845496c31dcc52f4b51801a024257ec77315fa2d4452f4b55839a4e225a8c77f15fa55f25a7c61f0ec52bf61d98afc968705a40e681c096631d8c691856903c12c3e314945296074c843574afd8efe1dccabb4aed82ea03840e342df85be26b256bc5052dd127b61f4933a93bb0ccc198887493af275c36f86eb1949275e65986e5194126265878b31079a2b5a4c2cbfb196a142464e497f86ae29ba4bec1f50a06140434186290c1525ee27f853f0a6a573421c803708f125ce492802092e313fc28285430a6a056c0ca496f84c61d824b6c62d0ec125ae22b809492cf0abc268492f88be24ba4b0c5890a6a177a4afc11f03cd2576399876092b7256c61f8287185d256e14c828118b9256627f85052b4113ee29a9480892303fc248406b81f601aa248c49109f5255e31b8b632b861af24aac95512ae0a4c13d8da092af0a444aac955053a0a1c6c949559b6a0a147a649538aae16c24a7c4f509f22e5a4a6c5552319252e4a584f109da27824a5c9df09f22e524a4c58b0991251e20e8a5292871174ba948399f760ccc7f6481b880242943d1461788c6078a1c9ce1b06620cbc1998e1c86071fcc23d830287230e4c1c8406b809601aa27dc61708ba206c41c84fa80d7026403547518ea2422a49ec13702a924ee6a28dae9273018c69c493388be34f23f1c3c50fc524c63bf95de925f00a4b47492b877a47ba494c55d24b9249e0f894ae897b08ac25e450b8b5e142a30ac5ab0c2924960398d028c2f185c4ee491f8e924d4a48dc1d3229d09f633e827c91931e044644917970a001a219c5bb08651cee2df873a922716fc963490f8efe3012479c4e5261d238e27895e891b7156c80848d38ba23efa468c55920f523362ad91d291970224a2f48c98ea256ca463c5bb2b2923161e28b4291871d2c31f8d22914f089c1b6489b80624d8a443c781264d209e01e8441094e51649b644358b7610d240ed36f1f4d1f7636e8a6e848b09143ee9677046a08f476e4245903a091412082491e49207675d8eb9049e3afa3eec22d04664fca3e3cd3304623bc23b6c5ef2e9d1d0e26a89ec8d7705d4aa046b98d6616dc91a89d68ca70fd436a80f116cd17ee270894a8b87152c834452f8ae2072c98a44999fc63fa436d8fea88ef0f445df44638b72411433d84478ad6077220fc16910390d862de93b686a7032416c90ba819b153c42a4007800e235c1a98afd019a0d8490d896c86c3033457e90b91219033657e8353019a23cc30085fb002e1e741b085b7083e111c2318477093207642e1852f0dae5b2411489850022005c0478d3f1f723cec11d83548b8716d42dc86050be64f9490b873e8a5f2bf49d2841e897b233403388b086ab0d544534499a536033223bc0cd17de107a231c0cd083e118c0ed941e88c703341b085b90be618042db8b490d521e742fd86d7083e001c4798011003a005c07980bf08c6261420a8ded1d623a7c6b780cb092a22ca231c569082a004420b801703b2118a223c569082a004420b80172536076c0ec844708c711c45a88472888f111cbb284df12dd111e26c84d31161107e1a988ea86c34a4c0664353819a0ed41a941b589ca06d21a9d2991211017e9da93e31079001e003805f11f906c60018e78830702d46ea405f8306017c47983610362073445f97290ad2593c480975d06a506c61b085692c9e060c02f81b111e618042fd86d9083e1b5c48688a30d6e073422388c511860f0c1f48fd0888f1044471441fa5c2239a1b0c18300be0d8448683f52b510d860d888e70f3a228c85b85692c9e23cc30085fb22620d8436c86d7083e253420888d2883f0b9400880172da2107c91a808f0d6e0b9427284151d3e33c422388c311920f0c22f909723c1111e0318411128d107e465894908230de48dc4361a08a16dc2da8901117e0d4e5a487dc83070334b8b88ea819b001c47e405f8362017cb8188e680bf001c0e888fc800f001c02f8afd25c22432060c7db0305017e57e88270182001c47888f309aa16ac23f80cd06a61d14a2a8745019a13542d580f50d6e10441b0805f2e05104606684110ab2111426a85ab0b861754445884d10a215ec4188be70a660324b864411a2da23445a488c886c31d142e1855b02c60de42ea888b1ff6213442888590af6462c3ed881510860d840c18401088a111cad78027046e19221a9d25511c5033692a970311c60f0c02fc1cf11d5001e41388f10362239c0608007120203343a488f309aa105420b90b9237e58fc35a805f0d2610442b895c1097e0d4c4af86ef010e4b4a208c69309aa16ac20a84170bb2570425f884d10a2) (q (ReplayFast.packedGroup 6 0x29f455396c514fa5b4c5608fcd07a61de40d3839d2c4a0e7c2e785bf22722d5ca669063212a403415194b09f9b280c536839b14593f2e2ad90d306f23ca40b18891112a1f6c8888185020e0c127e3c74d23ea4f0c3998bc90eba101c1b6856d2d5e07b241cc8391f760cbc1988f072df638e2406c5a310193efe91787ac9f634b8cb564b2f8ce22cba7d6c16d1d853d3eb1496c09e53434c1bc920a9e333c6414c829d1b053c666ee82971e113afe03794ca9d3f0f2cbac49798aba019c4bc4dab83ea07dc8404da991ca24141d488e89b2b36345284d938ce209a26c6d57d14bd1fd63fa89fe9aab139ca624b4582ba0be4a26812a94235a6c2eb47f987d21fe2491c92306fe0dc45084923961a0dd450a42e781be120417347f98d96516a30cc58f074117a649182811f5910964108054825f1a8435292ed227a0104911936c80ab0bec02a812f1f7e00ec29b93f50416103c08d84248a6f4ff4a058792884b0bec384954f27b10b9e00480130189097e83294ea849b3554662817d1b5507ae3bc83a082bb106475f412f85f614dc059c25f1d3e3d4a02ac2fb1f7e54c40f891410a6e4ea41fc86d901ea3ca4190805518120d0401f87930f761a9437c822b0cba19cc12c905f1d9e4824126879502aa163c00c812f07421f7c6d2815d01660a146d88da91b1a36ac6d78cc506ae0e2c22e8b4481673d246898f191e8e364c7a7804908ba00940f58619016653f20aec2e70ff209ec1488d951986362c2f48d9680ab3ca417d8fbf081e07c48a0853700aa54e401d811102ba197412c920921b2031405284250f261be4164442583e24824ab5872b0d363aec34740559e520bec7df95310a6e4ea407a812700aa097c212405584b20152212c9550d4a452498e86f91d9e1a6ca9881f1084a35bc6d244259b760a147a48d131e323d1c7a28e210476012424984249e533ca47df425f84f60a446d3424d83e245048bc914902a2482432e820a80ab18fc02a4235846a3ec412f824d1f0608b4797424d845e535a11acef11dc2093411a8d0504be3b127dfc53705f63b7a7dccfb11de23b841268d049f633ec469982411a593ec612393729f5b248c13d8eda9c7b38f4140828b1cb538f671f827b1c793b7e9ce8fb104f63b82767c417083213240034ec79f5a3b1c13d82931d9d3b1e76f82871d8d3eb6145829920313df6186907c9ea3105c20c92f7000d3d36051905b1d735a1c3cb45378a6e3d3475c4f298ce2108275cc79305f61c1c38582bd1e52049c75c8d789e9b14dc5e4465b8d8a196c3844e158146385222cc459092d3cee29c924c9e5b29a45338a6b0a1629b2794c68903ea05746b74537a74a53e4054801d0016004c82d869b0d4207d417d913d21ce14dc3388093024d14de3b1875d0a6a14dc3c6878f018d1c663bc830f0e565aac38c494d8b5e2532792cf251e8a0a2c7644f25850209ec76a4edd8e0e18e438547298b7a1dd439487949d7f105c26580069d771b2c00389c4989f006c62742238eae1eec1a68201044605540b8836a9b4b3d44148827b1b493ae6b44870a9d3f0a146dd4e8f803200340624e67ab9239fa725c571197242acb0391da9c8315c48b0816d21da427cb674e2981da40ea165d72f05960384ac94e1d8aca37a270dd13d0ebd385601880c49c07000c7334df787362c2a6f6c3dd180937a62de925f1e5a583228ec5bd0a3937660b681950a760da26d6c16d03bd36863a691c306d9361635280c29aef006400680bc851f0a3c6d64d6f8cb242aa6a7c5bf0185351631693829a7f51146a04d3d8e2a34d62b8916082070b4408380fd02050a3e6e3828f1af9340e7568e9d08b63a9267cc4f9274e3ff266fc4f90ded32d60d3839e99670034a664ca5994a0cec1998e40994b3a3c1978e4a841b00fca8b85f1041932862c78b548f5b1d2409987ac992705ac81c4c87860e08941b24c63861e1c6262ec5bb2e41090e1218247049a3b72121cf7d04863baa617c55329b130160e581692d2a48e257bca21146e28e452281a1180a1a144fb83c703422bdc1d68a350e7248f45214c05a276292a0dcc4c909961ad406481b90f4d1c5618c952d0e2a476a2e1d0e70cde170a3e4c5a10b1e02ec07184ad006e04923dcc7b90f91300e044924e977f2efc98f4be5832a2efe0c7816903c52ece36e86e51cf12ebe0ba83ef26752e5e8d387f0965f4cfc17b8b2f0ec52e56572875c972715c48f94b8f971e04040838cd2971f339c07f8de896f718a45ba8b9296f315445bc8b7b0aa213fc08b8b8f17274174346826308f12e3e08c8bfd05060a8c6304b7b823215445bd8c16970b17b4a934b7b8aa20bcc5bc81130b321624256811708e604642f08bad182611742498b97172a03945c94b79822604645e14b718e461c625b3c5bf09612d3e2b1855095fb1da462048678c46098c33b485d8b7e12b2324c04910ba11840138648858f1dec3be910328a109fe0f981f5058d04ce3bf813304fe2dc44fe877f11ce23943ea427f95fa29443bf8b4f14e904ce13f8afd0efe2d9c433827f16ce0f7c3a4939302660eb4003877f14fe2394571413387be38ac3a4939326062d9c0bd827f0efe2dc44728a8114f604cc270921514f92dc65a78b668267158c36880070e921dec2d1858d0b9a440c446813322392d9e13f877f16c70ebc5274b61875a) (ReplayFast.packedGroup 6 0x6e228fc1610aba171c2228f23019620cc32687630e8215e495b8532897f0bbc9ba44678c721d8a053d75d091e029c55d441f87ae5b3a0a1ca03100a29b2053caa70286029c20f8467151a0ea455f8af91315119e05385e7083f170c5018467083e29b451680a70d0a2f5455f44678b86029c9ea9038883f170c053917d207110160ba83db0eaa38ac3f7880d0ff5029e2028abd15821dc47df84671406029c536874523e2225486f9111083e2a3425f89a711ee23ec5f4898a897f13e484593f92bf22ac42b9851f18a9107e2338a031f7e23dc47d8dec814f10147df84671406029c3ea8ac1151a0efc0b48771157a0fbc20f89a709f20b942b8874d1fee290c83d8a9b05862ac435b84bf10361bd41be864d12ba296283dc4f90ab259243278065109a214486f882522c61e823eac7d51519029e7df8467140623ec47b80a688cf3efc5608771080a2af42ad907b02ea119c4d384f91ffa2134428885910a60fbc86f88250fa621ac7fb8a4305c6018467c810d019202c40e3858f0b4242a455886b70de61a4425850a9a0524bf48a28a9aa14b0fbc47c83ab14b1119e83d855b15821dc42028abd214a2a341df90a90f46225488888d108ce0c12854c6b50d6e57d455850a5acb63efa83dcfbf1582101455e838714da47c41d38805112a2a3452c91111ffa269cb299039875e2afa7dfc405157a2b045168f811f7e40dc4d3892d0b8540de5b6884d2bf2148c29091a89f7f28b41e58405157a280cb0a8b6d112a213474f8ffd11a22ac44d39105153539067208a2c9f0328b45608e41a5ca29b24c5c3a514b11f561d48abe880b10142e1c3a7151910163ea85c3145a0f6420288fb11ee30122e1c7d51f02170ca868abe8fab10143ea898b14591f5653681a1080a170c55f85e722762b022f3c8f711f61f52202c5c3157e179c5018e41145a0f649f884051536269cb24806310a2209417893391fee2ac45218095241a34b41278d329c8339047c0d301158139060d083cb218d179e50185c3157e29b42f388f711f639041f08fbe9c8329b42ad8387158231a4a1d45e79406170c55f86851459170e72085c31316280a2e1d3a90ab639049ea8ac1070e29b4634874502c610944d386a5179229641ba90f31006179c953917b00ba170c54d4e41a75228b453692e518ff2f545604ba78b1a167c2564b5382664712598c1d507ae3902160c087174d088e2b88ca716a640e20a1c5d1154e050c53e8b3114da088c16048f3a9a22ac2233c4e11536441455842c1951a0f8c0b696830e9a4354521836d06d229641be83112d82119c55e82e111e6078cb9694d105520b0455883e71f021adc56048f382da0f8c86a874d06d20c44189836d044e08942b888f711f640648c88c7f032a02ec020965911ee23ec80584ae88cf05b41f190d514b241ec546422382862a9c53e8753145a40dc4d38b3114da0f8c0b688f711f615c4b41874d27524e3c5218abd04462b0417184f9157e1da4b31884d10a22164827883121be20943e988f3156212041618467153540de59892a314d92cc65988a2d0ea6069c0b4916d07d22a340e389a7019203c455884e3206e2af483e9017158141f627187450786425ca1686b7109a224cb3295f8a06f486c56090db157e30d48709662966341f454683c11662269c81b8abd09f24b6c558908b25765944560508b89f21f3c42688692c924fe454d90898b4e4ab281bc3c124362b0495d959f109a2ac4b24848118da2a6a598d07d151a422455e8b3115820fac3a493612c4648cc35a8ab10bf62afa598ca8d157a0f040d792bb101e21348ee88d114862a6c0428675206e41a42a58b30a113406483e8a8d11ee23ec90d84c705e62b04558907b257629644268db921b6464455f85ad0ed2531c6208a9b019219bc09390690176422283ed0b915820f3487289a72b3e4aec558884d0902592454d8c6d20522af406484f9188215d42ec507b8766436c55f506b844e58da81dc235048940e61ed857127221eb280cc0b9090a06ac06b9612a02b1a74b58496d8c4625b27e3c4d1000d119e2ac806508cd088e0b683cf0e9a0db41138ae92d9e0c4cb7c85bf276a2d5cb1b900b2c2e001a0a1caa7028629f47e38a8d04463fb61da8abe84473f1c47b88fb1fda1de42df83070e664074489834b0d4e088a7e3ca030ab617443a690b91582405455f8fc721924694b7081cf019229644d39583109a53447fb8ab11486138c1c0806126162af487394189f8f174480a8abf1f8e0edc52c5015879e1de49da915900bd3f3627096809f8f0f3cb7c830706ca0e64b638277044e0adc0ef93cd2bea001c8804929a7da102247cc73323863f1a0a1cfcd1252280c80a8a7d14da156c0a18abf151a560c42690df186a4b8456048f581c2049c3ebc0b923c9050e0b1855b064223d447c8abf151a28b4ac1837907821f5c42691d3030a431c8278027033a067cadd8143008e498a80aca7d14da280c2ad8abf2b0621443ed8ffb145a069ca1589a70f7e5b24521501189a240162a692b49ff70e6c85c8ac092533f345538a0314b22afc53e892907662a32494ca6d02c60dd42ad9583109a214486f87db21724a9c560805d0e8a0e6c3b4879f145a1ad40d3942b134e24a454d95e10b862ac435b8abc9f9b2a9c2df8fcd239a29f27e6cfcd1fdb29641d88a8c9f9b)))) (q (q (ReplayFast.packedGroup 6 0x222c80e936d20ce568c89e860b0cbe1d825a3c04308e92d0e3b991769663106c8254ae9a5da41d480e4ae38e9a2192558c5150ced29b6003944e945b1de43998b9323d6473433291cf0f26163c34d954b1d9e44f2508d13d29c5280e399830727ea1eea4c5cebb08324f4c00349798b3a071a4aed75d1dc5247e29e8bba91f713dc59c48f78e9a5b2a479c169112f0fbc1b4836d06120894b9f488b8ef21d1c1878b7090e316fc88d482f895e12c421492ca90531d345744821a8ae460240bc0f12e1d202e1f794688ecb1d7c3b287628fdb0f8c0b6874d21aa3d3a3f3c74d02da59641b447e5834e0fa442a47e182965c2a1f6c3ed22451ef63d887af0a9e5a8a1f6c3ed0a9e4ad2319c3571609086631982188f6b04cc8fb47a78daa001c881476ba25a4cb238ac13d2c391bd607195f28d1f087c89645e781c6494a2ecc64f0de9147e3a483f10f621b5400396f915c511de36a92910b3e4cb21d1cb550b1e2d0a1c6c3c328690c060ba8aed01c23c44b3c887c8583238c4178fe684e7135ca19425dacf2420a053c97900ce1f84414405580aa23ec47b80a71bda28b2053c25d274a029c55380550582303c55d825d084a269c27785ab11ee23ec53e81a11c961ddc34d8bc914b20e8c53685e718d2059498883011582530c3f287ed0ee21d149d6880b112e1e9c1c68ab10d6a09cc243868e87474ea412ec0a7154e01541608c0f157616ac55e84ed07465b4c560825d2c6629b212ec055157a303c55d80a7154e13b40b683cf0e9a4ed45a391ed06da296412e8838874729f402a82c1181e2aec0538aa7074629b423b89a7262243c4437447794fa2af41d18a6d058201540d780a7154e07547c08a590e2a4cbc48f8301260e1a5c7d743a380aa2cc428f89a6858311dc1d189a705822afc2ec8a6d0f6a2b048af889522221dac38f47b588ee4ebc16045d988ee4fa402a43a38582208402a42c1957e2af423b90b915820e8c4d385d914da0f34160476b80aa029c55381d910de2aea2ecc0a7154e13c485c8ac10ed201542b886930b6605b43a6920703b22aec2ec9683109e214c521888510d60b8c3c586f70a4b1c6c93c43a3874611da28fca7d157a0154b5d8223157640dc560447792ba2afa160c3d1134e2afc0538aa7157a1a4c35780c3016a371a0eac1d50581104e0b683cf21a90e8e8728054858315c45e491f323d62e14b5782c12631065e0b5819683b740fc1d1860a82872c04602405f83aa2ef202ac05f00aa074c979805f00aa074c0a190b7157d050e02f805518162b040a1841314da1d140d38abd014e2a9c34987690b66074cb81941b134e2ac405a8b8c82872af40a180a7154e2af44d384f100be01540e98eaa8287017c02a8c0b1582029c553883728565d04558858f14da31a4824924b15350156516814303b601544d380a7154e017c8ff8a9b09d60bc423b41db8286017c2dc8abd0a3e29f45ab91390c4a029c1e893792aca290c0cd85a12302076c4d382e3140601840a1805f0a3e29f40538aa709e228b40b08a9b0ed61574327942f14b20e048bd90130f7a0324438451f828631fc51681db134e017c0a185b91406058447b88fb25f61f9c3ed91811536157403190cf186229620edc05f0f6a050e516852514fa050c0ed89a700be029c553851f2302162c6368ab10186136405a8dda8a3f017c17881db134e029c5538a9b09d611de4d38a031536018c2b4851f15624f2cb2f8d40828711dc05389a7157e2a9c05a81428ed72a6c0538aa709e228b4501805f156215a428f44778a4a29f423b805e8a4b2afc292876b05e22af23b5c2ef1115149651681a1157e1dac0538aa70b66280c02f8817134e1494558888b157a23cc33790dd187a4fda479c05f0ad2269c50188f711f6029c5538a9b00c613ac59780951a81222e4d380a7154e1a4c51681a10ed616cc50185251562017cb348ac11c822db49f2888322a1205e5f7805e83b7017c0ed871e88ef076c23b47b58b725c8a19ec7492992205a0a1caa70d5e030c34c8de480bf050c19e8a031576156c0538aa700be0f4ca0e89a710de21443ed888b14da1ed49bc8a4291170f4c8d281750e9a4f6c1b6405f82860cf4b698ac114062aec516839b00be29b219ec0a714062aec2ad8143067a222c0d383d311e629b450888510fb650ac4d387b52766290a479c55b014e2a9c8d280c9142221349f8883115362f9c479488b94062aec0a18a2d13160cf40a183cf12510cf655f8a031576156c0538aa702862af4a3a884d21be222c1e9833d14da42e456088cf0e8a4b5c55886b501e2516a19ec14311162aec0538aa71406156c55e9475109e221455f869309da16ac9e8815714b242e456087690f1637f419e8e2e91172aec5018143145a222c4c5cffb14d9222e5168abb014e2a9c501855b157a51d455f869311ee23ec0a190b915821da4b2a90bf14b120ce17793a28d0b167c2d0839c82872aec501855b014e2a9c2d58a7d12ba2afc34293d515821dc44c58a6d18d2050c3a28a591116594c419498ba14a29f2342c95d157e2aec501855b014e2a9c2d58a7d145a28449c2884d1582413c342495d875e29f2419c4ef134d20361ec88f88ff70f5c47c47d58b16167c3ca4685a7aa45f4516931114d9171e0788c4c8b8716fc399935b179115e63ae87470e7d06e60d087710796) (ReplayFast.packedGroup 6 0x2f82835cff714693dee05a8cd08fb315743ec494d8e36253207cc0f919a13b5e1bc837f149938a60bd8061229d2fc63b4877115052d6e2228bf08fb316bc09f841d0fb23dea298c44526d64eb441a853111264a0256ec74d02da20a41f1906b06d91a3e347915e918b2b744624b5982ea4b22589d11f15210a6e14d8ed695f716d48d54adf86e62d62569cad32a022c4a462c8c515f62d6a462c8c515bd30eea1c8e2895bf30ec56f52af85c20b944cb52ad9fee291a951c9991822269a568c6b709ca2b42745c4e52d39060e2788697030533a66738e7308be39da016cce9005a3a2a66dd2a3099d335666a8cda99af2a2c4cf84d91511335666b823319a94a8e26685390b16178294fc4ef1371498e2f69262a4f318a43585273a45e44f4873526d8e8627ba931c5f70d61497688a91009c3742ac70d5259818e519c2d25253806e11c2927c095243e15b4029c05308e105be0b795b8a49b004c9f3524b8c3a1a0c0fa86710cb244f4a3e820b0c164404005878129f1490e1c882cca47f1c8c43b523ba906402c061522f8c4a4f5a915d4610f29485e0068178a42b188c12c820b001200fc90c9522a41b002400980bca417153caf25065a0ca56ba903c0a327c1430602790c0a3ff163c9944025809200928facb752a6247be316875ca3d3158c2b6905c8f3716343cd46518e92194499651e58b1a4baa8f0c58f269d477e0f191d982d2071a8e7d32f055e48ca8e2c1e70385423624f908ca367078cb3f51a987b610228cfc2ab054e38aa836c62320d9463615282a126a246324a5c4f71295466e96a9718a32b14ecb7e4b4f89fe2d3a8c6d6870f5d07fe22f81fea313004c0058092a2ff1c9440442df85be2a4a8bdd539040e082c39b875ca2d3173cb955167a506071a8b1c717063d1eae01d8043096501a62a0859b0f5500960128068a2bf14e429d864b271945665448a871516142c54641bd837a07924f4c4570879186e0fa903f2d0d00be30d802f0462012422e968d29dd278e8ca84ac93bf265c2778a3e84bf1bb412f44938926253e277894e8e871d0c4f44637ab5e570c31b40998c522dd2015c09901f600aa249c9df09da278a015c45b0926184401549df93d213cc4ef51558c4e4be28a7c99713ee018c51e514993562a7c0318a06a28b0d6491f51278aae3dea891c089282219cca24511faba62a52629d11f18a62a141e18a62a23f29d454a83c914c9287627489e6942b4e0407286cb099e27362c585390bbd26d64e680671369264e4c98a1d00ca285288ec41d14ed446e9728a6ea2270f5c2045103935e02d45574d719ae22aac34c8ac89ae31a5434b8aac9acf35446b385091ae143de2f885ff0d551e16345878492e7018c2ae88250fb625ca879d01d0f325a1c763415382a645fca7950eb80624abc05e48a7846e3b123abc757114d2e4624095a7233d2e0e34b8de497032e0434a869717052e065c88699170137a62b896730e6237a469e8f169f7f1b1c7df4171a8ca518c0b896ce9f5b0f34a5b42738d6e09ca4dbcfad136e019c4ec4fad80c6018458c4973a5623dda0a1c3d92df2173c0a141a382de068c42a4309828a0c2493747e98fd2068c07081c902d243ac7d6958d0a7225ca4f6c1a713d943c60a5951ea1d3030c2dd947ea17f002c85f50e5a23e417a870c6a50e093f3635b8fcca1ab022492150cf878650b2863cfd70876376a85fc485267942f680a84aaa15332f4b9f489d80c6019450946bd89aa227231bc6370d792fe67678bf8a0af1e448f44faf8172415a7d6c1c9265536363c1958498c71d347d647f981e21fe2248d57b1b1900a6014849096e304449b14791882e1e42106c34104191e063c08c6291371d1c5b8410f821e226a576c3ef15d92a3602a8a8c8d8f15947d746c38d861afc36380070c15429699786bf0d8659ec00390aaa1175a64b764b2396460c62309c7312db51526ad692bc81a315248b3409d813a03420ffc61303fd21de43b87929a77017469d507b87965cda825c1f52de1352e6a596e301fa542a4e2d03f138a561a824c1a92106513c10e82cc92af12e44ab40f981f2337281cc1332b010cde92f8336a0274a0c602500582a210d27e3c14702753efeb7a8c87890a1fc421381472d3d262e23f8fbe8f2317cc302898a858f105c20c8fc684430b1c8c4412f8e6245342de91550ef204bc3c841db87c65be40ed417782ee08841b541db910e0f8c8158c87044e420c0ed4d0b81124922466c37f1199076e183902b07c607cc0ed4c0b8ae21ce40a791732552063c6858c0a9ff7001c2e597049f7f134c4234c6d8e7231b27d7c14d08693e061f8955d2df21e9a636d1c318d93d3e880933e9e5307dc8ec4f2387863ca2771c0f1278a4a32720c4f722d138be1f480f1200a132a6fec2a9201931fe8749620975f158c39c971286d301841c181848623205c00385630e9a05a41f2836906220db427f85cf0aa246940d38817175e2eec7418081264530160d383e9180931b639c814f255245cc98f94bb0eb931a689387a698ab1b1c9964c0ba9761d82602d6eb26752f9e27f84330b762ef681f96b89777051c0a680ec97271d2c89e903f253d2d562708f9695d31d34404436186c21ce40d384ff0b9e1de45aa85bd15d11fa60e487e896ab1de40d3954b0b9e16f40d384ff229a4bb402087310ac6)) (q (ReplayFast.packedGroup 6 0x5445cb815102e2231c496873507ae1d340b6836d044a086c3ab8ffb083e5be42b183670d8e00547e3903f0a910056af8801492a716b41d6903112a50d9e0a88171118e1c6c49683671112444455889ab10de2aaa558c151076e254e9948998918f0f5c0b8816d0eae1d341b6821b0ac61d844a992150c9a05443c3892d05c6231c34a86991555254e2198ab0918f1abc5d842e394ba28d44cc869505c613e482a8cde82e305c438d8151118e0edc4fc48c78b5a511c4278885076e0eb652e8a610d2a4a2a1b3c5ad076e1e1c52e8a6116764a2a0b8c3d702a205c42dd85630e9a1d842d685d106ce077c1d6851ba656511c4c743ad87ae214c43594e90c9a454c65283ac86cf0f5c0a881710b76163c2c685630e9a1d84b7c82ef06ce221c3c386af0ac64a2428d8ae522a6225c4fc8a070d2a2ec228dc011082a054c28d48978b5a511c429886b0f0e1abc3269153075a0e4c8958d78875b297452a92df14690d9e2d6878713ea0eb498a415186ce158cb2781750e723ca43a68ff7112e054484f436786ce231c1d78a26918f0f5c3c383670e7252f485085630b5a174446381df29d227d4990909f12a64c62463c3d70b5a0d9c85094bd26a64b0432687391e52158c17789f5288e058462e885110a6304416b88250fb621ac5988695075e1bdc53b88e7118e24fa62ec7390ac61d3484c925121ca55641a8805d027a4b12608ca2114724e145254b6193fa0e6c5314805900a2a02536c55b28d524fe54084ed14f11d0696b8741127d0eb61d68bf116c2156cac1884d16da59549658a80875b0eb45424a0b884e342a4fac9fd13ea4e145054a1d9416304453049ef8e7231724f0c0e514d9252e02a85a9150628cc9c28acc8927252c24989e1143a27ba797c6612c5d119e3a584669a231d746d09161228245ea5ccc59b0b2a500c9044b41acae269c8be89a90b5226544ce9385135d253e8b294a08aeb15d47d6494b929e252c5cc84eb173d254e09e806125891c7638e813f12a5040e115837b00c2506207cd573020603e2599cf2f1a22091c7624adb96822ccc1cd8ada98cf0f24633510d9e2e44341c953658cc258d22bcc5790ec54d8652683cd14454d6e03b940c832f01cc0cb4dad9b5a0db29abc351026e0d2a9a9cacb14624e145404987930e22fa951d2a3131d40be817854d08a221f2817d02f09a216848b3535189e22ab29a7c74b0ada58b264acc9505994cbe1178d04a657598cac184f90ab6281a994c4f92cc53ef67868fbd048e351a993d3f12a5d4c5698a8a4ea64326744ca89ad135254344d75319948a292451c8a4b2a1a28828b4c59b2412190c8b44f799ef20e2c7a9531594c24e1451142e393320b8c52e53138ab61efc89f9582a61f13bc27c8aaaa6173cf411f8fe29c5b4c2c52248a7a6264c3c71688a6a6274c3c682822d1a214c3e6968e2d1dc14c365668a3314120e6c538530b949627dc510839b146d269627084f913494c0618d8f16a13f0d4484f834ca58b156c0b0962b288d43961a090e50a35427e1a0973ca0ab52d4b314015a13e415400a81949663156c279806716612e5e1ed87ac918f1fc47888149172e1f5c24288c682e3158c0b84b518cfa1b5a20fc16d083d005600a8b509927476c3ae9141227904ee2b8874d02da04ec56e836d032a324c15580811d9e15228e6c5bf2589321e0ef96c681df03bc64351438e6647ac5e491cd228645042df95dc83ab15c40ea45c387a2495c87d8227056e4f3415a8277058e44020eac5c303a94bfe91f8b22a5fb0a74379485b8aca216c3f09484a48f1cdc1a84c8788a22492479c14f22290c262dd84270a2a321c39290bc80eb173c5809247061205a41f788f301da5cfc2a580752ba911ae27f873125da11ac3b052fb81c6527a97cc3dd18753a167488e8506ae39627cac6db1f294bde6688dc304a6377a8f9c40f23e62f24399874701325282977cedf1e9a52c28bdc56d03d925ce27a89729c5303d4714512385f2448a653c03b22f5321e20c8c868623329c1884fcb87863f2a2d7c4d30b5d252e07a894aa42b54c490a517f8ada5912173c2e72419387628c8e1ca2ab1d1c8bf5049894e45523c8c6090f21226e3ba889a84ff09fc8244b938a822e4a47ac79111e920beb13882e814f157405342cb87ba0b2a22ac59508a9321e3638c8686030fbc18051d78e96475a570c3df15c1280e9a68a0283ab10940ea4649847e1922975c78115ca1d82076c0f1000e03b2944c78326f5466e33a919aa48f15bc92350a982d255b40a2814b01da42a24ecc4e713b11f8e1e287e2a0774a248f84e3183be38c214dd03b2a363ee214ac29505351916322870896d31c1c384865920291f8e40787e3209e437c2bb857516d14b7e2769528a5bb4e1451952db81e22692969d385146143f60f08e988f531cdc9cc468f8e924cfc33890fd0e6e4cd43a787a90d1d4b2e3498a78a5930b4c5234fa19c4a3e342848fa0a2b7019c279864f22b54b1e9d094b514194b0e0338a86a5831ce42b19244a57b1c9c96152b7843e4d22598c469166206028c6c0a323194ace1ed96f927214ac67a182311a912d6e5158a772622299a2d7c41d0b5e2d6a923c16d029602040ca515f9c52453c0328a00a23f4d94923875c9daf491c21c870a996f3b5c4fc837113f5327e09e914d0fe9125664f8cb7092a) (q (ReplayFast.packedGroup 6 0x2c04008801f003a005c63d88d711ce5a5cbaa4b9796ee07644b280070b962c0420a8011003e007400b90b9169a4bb45cb4b4d96ee07645a680110c0217cc5d8820f1ea21aac5b24bb192ca001c2e58b01082a004400f801d002e4aa45cbc055121a23f42a98c7b277a235a5bbc15d03c52d964a286c71af105765a6815c8d5315c499b415d96c6001c30085f302ba3b3c94c86cb057a0ac4354895496c7105420c971a969b004400e80bc907b20f47a982871f450c7e18f834c916b22cc4d388b5250a22c25a0c8eb11460b944804b038032004c3eb89e121a92bc61f190fa95a31de439892ed0f32426c9b641db860e0d2c1f181db29ca25b250ec3e30eae432a422c5530b52175c42c881505ca21124fac203248d261e33a856d130e44f495b49dd8706154c2d485d710b22054426918b0786058caf58401046e4892422c9dd080106e63b8874502ca068442281b893a31284b424987a27a4974975494b882a3424309492d881220cc0ef492983b25b1a43fc87f23b9231e2d6927e87130e2472d489783ce0712443c275202521d6407881310624444a73450f85a2143c2d8483d84f60a4c7b9483990723c4c1438ed290730a0414c8f72901b3cfc1188d428e830eac1d88a748e2b1b6c36e8fe2890b02e42428b668de35a447d28ff30dda3faa371ca3514760e9451c45c38b863e447cc86dd1f35170e2e186e70dc23e7a2e1cf951f2516c65bb86e50dd63fba287c6e30dda3f9225fc23f1ae9107e6688d890496377a209d4f7243110162028299052e35b2202cd5b053a39221edcd791d8e353c7a643d9884a36121e7c27b1aa614246cd422385220a1471085091e8d04eeafa8ab6802b00549d4822302ea0f6409d874d101a5b3c91f937506da37f418e43ad9462281c5788a80844712fc111816d002a45f409d85d12cae15c48f68d3500aa2d04326871b0b52400443a885910a604f43e9886b032a01749d4935305ba13e466f829d0219088e2e881df222506c60d8827b1c05050e11d8d5c802b088c7fb814304460eb417a9331002a04ec5198a090ab62a0c566894b270a2db42b185ab109a4d0c55683051592282c2798aa0875b00540a1813b1466282454185d1135a077c5b28ac9206e46a456642238446005409d8a83075a24241ed92b3292212d2111c143079e04ec00a894b07b22b3402a874d04465b64a60850f156e03248588ac88447088c8d08ac884470154504900110a621ac42c87d3149226b403082d50b5213e4086829d19be2fd432696ff1541050e1118015159a0f3c02a85a9002a04ec541814325b90f3e09d801515c62a0c1d6c3ab14bd0b8e171828b053239e2171ce3f0526392209dc9d10275097614e8fa2827742e409d93d10ba2321c209813ba75204ec2e8883d03be469412e8779079e519c1cf82a3276904ee12e93b50ef20f3cb398d1102761c5402a42d78006340a12ed3a5002a26b456685d1159209744148a091ffa2134b5e81df234a03247e694d1156d097600a89ad159213e441c8a5e843735841458d5a82e315940b8401585c6596c171801504360bec998421b802a086c3c383db05c638ac8dd91a9080e0a942c6859f0efa047c58192f5075e1e6c49f421ba172005620280150ba20f5c494401587ae097438d874d002a0b8c202821b0b5a4d4c34a8055200227d41d7884d10a60bbc54290df10d60b5c51c9267213614f453b84f30e821ad435b926901ca29ea16bd00110a621ac42887db104a1c6c16b915b14ee15b4922864d0de21bdc35a86b7127e578453d425d802a086c2d6935300aa1a542d69001075e213c54288852515086e17183cf27d60f3cb7c85c3002a0154800884f110a0edc429886b2066213486f83cf2df21d3417184050b5a261c50e83ad14ba0bbc38d888704ba086c5a6909b0ec2294c57284f304ee48143a0425d8e3627e452e9001109e40cc4c388510fb620943a68a3522b6294c2b68f110ec219a432f889704ba432a202c92d05c70b8c202841f05c60f648d0441f85c605d41ec874d24ce005402a841f0b620b8c0a188c7141b0ebc54048c7a002214c43588590fa61a541d784f905ba283437b8a8513fa28e435a86b70c9e0184463441f85c6050c00a805527a240044278853206621ac9518a1d076e297456894d114ad0b8e2e8841f03be46a42e8841f03be16b417196c70f0e4c844fa8b6316cb4fc45b28e29264d2d8e3c385d10b5a107c0ef801500aa0b8c80096c713ea4c84429886b10b21f4c9a98695075e13e416e83d729d22a1451c92c715a201845fa86b5118f29ec08688c714ed107e111841e8b630ebc4ce441fa752107a292c7690b620ebc34a8a80883f005402a900110a621ac427888505c61e1c2d685d10ae2104c99093530d2a0b741d78cdf150a19343b4915124890b8e2e882e31c6200543c393e916610b8e2e882e3083e077c1eb94e8883f05b417183b7075e5a0c52742e387ae1eb41db8a5d05c628d43278a530e9a15b420f852505c52cc61db8b6295d3497c257870b0cce4e0a558c34321c9254e152967e918f5784a454889aea25232363c2a505460b1a28dc69517e9107e4a98a5c802b4ea400a41518ab61564500401582a200541b3c3b714b9005634a8015028605445cb965b15d20d9c3b483b714c10d9e2d6871b0f16222488885ad0a3505c60a6956e802b) (ReplayFast.packedGroup 6 0x2c06003908a95e7001cab54ae5800e4a0a50cc007209527c60038c6493d7001c5f440d1800e0342498c0071261279e0038c3093cb001c9014613800e184a2a4c0070a91183e003860e931b001c5794983800e5a7a4c0c0072c151cee003873a92ef001c8b74913800e244a487c007121d25d6003902c92d3001c5724967800e4b624b2c0072105035600380d48cdb001c3364941800e4c22440c007110124e60039208926f001c8da4923800e4402490c0072321247600390aa922f001c8d3488d800e2232485c00723092426003912c9203001c81f487d800e21f247ec0072015182e003860a8043001c01048f1aaf22ab2477c5191bd123ae2fa959691cf33dc75b823b1d91237614c92b091b7236c78482811edd236e14c82871d9922fe7ef8f39047a3eda2f9c5f305320a746c042499f7a22fc124824b1a6522fe6878ef09177047425748b98c420c7a45ad1e5195d22ce1438f4a91633e6414e8db2915f0a1c1498f48915b4d8453048a9876e0ec454948a585320a746bd48a3928a0a946bc432f865e0ccc782437392460dcc1be8381143121fe22b8676908b0edc1d88b248f8f40348d294cc8f231e4451d837314c91e461be8371146d1d0e2b887608d8f3d4c7b686e51ee918ce12a9536864b0c94319464196661f1c11d932e8c77001cacc86ab0c0619f43b546099da20a5c6d146018c02362414e8f128c030a6430046059c9a0a047364601852e37922f9cf01052e3752297c29d1ad10a3677a828f051a3e12292ca8516c2289a280c5250a0214bc26c84e3173d14be936852593d6149427084e513cd14964f589e509f22e6a280cba30e8613bc5ce44d1a4de03b2262c0031d4912f6800913f224d106605f8944882f07d40f8940e864723740fa81f103ee545419783231dcd03060608890882b001c33e86412412182c3878794876720443ed880f21be413c90792bf23a50d560038cf4863f1634a1f42c7800e07d49ef41d5852e3b320dec1650782154c43f415d800e005439991eb17923ca491f861d0c26450ca508155172a098c34f868302ba02cc747906f063d057600391eb002a1ccc91f914329422f2430e815504c63ca45ca86830cc2075491d80b282ab52843dd8eef0415043681d8a80811f155c2d485d710b2205442690df231613f40b183790e8a0f0c86995eb244a10043d291870ede18da019c0070f2648bc2dc85690c75007e5188a0715960e6c1e28a6f11b604f48a6834d157a0c1c2d49352803b2a041d58a5c802f072c0038753002a15c485a852f225e04f400b8c0b23e601542a98ded12163ca4482871b0a49005e0038753003a001c29790b500660eac00b401d91ca37b200bc8dd25f100461e98cb4800f245c003815d11f9001e00e801f0a02001c00888af021a1e4445240118a0223ac00385010ba20ecc0088017003a2d24047801f021a1e440f295351239001e2808007117600745a48977003e17441d98011002e023c2629534800f05542e883b30022005c00e8b49011e007c28080070c0a18242f98c550d861dfc1638e2b037a0d54a9a88ee86ab22bc1d488ac82ab0074003815506aa22ecb3d88b886ab05542e8801d06aa0ecc00880171692023c00f8007082a105c976967b130624e44bb44178766004400b801d1692023c00f85010c0a18242f9898d12ea1b0ca9a82c7037a38aa1aac007082a105c727939f1319055600e8007082a0554727890882ab0554283975682ab17441d98011002e00745a4808f003e10540aa88b1117222cc4d388b5083a04fc69c88a9097a4d341aa415591e2055400e84190f22248220cc01f0ba20ecc0088017003a2d240478501082a1064031841d19d613163c881e48833131400e4155803e1404475810d878a58544f888950f461ad4767401f876622fa00ec5010766004400f801d1682239c05e8155117e18040f3810d1aa2384c36382851c2104361d988bf003e004447388a30a0205543008965120223f49fc885310d621643e984f91682001c20c8417108a33e408680c909a21ad497e4845876622fc00f801111ce228c480850102aa180447e84f903ce05f474446019202228c008801d017a18042f98b630d5a23c44228b650d2e02d45ba8d571b8205f4667490d85323b82473c6010be6105497686ab0a022d041d98011003a02f4b94896903ce2edc73c86c72e892116451890129f623c2280c011003a02f42f9850111ce2554174884491cf3d44008801d017a105420c86010be61aac42e86ac8a033d44008801d017a0ecc00385cb08321804280801f0be6005c7728c890d8e243447386ab0d5a1de42df840b16c64962486c017003e00740088c890be65b2410548e78022007405e8b6491bf3b94203484584162d921d9c8450766001c20c84170812103c46bc2ad12cd21164758937076642dc47388fd0f0e001c2e58b010022007c00e8017114631ec47588d72eae0f049df890d0e92496c57c8901108a237a473c3b3216e23f44b28787000e172c5808011003e007400b898118f6239c48643b3800e172c5808011003e007400b8b4d130207340e5896511fa31ec475890d0766239ebab85532076205c47343b38022007400b80070b962c0400f8c7b130224341e1841528760ecc2a9894111bd2d360038b77172e59a45a64b97972e2ddc0ec88fd082a4bb402a80070b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac4778ac90ed216b48ba96332b3e31042ac930f156a03248148a9e821b007c00e801514de0e6c56540c19596007c00e801514de03045188c6d0736281a060cacb003e007400a8a6f002e281c2ad80c1159216b408685630e722b2400b8a070ab6173c47f801514de0f4c0d3958310a2599c94487db13561efc5238c3b05d2153c3a3874b16c64ad45cd90ef0406039c3ef86af1af1030600f815d0039007e00f8a90811f1d340ed401f959623fc14a89ab075a344400f8a81011e281c2ad85a7018240ec2eb8a6f10b220545038821126a4ab2060c55b185616a42d685ab157a2b24555914d027a10cc53780c123e110ce21987390ac613fc0ba92c11732500c48945a7811e281c3b8882114624b4c49596152e0216a42d5889515922af455587a30ac64534802965d0d6a052454f84db156a2c94af9408f93d628c49c285a70b5246ac55e401f959624a45378745052a26ac4108d11075a279c39987d9140e0de42ad801f06c22af44ee9001011e291c42c8a9f102a19d420082d106bd1f6628c8abd0b521f624f3cacb0e8a0a544d588211a220eb447f8ac92d9a281c4f58c6d1462438c55e492995960a544d588211a220eb42e896e1228e246e1f190fc91571d3439981db860e0d341a5803f03b520861df83c3078a2a04537925514611f662a993bd22da28c214ac29515961f641e1892914dd1f6641087d9159622ac5378379140e31b455e85530b524efca1d903b14622b245408b9f226122ae56587d91042174407a88ff1236078c455956107c60bf45ee491b8e9a05d45ac83ef0eae291c1c18a0700ea58da455ca8114624d4c49585a90b5a13d49878abd1a9e2b22410c7d9159622ac5378d111252246c410492987720efc1e28a8121ae28c248dc80f1026437c8888d5129b62b22455cd1115961f6448d8a07078622ac564943b18da154c55e48ab878622aa48dc3c30e8a5b3456488ab9aa2216440a882185b210023eccac30fb24a6456447d9803a0ed45484423844e248a1d6cac313560eb42118acb1356281c08185690b7251bc8c0901f14622a7c55587d914ba50bca14911b15011f661d287d9150246bc55e4423803a2a421d6cac3003a2a44b888103876a2b2200ecac317de007408181d3159222ac4d5410395960074564876917de26ac518842314de1d1448d8c41075a03240658ab507a2281c4d593791042040c523491b959226ac0ec88aba52e22aa211c01d07022b2421189291419108e5f7801d07022b244d5856915c64f943a6876300aa1c6c3268423246222ae55586af018622aa211c9ab22922a7c211975d15550e061b38ac8803b2b2c60785b9140e279c52e801d123644e4518871b070251e45378fff2ce62af21c0c223148e07ec1c08ef0803b00744f3c8ff13cd31fe17482228fff1ffc1e194368fc30f8c2a483e329250a5652e83b115210a3e6bc940f0d064a841c9835114b90a3690680bd12ca028c1cf4193851e0a54146414582d21f840c98197028a03b4b6b8020973f28c45cf83a715012e7e2b881690ef231fc1d88a5d1b721f845cf4d51a00221bcb248abd1556353eb2e8a9e98ff07244d581cd1586291c63f8d118762297263fc5192dc22af45379001078631fa687cb630ec1342e630827b050230ca67cc11d030d33d67f68a8c99870a441498ddc9427320c84a493b8162088ca58451d9ac20a4c6b6424d849a1474148827b198509361268291050a24ea126c24d04f6365c0be8d52932326445098065143533ae690828519a132d66b9829d1d69088e1118caf8e66523a581d4f91d7124ee7a2817d1c41147666282851a25088e3468421160618a4a9e820b0f76002c01f851d1276101c02a8223071e53e249dc421160618a43dd8caf0d1a54f4105803f001653e428e80551276100c43991eb11f24bfa657c68d160618a4105803f0a3a54f43bc8055195e24ec201922a995f108415091a122852c0e5e4842091672c0c4598f98960709ec1498f6e879f0f3c14882931b9e378c2848d56940b1de4b5f94309277359c1428e611c2214247354223844636921e7cfa1053a24ea111c223079e24ea008c779002122d6346947d291222d206ac0bb01a90c5e09c8395122a0c5a1e5c6890c1506665f78ac716062fbc5618a7f17e206641e58e9f0f4658ec559419997de29fc0d083cb00be06645024b03acce2fbc5174007800e2c0a0edc00703b528760038a1c930f001c4c34887800e221a5ccc00717312b860038ae09927001c9ac4c89800e40ba643c00722d131ee00391cc98cb001c97c485b800e216a184c007061131760038c9298ab001c854468f800e1a3a61dc00725d52da60038b689863001c61d4c11800e492a605c00724753016003927297d3001c92e4be7800e386a30dc0070c352e460038b90977b001c8b3476b800e1daa508c00714212eee0038f4e976f001c7df47e9800e1fa25d8c007177904be003812e975f001c85e427f800e09fa4e2c00713892e8e0038bba973f001c6024b9d800e2eba5c9c00717252e6e0038be6965f001c5974301800e0c025cbc00723391f5e00387d6972b001c6b74b77800e40525b2c0071c952d8e003913c96c3001c5ca4b4d800e4cea4f6c00713d91d3e003874e8443001c1104455800e11523a8c0070ea12d2600391fc9683001ca264b33800e394a592c0072681) (ReplayFast.packedGroup 6 0x2e3c73a8deb01fa33b25ccc0c30c01111e2ef844720892d66491878095631b2c55889cc96ab0c1c3424b25933e2a24543968b147505c62a6932302e2174a571cf9305323b6a558c6cb05462ac256dc28b1df52b2e1458cfc958f0a2c77c421b958e0a4410d4ac784360a5c71f4ab1a5325d7438387090d061874358422d99c6339c1168ce094db0ea45244a179baa0a4c6d849cd899e27342664a0d92ca0e824fac65d2c5d27ae5d48bab0b49276663a8c770b49270e29d95fc879718e41e5490b89a63f5a3a0c741149e0e9c52847438e9a1d0a45acd69052e3912049c457012509061208d2890e32a9c4d384ef09b22e8219fcee11c4e0cfc7d347ef82661fba128c24304a2092c76a47e983c6393237ac505004109461288242865b3a041968ea886730ce427789d88cab242cb1f463189da1384552460d8dfe47b22f3d0670c4e1ac22e9c147004110564a08840881b1a0c35840618e8a0594447806111210dd68008a5886cf13e4963435f8c1a18d411f8654851f188cb6a938312a9035665b89ff14a20dd4532409d84f2069c5de404fa0122a3a003c007009e027435a86f501aa0ed4589409d809e007c20680d5013a2a3c14784f309c22a1c8828a8a851f001c06a840d013a2a3c2d68a95009e007c0f8828f14ca1d1496b88952222174c53693a1150e27fc9528a8c851f013c06a801f013a3fac0f883011fee2a1c51d906d0c9e3f8a09dc629210902761da8007809e007c20680d5000e2b145668a93013a163c2dd8abf02762bb453890010e8a0f0ca9f409d800e013c566801f013a04ee35a86b702750276147840d000e013c06a8a93013a0d9c20a835f20320e0220ac043095d0d7e0f88ae5041e0d7c10543678c5e12ba147c40d000e013c06a8a93003e07c405c80bb05b62b9404e828f06ce17b42f7862f20361b5a1b3c1f1270654dc1afc7e90fca0e02147cfa50136047c5f58282813b173c31490850d5632ec83381a70505001e20685bf013a22d4003853700760bac059409d809e007c1b382db0bce001c2df841510e218a404e80b301760a3c1d38b5514f5027600388710d3e18a434885bf082a013c00f836705b6179c0f883a7150a1ccc3ca87d510ee24e4318809d14ee0d7c2d48a7d28e224d6175820a86bf2fd45b08a38813b03d40d7851522420d7c53e8a7b04161384858822b04aa3db404e8f3c90e316fc0f887970f262dcc41e89f52dba02e405d8ae48bcf0d9c00385bf0bce105480445e7ab620d9e06a8367151d10563bc81a7138607aa1f2c1a703d60e7c1f294cc86cf24d42df80d5009e497c45a8367017614da1b3ca51003e21c454584e1201e4bb464f81571c710a3e2f385390902448406f81f101720d9c3eb828f20b90d9e2df81f101c657cc24085e701be406c20a8539190e0d9a49ac0070b7e035402781f10e6627ac91f87950f2627fc47e87770c522d843468a3b2a7a54748bf92c319d5001e49a87770ef22bd42cf885d03e224d42df87770ef22bd44fa87931606002c314820b000e184c82e49f58b3e16fc3c684b0926b16fc07089350b9e1e5ca5587950d3e0d0c4d58af529f2031c005820b05d6279e5f08291190126ae0d383e9286124d629b800b16061de40d383e90f2a1f1c1ce40d583e20352165c4af095a18a424186aa81ab073c1ee8c6505de0354165491794a6193c51a482195461adc54c46f78dee2acc26e8a9c8def13cc2708a988dd31bdca5a83048b872b1c35b8ab28b630544182450f8b86143c37485b0900b2d8c5a745d785762552027c0e1009e1a9449a85d7024e12bc3cd925f0d1a468c40245d7809e24d40f886a501c2245c4c385d70c5e20843ba89390cba3aec8704821809e175c92f86a501c224d448b8987093e07c42428ae50b7e0d9c8d18cbd20b9175e02786a501c224d448b898703e212145728821023616fc255831f09061e6449a81f11a8a2bcc32e85d721c1261e2df868d04160c7c65549358b7e1a9417c868d095e0c7ca838798809f0bcc07081f1126a073c0b781290256013c410c0e1122e07c441081bf0d1a525c8ff49358702038448b81f1034e0fa480c8bbc809f013c3eb4821825202e441049298ce21c1248bc03b006a049a410c16f16892016044905c8fb3192c30545d78cba55222d3d25f09550e061418a75075e2a4a1b3c5cf1cbe0a560f880210fae0a521afc59f0b1a00ec14ac04309590a3e0f88917156249ba141c3b503b70e9c54141b9ab461ac20c0cf671ba20a0c77e40c195b6285a030c533088606e200fc01f003a00545378acb018201540308017277e28c2030c1db15920d9c00f80c1159600740ed8a07002a29bc02a8ac900c20dec52390e31462058c2d4855309fa1d1447f85c107ba599c17489ab265640ec42688511502437c42187db034e4a2496b84430d6a0a5402e8181027a27d44c38a9f21d6461c1478ab5040203c4644429593565c648b58a9e80c3281c00a8a6f21c628c40b185a90aa61d1447f83dd2cce26ac99594072076489454f8a8100ba01840d39289148e0ba433a8f2f12460d7a0edc01f003a076c0ae8a5c83b7007c00e80c100aa0c840ab8a07027e0054537810d86ea38ca060c01f003a04345188017140e030452e8acb002a29bc0ed96731009076e0608380821b007c00e80c114ba00545378acb0e8a0f340868a0700be)) (q (ReplayFast.packedGroup 6 0x5c3c65b41a393320b6406f8a5d2eba295406180b503460bb46dd41a381be2974bae8a550346428c4ae8d1083470fe43a0413381d229348f8889522221dc41918fcb10de592480089f914aa294c5db8a5881bf03a452683f901be27e406a81a314b6156c0bf830510b22054099899903ce0b9420083bb0786293c8438a6082670fe406f89f90346296c0748a4d0ab605fc1828859102a214c43580d501c204cc52a82db1fc2100435a83c30e820fb4530413381be27e40d18a5b01d229342ad817f060a213486f81bb14ae0704530813307ea48cc3a48a5f0f66071635a85fa83831d1486741bb81be27e40d18a5b01d229342ad817f060a213486f84812c4638bc53091f1149d05fe27684f909e6138452a817f1331068e0d185692536407c0e88a5509e226620d1c0df01d20fe406a8fba82ff294c8b88a5681bf03a4526817f149e068c53091f1112622543e8886b222206ec52b80df1332070452d81cd075242dc52f41c189f221bcb2493f914aa422452940df82d2072441b92fb14b6037c52941bb8346298435b817f149e03a452691f1112a44443b881bb14b6124435e88d120022954529965d14b106ee0e690b702fe12420d1c17f07ea48cc248417f81d22934b87916d07d2205c85180c91332295c52d907d202e2982074c17f14ba1fbc53080e90346266417281bb13f2469406494d11fee295c51a84e51d161f020ddc7ef14c203a48d280c902fe29749088a5b29a20c4452b90b114b103a60dd8a4f07de48cc07441bb87f2293c0e0817f14ba068c4cc83ef02ea173c53083bf0376296c0f3874d0ae223dc56b836d038a295c74190971b2a21342358374838b07041fc817f034606ec0ba874d07de079c47b8ad71fee15c42e7836d0c8e4874b1b41bb838207344fc8a4f14c21dc41df817f14ba068c4cc82e507de05d40dd81c7201a16740e2881b08021adc407881114ae437c3ed874d1fee48743d08e292e6507161f783830cd61aea0ddc3f9149e29841df817f14ba07040d1899905ca0fbc0ba85cf037603c452b86b71fa2365415885b918d61d5c82041c1834626640bf8a5d07de05d486481c5149e03240788a5709ca070453083bf2eb21adcb4e8893109a20d42619275286615cc5298a5527f248d452d41c182ea0fbc0e085a32192293c0e2817f14ba068c4cc82e525ce56dc15e83891ce1068eb9787ef14c249545278771077e05fc52e83ef03a2072452d89f90ab603840d1884d21be5d843d18a57044b1ad4a2d41a386462344a3a81a282ff05fc81c8a6082ff0fbc0bf8a5b07460e320bfc17507f217441a2817f0fca293a0bfc52114ae0d141a98999064605fc26a84db034729541808a5282ff1dc41df852114ae0d141a9899913f2156c2e883ef035e0c8c1fc8305109a214486f87db0f4614ac3d086b50a4e03841798aed03463fdc166819b146a08949aa817f11ea29521a9c9f90ab617441fc80f509c6079c18290c9109a214452790df0fb60efc3b8852b06d241aa1a2c353068a26621a9c5830f92436452a83ad06a646922c1c5830f930fbc24883110fcd160e3bc83ac8a4353441d6c3a7149d06162d596c281d30ea452f40df81d20c8cb248d55133229540718481037e05bc06f87c9004105fe02e838302fe04f4115817b0f3a06143e685210aae156c94085830ffa252c04a80f5142a0eb24a5d03d12ba2af23fec55b0aae2aec8a68ac48b871ff490f45838a421e94940855b02f61e74a168583153a1ad451790250b85160e35a8583012a4a645199025156d160e94c8a33106e2ada0b0c161078a1004853880f1022160c86f87db2e621e822f1c38d142a2574bae80f507f20ed4ac785e308c523ce3038b588afb05942be4325993e343a117c22f0649221e4a592ec864307d444343098642443212fc8f3061108e611c825e926f327c49b4d4f847a4512676c3e321fd1e1638b87849097044442543cb83ea0f2a479c8f30645327e79483229727445419141f783ee1c4c3054b019efa2c0247ac2f311e90a6e115829a84ff0bac13f4a7d8a8e2e4a053c4dd014d21e6794887894d3447453e48bd88724c7421d8d78871b0e3445e8c9f076a28221c6c95d142a5d741c68a691a220bb467684eb1f2d344607a8bbd012a030c7bd4ced942a03d41fc937f05da299c73f83c31e4607747c3877107d229da534c2d914290e3650a856912ba5d7416c8a9700c603d41c68a692686025451f83831a6532ee8638fd7016210e465d4c3b81e230ea65dd31d1289327e2b485b9193e1c8c3978cb918ed285650a88a10ad232e41da89ad0b72327c391872f18ed2856bae903d253228541da8cba997b0ea453b490b883a242a65dc2f3156e32ec33790dd0e1230f433e86b099772ab476b8aa12b1e242a655c6290c461c0264fc569220e1e4c8e08c878eea2d2263bcb4918eb24e43cb457b8af6434a2becc750afa15ec7d64c758b8a1d1429991828c33163430c4c419562255261fc5f503e2180c3588ec698771b2c4e64c2b876a26b2607d13307012fd601e80bc97d7318413d828718f12ef607a915e96ab2d540564bab876a297a5d4c39907012b2e5658d249743016c01049b79ff24f82322c63f0c89264e4db8992973f2e7c76482991eb52e7e14082871dd91e161cb878497370aec3824b8f971e30cc1498c3e971f0a2c14c8c7881fb) (q (ReplayFast.packedGroup 6 0x205691786b087b70f6c55647cd87b21f342b4868303ea18a46088b630ec5109640a88110d0618a4358840b084a077c0fa8b64902b204417888149037311462385a4902b0f64a584813979a0a2c5e348118d061ff691786ac8fdf0a942498dda884b1a0c91786ad084a1ac23f3c2971db51f263d99357026e3c5c060440b8f921a0c20586b10c520f6410d866b08171f24a2e83d929721fbc20590b705460a9417787e68fdf0a84a5847e7892622d23e8c28b1afd1f3617894b0827304e409a834c8c13182414282811b0d1f261ec86c7ae9a35ca33ccc61050a2f0a1ecc0c30f9230b401d953d253a08ac17a86c70db20f6493c86790cfa1c2412c87cd04f63e5c7d28f2712ae38023e6cf1f1bf63db44ab8f748d8f1f24a9e86290d5e4c1c06182f500764a746168bd5003e0b2412c86c72d2209ec7d247c981861f244b1915c8f933b7c061811f0c0919ae17886ae869f31141458c80864f0d3c19380c08b4f4ff42d345178bee17b4335414f829e145a3e0c25311811ece1a8839301811e9660e829917f91e8e77a82971b8d1dbe37386e107591c7e230845d1b991ba66a182871a35185630a89a50d771394559466b8ac60c92323ce95053a3592280cc1317ee142461244938a02410c24946378c6e13742798b3c8c6f2ce42708b368c2b26944d4458384464f3a0a1c2790bde17fc0aa402d805a54e42c18143053a358a2c1ce8d1cae08ec677402d805a050c72b823d1d59050e001829d240e050c65f45739c8a0a647524531ad0e16921c2c5430a7e14145d0405b8a7214f402d400186b200041c24527973e237429388e704760a1c760452b8a560a1c14c8eca8a573dac1408f008a4f33dc1438d008a4737541428f6a8a430a045fe44c38c5257b225bc4b71b3e0a747b744b7850e0a146ee446b9eb20a141408dbf2a7a3baa1c4c0c3066d072e0e582850711118e76482971b2d0f6e05a89ac875b378414b8f0e87130a046c143758d0649e219bc8a51b820a5c7764269850e3792126cd97050235ea0ead4a71b4d072e0ea8d9e81830c040608389081d03061ba81cb2eba0c0406080f503b2100c061824d1af2503c19b83bb0016004c341826901190cde18083750806030407a81cb2eba030c126940f057203e2126c0c101ea072cbae830101860dd420181d9066e055c1d693fd001600d41dd824d13f10eee3418ee4875b076419b815700aa497c07a975d0186100c4aa83cf28160ae401a80f886eb0c041788374874715c465c4345868a3b7a1c4c2f106010d4e0188039031d072e1808b53274a072c1a98a4f144629349728a6086eb101c180426985e20acc772826704d219cc926425f96122c145678df7141d097612e8dba840f33941408ce08397072c97983008397072c18082f71221072e18081cb06a603041ba820721b6296c4fc8a35149a4c4c52f420794b60c041ba820703960d4c06080f513f228d4526855b0f7e1f6c428958314be1a9417883da840f0d4c180822324be5224104947d040e17c48f2800d063650f412f43758602072c1a980c114b629544fc8a350c2a29321b4c7792de650c21a9d3a90603033c52840c1819e29444cc830116a62fbc21281cf00be296c00a80c113f216b42ad8a2314c24ef45264345907a512c05943019332109438f825f9662297a0ddcedf270602ca0d1c0c92459064e3ca8c870f2504ce1e18401101e204c86f911101bf501486940db9d6a0a6472640d5878a4aec4079620819f033c3a483a701b6293a067c0d51446298406f8a5d0266064c529855909e62344217892b109a1ad435b8a4f257659b452b8a4d0192068cafa8a5505b61a5c37480cf122d068e06a83f90266288c53080df14ba064c52988d1109a4aec52684f31256293c1f185d1078a078c74c41938266064c426837501be29740998193109a061452a965d1755064e06a80df14ba2984511966d2c22312c06491e314ad04ce5d580e9a532296a06fca6101aa288c19180df149e06840748a5b270a2ffc2d48a5f0e422962074c0d507f203a206fc0d514c20fe406f8a5b01d3285407a8463142a2574529975d14aa13ac06a8a23078a297c2988a57156240f452c89471975037e53080d501be27e451183c5064603a4426900114b2064c09980c903461c8452f41a3ab06536c29192948327400452c86b50d961b1452b819314be16b43b494c70d7a294c12f8a5483270c8c390413381aa03a4426900114b2288c191812f14be560c2ac8a53208619bc52b87092cc20bcc4cc40e981aa288c06f89f906464aec526816d07c60ed497887570ae2297c5a489370ef224745b9937a81bf0354511817b071a296c1cd8a4d07f20f1448d40d587f21d040c98a5b0646037c52e81a30e42296409989f92002216440a884f105a213486f918b01d20fe406a8a4d02c648942a984fd0b82436c9708a5514c21d141e195eb21a61e94421840105261dbc31b84b7052240d2099c13322da0eb20d1c19314b604cc06f8a5d0646297c0d1905713f1068e0748a4d0752580c527884d25c2437c61a8a6083274144099cbab1332068c52d81bb14aa037c52e80e9149a0fe490086a50b7e298409983c3149e0fa44d5901d0ef22264b8494cd20c60a8c6bb819283770b6406f8a5d01d2293443790bb076a213442c80c914be437c40a91fb14c20f0c8f88401149e) (ReplayFast.packedGroup 6 0xa944a24069854a505a007c569001e2b840398069001e0a342b4865105fa1d243bd877d06a901ce611800f25261634996833d1846029ca4792930442163499691bb0bae15a43a48763252616dc03480a71846088425685b52c1216342c7920707424c7499680730cea1b541b540a78442029a19ec7270e6e1e9a00dc01b132108862b487492992308c007828d128218ea0afc81305220a5c6194073801e01ca034d03d17de15a4146901f09660cf424a8069014f3b1c949858d23760aec99640698a3e486c23b8569051a407c2598c230e36003c3a485cd0c5a08841ab82bb265a01a43b5858d23025a843b191d726ca19340af91591e5a10641bc80a707522adc5568abf0a162a821abcc230c5a15a4146901f09660cf424a800f12aa140439387a706ad14066a28c2286d712441b540a7814e2a02259cc23001e2502256c5b9270d12562b485df0b1a1942053ca3914ee029c53d4419ab16282217ac6890cfa3b1a00dc9b5113a2c52007c28d0ad207c40fa8323003648c4b93833d128a3b1c007811f283d006e19181f503e20a342b4972705ea3b1c80f833c801f07d40f8800f00360cf420c42f586465c9c2b4828d05ea486c6d442f58646180c0fa81f1003617f42fa8749108218ec3b28be9128a0bd4966438b93722b540658b2a86d72a2c5448a8d12162a1a1abd26b26590c6e0fa8c3e851b15a493591f682b71a2438140738ad22b82017c0730041000e27f800300aa05dc0ad802f04c2047419493e0805f056c01d802f0b36162414696b312e230241a087990cd60e02146c15b007607c4146828718c20a7c05182a307090a360ad8959164200bc00184ff02ee417464e8c8b195a2ee45fd845f02fa287a0adc17709fe417401780030b3216242598aa702ee13fc82e8494805f000c27f817720ba166429f8589005e1bec4b084c902b612b417984ff154e269c43880b517b1056e01786ff0a8214fc2cc86fb09922584314800309fe05dc82e81f10a061624a9e863305f2192c5d78834805f05dc2a085350ec61d7cb6a88670e665662001c15b005e54f4174802f02b654f44b0828d05d6000a146c15b01320c6cb59895e805f056c04c831b2d6600bc146859d0b2214fc2a085430b1214d42ef81e703c22de40e382a110210a362c4815b09fe05dc82e8599095a0f62017c02f08120a8433c402f86360a3427f817720ba00bc280873307010a3661481f10b360d5c1b5803b023e0abc146436b86ae0a941b5435782b6026418d96b30b3a14fc2a0854306ae00ec1b582a312fa0a840e38be30d06098c37f96d50b06445ca1781e086d70c6c27f817720ba16742cd85410a6a31841d0836b06865b543b1436b850a2f5c1c58bc086af056c314859d0b3614fc2a0853527fa082c13182550c9625f4a8883a08637056c2a084c30a6a30244b7415b89fe14141ab815b06ae13fc0bb905d06360d0c40a836b050e1424630452184ee182a284c0a3053e00ec0f882a319f20e1218dc3570b36140c28285410a862b5c18d850900761f82284c5050a060d5c18d8ad709fe05dc82e81f10b3a150c40a862d14390e2e2848bde86d70d5c27f817720ba0dac4c296090b3616243cb436b89fe14140adc03f0682056a1abc521190a322c27f817720ba32742cc8589071612cc2a08543106e318414f836b18a20d5cae28a668a430e2c290829f106e3182290c5210a82150c1b585990b1213fc0bb905d071612cc2cd87dd0ffa230460483570f320a7427f817720ba2f5c3c48b5f083a2d72290c38b11ce0984290862d2a39239e1c596b30a82150c1b5859d0b3616642c487dd0ffa23041ab89fb053a2f040be89ea91830a745e947fd853a2f423eec29d17950e2e335838b1812150429a8b210ec10e2e3ee8c61164213fc0bb905d0ffa5acc1438c9d19162fec6428cad1772117c0be838b14351ff6aa1834d184d1f7601d81f1053e028c57a82a30bde2dd41c2466b8b3a166ca92452189fe05dc82e881482ef239c3fe852124be1a34335834304c605dc3ee8c788cd714fc27f85350a422dec346866b0cc625f2335c4ff18c22fac220866a82ef0a4c290868d05a2010c31781f10a0614142a08535191632145f588c117b6028c010817726b619cc12c83cb18a2275c4bf48e78a42150484c868c8fbb14843468691008618bc0f885030a0a150429a8beb11822f340518c71004205dc9ad867304b20f2c62487dd18f921e6311887891bb23045ed829317992306148829d18f1229612c9538906f0a1c1428bda906b21c465447898f122f7a40ac59b0b121e6441a8985102a0a745ef483589fe33d240ac985053a2f042848bd6902331841428be08ffb150429a87628f9b3184335c28504f62f32290c53f0a6a11cc205d53108e10cc61318762805f30345fb83310601000e27f80c3091e00bc903800318c211043148c1304f6301c59080990c66306c5d6892f180100be5fe840b0a423184145802f180d102e3d28003a40e000c60e402f818613fc220848f0b3a166c2cc858901460a9414f8187175a5a146098bfd184200bc600424d849a0a1423143d98f9a19ac3e683d9081631fca5447ef89da13e44d147cd88160f640594425880602ca205c42507ba101c20587cd084a073c0e983d905e20a8c3f747cd8d06205421283dd10224ecc178893a884b1a0c3fe87cd0849)))) (q (q (ReplayFast.packedGroup 6 0x387a039c207031a0bcc17880730c5232ac0fc82a5088e51841aa407385e607e403986ff0c0101ce0c682f303f248a40398700840f0a84157820707ee063417987010c4607e44a243f78542081c17882f307ed081e0c68629040e5452231c2f30d46030a1fbc1e32b950e260fa82770ca90d561fb850a86730ed459241ff9d7a0a6479c4005800a0a646a48e0f1e863fc40ff8fdc800b3c3477e8ec51a0a001478942ab9dee0a647e7424d83c61812125c2971ae507aea1882a103d50866579878083fb0a147b689431ecd07ee7e0829d1b8507e6bae80c2831b06340fd8339049a14242e681fd043207e437f85fc83f30a6414081f904961bec15588db04663c72125c29705020bcc17882ed04960aa402c8389099e41a44c983551a3e336425c846287130bcc176809500a215b4929808c8497092c1c485c30e010e260fc81cb0466362a10cc1f905e60bc417681f5054a0a8c14f82190dfe1a0c5b18389132602541aa8cd5169612e423195f3251a1ac439987d488c70cac4ed43898ada175a10cc2a505320bcc17882ed0e0219bc4c980951a9107f619c85cd03fa142412681f903f6063417982f105da31b4140860307122e7c23186ff0df611042358f5d0b2208647aa460383f60d5c17881f506a610622e6c50905da0bc451d45098a120bb41ab8cb08a130ce40fd818d0a120a0414c8f5f03ea10643418fc08a13093419c81fb031a0a6428485cd0bfa0a7c95845fd83f22e7a2e6c28105e60bc437f85cd0bf9092e1258f1b0462346a125c24b0466341a2fecf71049634822e6c1f9053e079cade450985320a0417982ed012a15b433785090df6170c2e681f5053e1a0c5b185d78eb64d2449145cd83f252a22e1c5c3094e493a284c701054a3dca206c299081a0a7c4068473849608cc686440d85320a040fc88db0496347219bd75d05e60bb451f8d11132d093694c85692eba0ce40fc818d049a029c19b424daeba1ac434180a704990ce60fd818d05e60bc417685090ad20ce44ae840d03e254dca8e820b007e11cc4c98a11198e0a741428d310d063452239c5692eba4c8c239440da5325d742568337081a0932256d75d09590ce6284818d076a4a64bae82f301860f6c6e14219867208622c8c5710cde4b5423845478d0652a228fc2a10546225a284c18d05da3bc4a8e820b007e0bcc1788bbf03ce3a420fdc2ed041203040c682f106ae21140fd8ef087133ba41408f56831b0bb41788357031a03041d883b715be21120c6c18d0ad20d5c178854703e21424508835384ee0e0218bc2f3173106361c482f305e2079c1038317054214240c68944862f0e2410382f10b222dd40c5818d17260d244a2835311020c5c15191d90a3e23122c8c38905e60bc41768547041600fc9924547840e0634300451f97264a2420c450b918a3662239c68d08e62c92284c2ed041600fca8e81f10712081c17982f10a1615c40ca816903c6142420c450b83e20e2410382f305e2079c2b48a110a131b04949858b1c750e2610382ed071254dcba282ed2a3a54dc0f882a105460a7c3a7864706ae0bcc17882ed0a1200b45108a73161a0f34593450985e231641c04389840e063420243538f460a7414c8d7c831b12b410382f305e20bb4bae818d0e721c9c1c4953706a6520c6bb81e71d765684b3f8915053e36344e28b630cb24b54325435387125d74176953705e20bcc41c82a10546028c23692cd06a60d2418b91de8a03078c202449583ce10120c6c20705da327c3dd818d0e2e05544e285a30b1a327c53e86590a2e1e6c18f9223259d063617687bb193e081c24a9537031a1ecc3e482a5053e028c01c8143004236341878b630c161964aa94495840e0e2617684af0d1a18020c6c2ed0f7624641ab82f305e254dc3d9895b031a00e4a4385bb127906364ad89190ae24834b3f818b03120634aa28527196106364ad818d031228ecaa2852686e7028c96687b2840f0bc4176820703ea0a7c34186fb0dfe4eec91792d516c6140432589230181081e37f92d5245e4eec10383890df60d5c17982f105da0dccbae869d0a022d8c0608d231246079c3258889054e0d0c5d443738dfe4b5491793bb24c652a48fa947d0986082c1a190690d5200241148373252618641c0437383ce557cba68e171aba32fc6b48bbd0c91081e17682f105e60d5c37f838906e61254a9e922f01865d7434e8c05083202544c981e7040d0dce0608373245e15c469185010af2151c33f90e8892b0e2417980c305da54f437d86ff05e60bc4bae869d0d46129c28080c108322d8c9dd8a1125aa493c491853d2bde092432582a9054e467c44b904d03ca125474c450186e62d8c69144198ae228421c4c2f3290607c4a54435786ae21cc191435785e60bb41ab93c10e66108420c838927820bb41ab84190e66030417982f10d362d94602809507622c92259c29717c112564c484951366138c588449587860f0456c441988321a942df90db092a1e4a20cc6a5083112b617980c2892b541c7a68b9e88ef00ec4c34419866e0dae34684ae86bf0d2c060435785e20bb43c8887301810d5604a89931a8108fe7868ec5047e3412195c32b09ea2df20c8c1e303210cf67608f09047e3402110c7f710921fcc40c845f103e1a5c1af402588be217c43088190f86207c05a8024814f179408f80c280e7) (ReplayFast.packedGroup 6 0x27f403181630f7e4a9c7bb8a39149e04f40ae89152e3e2a0c1008055258e1ad4644401baeba2fbc0618a7907b2267400d895d03062a0200dcbef207a15a4061948b14f20f644ce88e514ee29a427584ad003e4a6c597906103b2006a256cb8314f111ae4ce83d914f2030ca7d4463829a174a229c03b0c46083a21ccc690711104e02f815687ef030452e43ed85220a4c6f2438b8f8a40f41c68ab1117a2b045518aaf12162ae21b7c2a50f5d0d5e0d383e91efa0c841cf433991520c0219bc4e109ca270494c89be86530d2470f8a5c862f0b6c964402588be18d4012865685fb35144aa42f388be3f8a176c2eb01790ab601582fc854f15c49b2428da63e54c41a8424b8e720c8c3928735100a114c305423383e207d476341fd84ae546a0d2c54f0a76061c9668194831b2a4454484d7151505ce55b84dd1541025e571829305163c02035c7e71b61015e0e6856b0289014e27a84e3150e4904545402d806a2d1a015c02d05da01cc00286ff0c5206340f8947d0df6014c9dc8b4902e619ec0154053805a00140398629031a1ac434182a6805b00140398629031a0bb4a9e947d0d1a0bc435282a707020a845aa830713c500ae1768073000a18a4105800b0d1a1bfc04c8475031a54f4a3e86fb05e600ac0168ddb1fae3f8c0fe845f05420a8c14f94f916aa1334706930b234a0e2a016c2f300e60bb434680050dfe54f404c802b08ea130c016871f25ee0692016c1fd1286041414f8f351fb6192471a402b9a8233ac69c8d4719a20a8c0158cdc800b00b402b829f05420bb4039868d05e60014125816d06ca12d4761820d0a9606545ba95310bde09e42388328800b00b402b82a500e607c4029818d000a18b44f8405380ae0a7c176807305e240ac0608421115100b602b829f05460a8415282ed00e60bcc1788053005a09dc8d281dd00d5014e0398097031a00143168c22805b015c14f82a106ca0bb417882f300e6015c15082a3053e025c029975d27de556c016905303ba48b48a58380805b3134016864715a62c5c510409780ae01cc17982f1049608cc0f28096842b1e4c1c04097a40e32d2035c68d03e21c04655953122a61d44183806b138608541b7406ba40e025c6a08cf119c633bc669806b197d092e02b82a1054a38ac002423382ea147a02bc28d0496015c364800500e60bcc17882ed03ce0a9c1199744851b015c36480050d8a0bb403981f1054e16e421093b927ea31da125c0570dfa1b248f6800480a71a34a988052812f2ef44c789a100ce453a02bc28d00e60bcc17882ed00ae00141538793084218b460483432a0e547404b824a854f0bc4454838115e20302146c057000a0bb403982f10e02454c57892990701092e0f39744846711dc06140db99262fe204bc413054e3762039c07301b6183404b407381b60fdc03941919c3e0d2406040db81b620e20c0c0cd0f2d036e06d807301460a8c152809703020bcc17892cd0466063400285ef15ea0fb40c8963e8467318c04b40dbad5201ca066c7792d0d025e0c082f305e2025c0f280db05e601cc0618073019a5aa414f86ff05e20604179809703ca123c25381d59d423abc679892f1cb10336178818105e6025c0f28604812f060417881d5000a479c1fa80970b4603320eac07305e60bc40ea85a3034e030c86c838083ab0bc40c0880a834b2cb494f8b28830312b403941738a7614e491040fb9bde03ec6b9407380e60604146800518c60bcc03981d503022ac4146823305e205cc0ee88b482e701cc0c0817305420a3400282f102ea48b495a858f034a2c0c1c04233a07a5d74119895d0c02178c21c8efd052e37420c0c1d502e601ccbae82f3128a0a3437d903d16de27340c08233957226bc26c8aae840b168c06341d582e601ccbae82f305e20bb451d899f151202d40ea829f0c021bfc10241d5aeba251437d8b6f139a335a0b9c0732eba0bcc178817303aa267c05a8a8883ab0bcc039975d02e60a8c4a2903d051a440c0c0c95d0872178c0c041738546075202bc2f100ad01ce30086ff05e60bc4a5482a105460a7c039808d040a0a5c0b98df5074e0ed407d899d135a393444c8616840b377c6c482331b2105ce14b8df501f6267a046cf07052e376a039c2ed05e20bcca5482a3054228ec1d383b5148a28e4524889921b6185c4ef88b480af5554810835707010016039800500ae073465081be80af0634103805680a700d404a808d0ace014a02bc18d05e60bb402b8173187a02520b9c18d00ae189c37f8475000a0bccbae835705e20bb419b847501860ce41ed841e80af0014bae8316800b0014125807306ae0bcc17882ac800b092c102807308c60bb42a185cf031a17b429e854f00ae05cc2fa82f30db2180441c921f01460a8c572803d0cca0012231c54f0a7a53240c642ad83ce303a125c073040a0d5c0c685f505e222a41c080c12e1e36e4076814b0f6617d42f785ed124508160398357031a17d4178824b11520e04060970f1b720814076424b84960bc4909424b85e206341ab80730c4618b448f8c0e837f05a40df82ad247101ce0c68073040f188c8f74073840e01cc17982f103c6092c3f44207840e0fde231818c840f01cc17982f1040e1ecc01c846d23650d563e493010181081e0c6807305e60bc439b91b306aa35dc1034355807211b2103c0c1299a)) (q (ReplayFast.packedGroup 6 0x43040ca43559362275497289c6869b3c4c1458fa284d33c5c1af4215876e2b120a1c02b05c501ce0a1807282b300143ae414380560dcc763403f9e2a0a647fa4005807e19c4a9c87b3193e19940a1880922aa2d8c0028ec705ea028c5b487de828700fc33895390f661f240a18d352b41050e338803f2a720014763866501461ecc01c815902860d2c18783cb0e0d05663e487b306aa39740ac407380e635e201fc6650ce21804105915320e2199464f86590ce2082c8a9803f03da0554187852083db09a47b9829d1b4d055612e800504ba185c8a9834d0c4605540f68591164608541eb8da084d30a1413441558c2e454c311856d22c21d7c3a381548c2f098c12e4611890612aa128d49b030d02de12880b68c1b13c42778ac2804b35247ee8ff11bca00947a14603a62e35522fec2531fe115e6287801e8aef1bac73f441388264b32198c1e1000e079a185c92306160d2a178d2bd0c150a3e14c8f02840f0fdc4de89be83772fb40ee415b82b625520abc6250bad00ce5f78033252e055c06183d90809055e019929707b242dc2b486b3040e58c4178828f0af100ce81e81d9040e055c019820905e20ba40dd42f1840e0824107800b05e20cc42a383bb26f10cc61038209041e002cb1c876d0e1e3b942b48331080d151e2dc818085e3081c104820f00164e0c92f805505d20bc21e7c5b70aed0bc620383bb079d00ce5f781d9040e055c17887b3006607e430085470d5500ce178832300650bc61788bef03f10bc6178923107b218022fac5b918e90bc62fa82f1253215a4103873f0af20ba42c845f597de179c0fc8d788bcf5d741ec45d78d061aaa103c2070bad178e94b83d88baf48bc5f781f90c0108fe14b823e8bab09bc10f827104062404580425d87da09722e9c2911bbd17367c782911ba1153e2a791da8a47148c14e82871b39170e9858d408b2317c42fc86768aef120c3d543cd952a29941e68a288aeb1a7c91f873316c114c61c885308acb1a14056453b8522333a292c293053a331228fc2871e91147614982871c41142e13d8d1c8a13388c13d8e2489730ebc00b44ad9e920a146d843d387a60e6220ac21d082911ae07a920687470e8c14882851cb511a65e18291180d118e2318e79052235b2231c29d0a3911561a095c6882b548413743e1888a15f21d1cd5f04f635821cad05b072e42521b3c63707ed0c662d185970b3a163c1ca80c686131dfcb43419788c615940cb42fb806a4ff217bc4af09250a2668b8289199100963088024853714fc28187d8846b41d42f342259baa374c36d8dd6839f1224010418380561c1205bcd2f016e33ea0aec5630ec104fe00189b6821b0de4034c2db0265006e44087b4802f01a400b889f1339005e0348749002e289c00d8a7f021a2a0c11a8a8109f2598c42696692bce29ea034c017144e08d4540801b14fe00545318a85030624fc25a4017803629fc0868a830b5a08d4540801514c6239400b89fd0ab601a409f8a8503062fc43a28a79127e51d446788c7109a29ec1dc90df01e21e7c35a8b311912599c100899d244e28e209fc10d150608d4540801b14fe23943a483e12cea508c20387b1039e115416886b5133a0d9c02a4069803629fc0868015027e1d241f09423080e01a43d687b10ef620e40f794a0827f006c53f8235002e27f42ad810d15062a0400a8a63150a060c5f8874514f224fca3a88cf118e213453d83b921be03c4112879e821b043409f8223003629fc00a823502ba48fc18c8a4f1502017c4778e1f0612267402a813d0e3630e209fc23515022394086805f0ae21054174818308d50436472888700aa006c53f8015046a05745278a6313fa055c09f810c84931a941ec4235874627f400d8a7f002a298c47282490cde19943388a771472019c1bd8d332a3a12b48c48cf90469006e007801a84930a6c541824905ee0e8c20383b913fa29fc00a855b14c650ec9818a848537092447283a30eba1c6c4fe8721269a429402a8a4f0036434453f424994720e8c4fe846904922394256829b21d6046c8c7429b94720e8c4fe846904922394256803127e24d3c531829b06f60bec2369514895b52c430082fb07b21a74602809488d328e496a875d194e1a34316820b2a3a002c57f92f714ee019c675829d29f235221d1c3a3260612e21d1c05f0162522c1d183ed08d20bdc12e44698162017ca4583a307da5d7453f8015147211a4256875d0c0209748fa96fb0d5112b63a386650eb2055469e8a4f04123c5a234c05f29160e8cbae8a7f095a02c44ce90e71a4629dc326855909ea01942ea8851104a11a420d84ae87475d7453f8015074615c4472922f16ee1a743a38419268a348c3af948f14721bfc11a44b980be142447284b9245e1a9434e8a8308322cc225cc57111ca12e459783a3003629fc00a8a39194e00ac14d450987b2522c06184b987da00ac6dd44ad91ca16b42d48a830e4201520c1c01b14fe00545318a850306267427c84ad144e12d6b1985770ae912b60c1899d003629fc36c801514c6005c4fe8ffd10a20f743ed87bf26f228e20c1c18314ee006c53f801511ca017c29281cf18ca0bbcb0f4183803629fc00a818300be599c2924183933a0b7400d8a7f09e6156454286d9002a298c47288d1109a214441890df25761f6c4a88a2714f6005c07883dd201a) (q (ReplayFast.packedGroup 6 0x53c11c84b914be2b1400b8919002a0bbc4d682bf066e138c1358481156d0cde7b682851bb50afe25084a91aee26b41358373191e458c09f426b89f2138c27a8ac9156e2a8437d935c8473053c1248683005643dc83c81570972297c56280152941053e1248239029e416ca7c94b1001618a49e7820b26f20aec384414f9dbe08e4124814f02761bc425c8ac88473092413e823901663b7ca9e803b081e096419b42398492416ca7c94b1015254c409380f9097226b20a7c70907b203041248407057602cca9e84a70952053ca0884b90c6a2a820a7c40f016600ec5b884070e12005c48881df029e015415f83f92bf608e413d8f7920a6207211ccdfb1e3e3dc47a982391ed909261ec85bf04d64bbc1248537068a002ca7c433796e20b22124c24907b216fc13592ef03e215d4111426b802e0f642df86a70f0e31fc008833717aa0a8417781f504d605fc3098a5b149a29846338054866f00543fd8a5a86573d141498f5a864f37fc1438df8863b16fc49c82cd0e561e52166c93911fa46c2135c8f90e66253a008c0110e6620e434f94a9094e4bb49ab8c9f06a23174ad0424d83c22222103c1a707d20e7a0fbc56d0cbe424a030c48127b900461038061002207dc41c94a91dbe1a94089811f09420dcc00f929707622a3c27984e1150e4aac545420783ee09ac86c801f253209ac2df879500c20044a5482071aee0f94126426b80c21de43ba883929521e3478b8d770639081e1d883ab133e2dac27c837282ff0fdc0bf8337167a585c47d89be82ff0fdc27c84f31376585c1034061860200460fb88390d4a00440bf878d00c2007c0198edf06e609ac17789bf09ca13dc59e9617167109ae76f801504d65c22030c839002207dc35294a9094e0dcc976806082ff52a42df91390faa004441c81f7059a0dcc25386a5006616fc0308e190a2a583401c83670a72026c2654061803e00cc02a84fd14c2293c52d85c5002a05fc2d484e10aa629345118a5700c247c2166c5bf22724bba008c011044f0eac00b401190721a9400894a906e6129c25085bf22723b7c3bc81f7003e1a9c34f803306462d8c48e822722fe1bdc2278f60844f00cc1e897092226089c6d6426b880618120fbd1cf1dbd02760158ec6809302741ec869129623b7c051905b213a01240fb81fb018603143ef8e15007a229c1358aeb15621c2423a86b507162c6458d8b1f0b5e2c72135c1f72962027476f8e15114e07ec0248a4529623b7c05180c5007a3854384859108ea1b2c13541fb8b22027476f86830c3a1ac437c81f7009252c482d81f501460f6406187df1c2a229c5ca81fa84d7234c51f41fb8ef2441c3ea832727020e3ca6e82cd02222f720fbc04929623b7c82d868303ea028c04e81f70c3a18fc10e860b018207ec38987df072507de76f82b70e110126a588edf0d0607d404e804903ee087c5dd421d8d62182c3ef871883ef38541334049813a52c476f80a30d06030402487df28da07dc15b87090a061eca0fbd46d0182012476f86832962027410e81f729623b7c82d80c10092027410e86830d62028c3ef8397071e08ac1ec86d9067e441c3ea80c31c2a4e04891826b0df20caa10ece15161d027634e86a329623b7c641834f094212a40fa905b072a17f4a368977035202740fa80a3043a008401c8190813b17f404e82668bfb192404ed4b11dbe320c1a7839520b607d405184a909421a8c34e864b03f617f4a5880311dbe07d4641975d069e0e44051864b0c8a25dc4b28051030e18ec04e8e668c8b1b1432d864519290e5618c83948c9751b44bb81a91682061a31dcc831dbe5d741a78391296200c476f80a3030e027431d46498bfa1a947dc864686570a2c6828ef71e2a3c1c76283fd06564192323ccb1147518ee5ee8a3a813b3b7c0fa94b10146044404e841903c117f6a588edf12c64682110c99713ee29148b58a3c83f70304a3e80499e2e04d470f402583f6009497b829d0bfa3522012c025053a37446ef8cd11b2201241108d731a9e100c6e446378c2e186630c845d1a4209ec6964239820208e231ac6170c32116c7ce827b1ee118667c7827b1ecd185e7cb827b1ed900be6dc802e8a27115c28945038c3e07da209c65504f107f601a81fd04ae17b41054303985a0b8a10bd75d06e9012e31a804b06b60c0c10b4135981204d4a58406b80d60a2c1488d8082a7078c10d41359812189401c841302a61e343c78135170a1ab412286831392574209ac1530f1a302409a92cd014602844e48d0b212904d60a9869f0f1e1e342098c090c4a3b7c0fa8af512623b7c0fa80b9094e140c28281351425140e00f80390a060084b50898305ce1bdc2c8d5ff1f2d140e84891792b41054e60481531dbd104e2098c091dbd104e01c81530d4a4992122c5031a1607d4341860a83e707cc790824511b1054e312868302ae1ac425084a903ea2bd40518591138a186c0a989230182104c45441538a06302439680c11906028c96680390722054c02f88a88b2307d42fc86c516d11486352803b018a0284124944b0422030ca9e81f10d4205dc3399411011252cc4138131089624e21ebc113023a016a1b9cf0705023db2199d44b1a8a0dcc22983d71cee39e473a86e707ee0ccc73743d7a89635141b9845305263ab475286ed07ee0ccc74643739d660a4c73e435f82d6) (ReplayFast.packedGroup 6 0x2ccc00983b10fea389c1488d58830f00ac1a2825d185a2ba4a44417f878a1f8c200416780260ce20acc4ed09e62a5a027c013009d055637b8a9f156a136c5614135877e5ad4b1040959506540c55f4023816652c4316802304120974399815680ab004c1c040238026008c1008343042218b420b80b304ba175c34185bf0f1a2bcc04a825713ce031c009841706ae09d4ab0802f03c2015204ac01301660974108841713ce031c1ab82752ac2087c137863d00aa07840f18db913c22494010405580263a141ff8a64806739fc1488d728047497c1a280230b7e502c0058b03082e00d412e923f002618b4498869f091e23f41538969043e0cc40ea4023a79e097200ecd8f053a3ce2009c01d00260bbc195401d97de004a00bc191026a09a200ac04900bd004e00981f900aa179c009c215002e4e8c00a8155002e004c1e8840928ce4a240198023003a1802011c1550026005c00a83d10812519c011827505464a2404a403382aa004c00b801507a21024a33802304ea0a8c9448033012b450c0ac8a048067005c0aa83d10812004c00a946700460a8c019839d012a05660ef92b50f8e470a04ac155002e0f4400a840928ce4a24009802304ea4b3414f835117d24d3c04a8221012a1902019c155002e0f4400a840928ce4a2400e8013004609d496682a505460e5c70f8349065200cc2498b3b1fd100ce00b90b9002605541e88409002a519c0118275259a0e5c70f8349053e0d942cf82a5054600ccb0b9011012a190412f4033802e42e4009815507a2102400a9467004609d496683971c3e0d241949289003a0a7c15280330c8200fc58586b7160d00ce00a825080474a241cf87791072007691786aa802b004c01994a90066005c0aa832b1b5615c43a990b900264834061801102ce05649b18023013e0aa40798039086a4c8c00a801d2bde149a0b3c0c30ae2119c0b386d72c2e1d945b1922f1071059e33e883882b300cc009801707a2030c008920d1b560b3c4618015045100ce00b815506560f442b887532172004c6318275053e05646bb80c308da061c0d292cd086a1d7c01987872286533470f88ad02fe3bcc7d98fa9045e3cc2019c0170ea6004c0194159865605540098601002e09dc6318dab0ae20f6491785d716c6450c2df91390e622f9c691934f0c7a05642c9952b19664cf20acc0170b7e44e43c383d102b216642ce836882b3005c1e884090ae21d4c85c80130aa2059c0c494cd1c3e05fc4568ef3052e37120aad3a5002d015600986008067190400ec0551492292c51b8a2121c6291200ac017131a0052009c01d0056004a012cd4d053a3822009c0330026329c1138013003a329c01280330446085c0d6815509720564015821704f217bc10583cf07b635c46f241ad8ad20ba40e981d90066007414f8013004a2464201800303e2495c13b81790c46183c10594030012485a0bcc75d0ec61d2c491401d80260074311820b0066101c00583bb02b754e412e401d8066004c0bc801d080e056ca4b800b077500762c184070eba0074316820b00160cfc344857882b7056c3ae833f02b318b4b5240338026329c01981592eba0f64015895482b3004c6538033004a0ba411181f1002e056417b83d30806077c4aa922f07b21a7420c40338026088c65382e90066109417b403384d6004c111862904160034005959920f20f6465382e90b92074c2b485b7246244943b2875d0a82419c0d68347080600ca17bc01702b20e62135c01304d5089e00985830d1a097415182a505ee089c6ed4025a912009219fc8df12a90ba6174817906aa005c19f908086ab178cba242e988120a8420741798026329a056d53d036100ce10b80b2803b003c1ea801680274de41e882e907be005c2e88367015a0f644aa82bb00261c0c287801c80274de41b382e9015a0f644aa83d1002e00cc101840f28f212e400980190a8e0f6c1f68dba80270f441ef801707b212e40ec83dd0ad254c44aa82b911ba17240f8838b002605e4a0185f506a90e2e4aa854706ab03e41aa89f2815b0d9c9bc83d1002e48c42db803304020ba481e933d015a02ca1b3d37907a207e400b434d92d23cbc5b188f2867f009400b834302b21e4c89c85bf07b10566012834306821d748e1828d0656056400b83d1106610244969467256a4a24151907903d905663ae86ff02b10cae9d18016842b5b2400b4015802a0852012c32b004a0ba4a3e40258656309cb6a925f03da0a7c0124215842a296a195c25d27fa002c20383bb06890afe15f850b1a550afe14382931a250aae28e8508847314946954227853a3fa2106c20d053a285a106cf93052237520aad74b0eba21e41068154829f0cac143827b1efd005e0a782270466097441e8af50bde17dc2ff8017059a0666616805f869a0a4c48640178972017c0a78227107a097457a868b0d124e6c00b8ac5159a005453883c923e2526444a83dd0fd64c44519405f829e089c41e825d15ea1a242f79207185a54dc02f9667080e51e41ef870709724c340cc4227844e0ba40a7823904d7329c0f64239844e0a8c152823905d20a84111814f0972005c562801514e209241e483c7159a1ef451942499f9e0a746e4423985de481a113c14f1072180405182a1231a5a1c15582ef018612e48d88acd002e2b141e4801514e1053e11383d90492))))) (q (q (q (ReplayFast.packedGroup 6 0x9940f3905d03e21a7460241e7a4be099431380172eba109c034826904c62dd49dd8013181214445f281e684d307c499f872d28da2dda0f3c1e71d5e33cc2308eaa84cb060c015825c82bf54cc24e8250802f060c34680170056057a12bcf1904ae0a6423942579e320cf414e84bf1981057e5e78d7902be41d2128c601094641d4259881a802f00ac00b41a58ada5b7a00bc1830d1a503c3cd86a5034a1e1400b4183894a129c12881831f5e095c346826500563b1c76e861a84cb1a3425284a71f5e18ac0158ec721e60c243c2826884af060c25382f904ae18bc3108ec70e0a0adc6c9425783060be425284a71f5e094412b8ec704d6186a12bc4a703061294128925f23d216542cd82f9046619c43828687064a1ce4491934b0c86232a0c1c251094e129412b81f10c5e1a34132818312722404484802b0b2a166c494868729be19c419241838d8a095c346865d094e060a135c6c5125109968f4825784a2129c039862b005601cc38882331d8e028c30d8ebb0cb21c12128c013094e127c01e84a509f6094429f850509fe097c5c7895b04ae07d40518073055a00849a5807728bd095e128825704bf13fc0bb905c84af129c5c7811f0f490946253849f094a1694009821124be00ac1b1422f85c60ccc2314229810e01a2113c47500d1088e2c5859f0f2d08867578eab08b63a8210fc08b00d1085e91a8068842b4e2c0c241d9890207169ae806883572bcc0c9412f821a49f409783af03bd05d600991d9238905461d880ce825f004c9708a75021b0ed41d3927d01d3486c541406983b203a40868069153e4274551410d80d20764551800f153a0434550812f0e92576cb1f81c5153104be0ba810d80d22a8c3a4810d221228aa086c0691546003c54e8b4315361dcc0d79001109a413c08692b916b5043603491bf154501a60ec806901d30e9c53b4069802601a40ec83b1060101a60d58215140201a45158151153a0e6c4558a6680d306ac07481d9042a280408690c914ce0de454e812f0ab601a454f4215821a44c40d58519021a42dc5158a9b021a2a742a985a9277a1fb453341ab835607620bac1d9197a2a820b8c767226d0436086815183b2085453b83b507622a84a1780ce821b076410a8a77025e2a7c54e817514ce05c410b8a0102a2043210bc1d9025e2a7c54e881722da5c3c54c89a1019241f20b8c01303b205d453383c3042a29dc0978a9f153a23b451581e103c61f8c25a92bb23ba1bdc0ac884d01be039424090192002021407784cb153616ec0b841758026076410a8a77025e2a7c54e817514560784414914701be0c041be82e102fd05d60ec812f29a205d210ac3a703b103a62e88215285e03a210ac3b103b1082629f85991922235c63841479052051a0fcc02b2b7d04be09781ab876a2a82097ca9d11da04bc54d80c1145a1ccc9a68bc914064fd450080df0d36299c5b189dd121e2a8a0cbc3c306f2058c3ff417582ea2a6454f8a9d035621340cb8aa307e607e453b81a710da4ad20fcca99153e2a740d5884d032e2a8c1d49749154106ae54e8155035629dc0fc83a9154107e654f81ab14ee4e8454d88ed0b9e2a64ba48aa310421dc435e8a97086656d20d5d3a115360c442d84197a1be3f34bb080c9234a29da0aec01303cd04ce1bc8132829b0f143ce9305003e053446893fb09f21fbcb2e89a0829b004c3ce9305003e453409e87310b7a158c27f884d10a22db4b368c4b25761f6c06486b7029a07e418088cd04121de40ae89fb14d6065c2e582751ff212240d580ae82bb1de48a692ed00821cc42de874d11920574568866118f508264fe8a6326be1d0c1328ca483f3213495d8b6d10a24bb420d914d027a1cc428c81f913fa26745318973213629da0fcc5190f3a4c1400f914d25da010439885bd0ac61de480e869103f21d340ae8ad10cc2244a0fcc85310d6213495d90df078a266c4fd82e519be49ec87c414d83ea0c8c4708af111c9037e11081f9044205345258209148a085451b80df043e288495d884d2002290c6368216843f004c06f8221029a292c10a8a3707860fa48b68997055a0b647c340df844205345258215146e1d141e18209148a27dc716855b02c60de4b6683e9034e2924a1882ff06ba200c40091111122037a10ac013044208241f18215043e07841d880cf060e2bc41b2829f17b9087e0099006842b004c1f182210412236410a8a49043e0ec40678307238e2e5ca7295f712ca078c0a590ae843f088410a821f149108561da8220829b0534403822103f30e9c51c414d83f22884110814d13ee082410a8a45146e0f0418b822283f307e490d8a3883f30e1c93e81f8829b1d240a68a41044e2924114963f0d6a082410a8a47044217ec522422983f2089e009923315f20fac371414d8e920884aed966b0299088e0b2855b06f252fa10ad1f914920824aad921b2e8e2bda0a6c2151491051e2b8816d21da1d341f187ed0eae051c0a695130fc2163497489008443004c51d421f982a085e1d88a3484134a641044215875228e2104c0130c8d07e60098a3914da28ea0efc013152507660098a8683ab004c54841d38b1e069c06341ad8026078410d41a59af21a8c0fa877b0d862da20c4c0131516139454841879af22bd476340c1818200ac00a40c180560304191818728fa512ca8c81670e42) (ReplayFast.packedGroup 6 0xa0c0ef437f87060dfc06f956105e9023e047827708450eae14882971db10ea600a837504b90e661cc873301810e663c9802b002a0e640598c110eb90e66a25934d2a790e5e2b7806884e35a94a7c424383e2188c32c860e80e7182c4808072848313c42728aa4816f09c406f80b70f82090c1208cfe871f3a9475386df1ce90e2e75585771d690e16066873323590e0668c828706f324cc7e940298052118422d8cfd053234da014c36905323bec7858cff005237ca1b4cd4308ba3f621b3c46108b634dc1438d16851f0a3c7f24363800a2e9a11fc23f083d0d8623a824d00d107e62a6853d0d1a102a03fd147003e07840fc402f80fe00ba159c2b705661eba1aecf8908be3e421aac2a5260e00448424353893e1ae21a4c68d008618bc13194b30f321ddc0d28324868f1b840e5434585d61a3213fc4a101761a0c82d81f50c3a0e5484a8391172210e48e4827e867f18c455484d715650ce61c292428667164c10885a68373163433f893903710cc6314868304f2031c0058211041d0cae2df80cd0f310ca607a80c2864704a4b5680ce8247048c6a580ce815b02b471e431783a613740c684e100d248d40c342cd88be01a20e2c87b00d105fe03b806882bf19c42ea414d889201a2067c15f038a30ac0a8942f02be30ac0af88a1062e053404e80cf018200ac1f489e502ba2f72067c8a1029a027439080cf134d0536166815f135226bc19189950fc60f140f183171142033c4d3814d01be4abc8ee817f13360e0c0a3898e819f078c4ca8317059a057c4d789a90a0e16a42a993bd13361fb4455898f097a033a191c317059a057c4d789a90646033c1b089a707d209a406490b125b50c8e1d8815e862f26741d3815e859b057c90d81c5874e26720a9c56700d104be8c08068820713a40e240eb89aa475204ec0eb003e48cc00f83eb07720274561801f01d61dcc54083f507e228c453781a1247a45dc55e40eb82060752022c04500d10246048809d801e007a048c1d5003e0244518809d150249f41d48ac8813b0244518801f237a040a048c0911502486c00f40919586024455e88b7013a29ba048c091074a13041fb409d91fe007c1d48ac90ee6557436686d10e760e941fb4091812229bc561801f00d21564075884d013a201c54040eb9586007c8009583157a2d0c564409d803e04bc0ea8a3111fe413c8858a070ae20ea4564877310824cd4391872f21660b32048c1d5003e0244b118ac3003e04bc51880690ab22ad40aa8305109a413c41890030b022fca048c1d50d6a027456180690ab2007c0978a31060a2134827809114de4c448108a8081231ad4561904f0122007c1f38a81218614a400f86b507ce2a04aae96230ee62ad456484bb0b5a1612048c01f2b7659bc048409d803e588c0aa409194de0f9c540404195620244020809c81230244020802b18810246bae81530b1600ec94680eb01210a260159556849b148c25b845b08c20a2469b401380260932188c0132a1d0c260098c52860f004c19841bb802606ea180c01307990bfe0099158831b004c0c640538026014a17cc01309290bde009850085eb004c18042ef8026111a174c0130e810b7e00994e0859f004c58942ad80260b7a137c013170109ae00987e484d3004c44c426780262152132c0132b390846009821083c7004c0f1424b802623a20f3c0130559078600981e083bb004c0ee41e5802607920e9c013151506b60098b34832b004c5c3419180262e220c3c013151d060e0098a6482d7004c544415f8026267a0a1c01313fd03460098a94817f004c514409181ca02fa020c0130082034437c814302a617742c58ee327020772020c09102a6010406886f90b1613242a681430bba0652048c1530182034437f975d0df227340a1884b0b1613242a585dd15622ed4a07404181a219c406886f9139a5d74a398143022a162c26484512e721bfc04880350081054e00985df0a7230ec99984468287179482285391291034601593ca80e70c3c50640419562503a00bc22100d10016009975d002e163c2ce85970b46057c0158005094e01cca0780ab03a60c6406381a902a606b4490898100820642039c0050d3a057c92f868d0ce205e2002c01723c200ac00b975d00e6001438380131d8e028493081a70305001600b816b0286037c01580731d8e057c0c382bd0b1e168c01e80d11d8e02842cb82f524c20adc0d489651242218c64b800504962dfa0c3c02b0e0d050e0b5802b00e63b1c0a1892902360adc133414380e6050a0b5c01701422fd2039c017014200f405e80130d1a497c00b80a1007a00ac0af80730b46163cbae89290d82061c57a82bd035225945a2833101a205ac573905c830f00ac41e4179a3d205e20afc1f103ea057c0f881f51071057e25394a880e700ac00b818700e61a340f38ec702be004c900835282bf057c364960083cf061c039868d002e129c313869d02be503a0c3c233094e105a0b5c16b10b501ce03986bf002e168c996418383c20b8a039c01703061a8c317862b0c4210dc0c380731d7e25920c1c01702be02cc253883c82bf02ac3648412802f099400b815f0026497c12f821120e9057e13280170306057a00bc265002e00ac024401784ca128c00b81e705f209a4338870884d31654134905d03e247a499f8cb9111909a6044919a83cf)) (q (ReplayFast.packedGroup 6 0x55a202bc00f159a011c55b8ac9004e077c482908f1466015c5388411237228241bb837101be0bd42b8814480af011c55b8ac903be003c566908f14660b9435b802721922a0c1df83ef189a3a5c1588e70801f003c02b8a32801f011c55b8065019e077c03a8a710eaa003c562959f036e0ef435a963f150501d60ef83c12b3e01d2032c1df1592009c0078ac500ae28cc0328a7107820424827931120062a0c0cd877f07d60e7c1b782db1ce101960ef8047156e2b240078ac500ae28cc270806515060f9c676815080cb0fc401381df077a3a4a02bc10d03bd011e5648057019e011c0078ac503be194c36a8a3301a629c41f381da808f2b3402b80cf1592077c03f8a710786019403f8057019e2b2401381df158a011c519907f0505011e5388acd035e12d4023930c80ff2b3402b80cf1592009c0ef85c714660f143a68065158a3a641f18a830922540c4328abe80cb039401392970ad21acc2f08cdb155a162c62b80692b1e13a474d8e93055e22f202bcac9004e077c48280f505ca0194562807f159a015c2e38a33015e28242b5809510ae032455684f1028e077c172802715062db43e7810b00ba4d7a057c0270b8e28cc0ef81db078a0f8c1bf8e86812b077c03f8acd004e2b241728065158a015c2e38a3301ea24140a380270ad6215c556816d0b8a077c5418bf103422db483d883b0922465c8578abf027a3234286847d204601a202bcacd004e077c4828a71012a28cc83f8a8317e204d41d28f2301be0bd402b8a08812b077c53883c301ea009c48291832576455cac880d5107e203c50480df0ad21004077904710ae0dc403482f51b722becac68abf0042324c4b2809504ea030c057407f80ca01d60078ac480cb2b2427c8eab004f019453880e9159a009c482807500fe28cc95d884d02662b140f184b520022afc0b080691e6e4a94a4a41619aaa136c55684c7156d04ce0328a7100fe28cc0b2807501d22b340ef83c3142a2574020975d00d22adcaba8aac80ff019453880e9159a009c0ef81c9039a033c562807f15060e948f882f5112a4444800886f2c922afc55695d900d101fe01381cd158a0724067806514e203a456681df120a205cb878ab70192138c43a807f109a40044379649157e2ab40348ba30fe101feb8780c907d20f0c41890df21a615fc423806905b204ca03ac0e9159a077c0328a710786009c564807500fe037c8ee880f21be4aec0e08a33102e2ada065c1d7019d0256482848909020084556894d21e101fe0328a71004e01fc0e68a3302ca03a456685c50e8a460c56481df0786075c06781b5156e411c03482e52576203c200837105ea2bec55f855509fa14cc2218075120a0a9cbae87a90c1e563c88f84870d9e3f14b738f8e80ff01d40748ac9159a077c0328a7107862b1403f82f506e23ed41f48a3303c64aec084407f804e0a9c0328a7101d22b344828c6d0f52183c55f890104ee154c2d48207277a28ca03ac0e900ca29c4566802703be2a0cac883a523e228cc17a8895039a4444562900118da2afa032c02700ca033c0eb8ac500ea01a403f8ab7012a13cc2738ac9098e2ab204ac02700ca033c0eb8ac501d22b340ef81c9146624ac541914702a101fe0138065019e075c56280e9159a077c0e48a3300ea01a426d892b085e2a0c35b807f02a101963a680270ae201d4034816d03be03d416f8065156e137c04a8ac503c6592442c87d307de3fdc1b680df1d064eac2ce81a2812b01d40348065156e137c3a6802701d22b340ef81cd14660f14065908f24e22b243e791292756037a032c07500ca01040138add075d019607a807500d203a4566802703be2b140f185592c9213d4426885110b2437c41287d3012a037c9d58065019246945418bf1077e51043d086b50a5a124423294bd2be6563a04ac0f51fee078a03ac02700ea28cc0748acd02c2033c0eb8ac502c652f48a3809482c705440ef41618e9a009c0ef80e9159a01d451983c502da03d40f1895d1592423c1728ab7243a0b0c9a8820880eb009c0e4816d03be1d3403a82f507de3fdc1b680df06fa0ab40b091a52aed05861548f8280eb009c482807481d303a4538802703be076c1f8816d0eaa0db42b888f718be037c8a3877f06260bd47c08f4105660df44b68f2481d3009c482801b03be2b24074810d146504ceb10840101be0dc462a82f481d3003c56281df035e0f040f18109209e4464074410983be203c42691dd2002061446880df157e2ab4505806881a71d24b1195db155a0854541404783be241427984ed00d22ab49529287157e06f406f402783be0a0c0238a33034e0fa40138a711412077c0698ac502ba099c29e854d0212486c56641098ab617040b181df0e8a04cc16d82d31592037c3fc88cb156e01a422284db060a213486f857b1085034e0d381d1019e0b640078acd1e4605c40cb4047804e29c450481df035e07840ee80f5001e2b3450a8ac905b6455a013ca09075e0eec0848a3303ba009c0078acc804f077c07a8a1515920dfc4838903078a0e34b02920f033a067c16d973502c2100435b80470766034c01387b8871b077c1e2837f209e203c16d840082130eec1d781df03a246940d380cf019253444368ab7159a0e3456486b71d1613943e7886905ca1bcc14e8108871b0e340ef43bb875e078492a815c875f) (q (ReplayFast.packedGroup 6 0x1a34261947d2a7a0264a5c80df05460a8414f8013024a21742b283430b864a64183854f051900960a08025240e30b41758476804b05040ad81e704c6098415182a1054a004c0678d41004a03dc6e28dbd044a0fec0ea415b82820bac150829f054a00742108797049217ac3c983430ef20d9418441418c02007409cc0a30301046608c807f050a346208ccdd3050a3da2074c343281502ae04e82eb0c9e037a030ceff052e374a014c1a51a1d004e030975d002601a401480cf09ee13d40158ac2805300a4030c02b0026027494c80ae809f0d9c374836908ba0a1c7b240298056004c027848500c202ac19582a501d200a478c876f012100a60158069023e047408980bb2be600a40aa862b06a503a6027848501560cac009801d02b218b4257861123fe4e0c57a834303d502ae030804f002601a400880ab04c203a408f82d7002605641a440e9802201a400e824d0f3605643cc40ab80221a3423b88bb06c10186027848500c200441318b2106d5018600e8180809f4a6402786a70056004c0aa80e500c257cc4338354809f02ac074802b0ef2004c034804f013903a680f92970a72046481381388157004c00e80ab01d216742d08141252e40f408f8121267a2174021801105d60a7c11f80de8283051c015801300d200740a080bb013a05545c8804f89e6013a0a0c02b002621740ac814102a9056682e873d24bd050600882a5252103a605581470272172ca5295cf0902141400187d701d2217209cc02b002604c2055c0ab0056004c04e810b25320554a5284810a6a150c2a0853f16f2132a055c5a10056004c0558011054a4a44098d29902a902ae05585a10d4e00ac009801d0262047ca25863302720a5417383d710ae0552098c5a1068a2172055c5a10b2e167400e8ff9015621741a28010821717242e582110281004e08582eb002604c40ac844b22fe197c3a5868d00220a945f141318026585c085802b01224a64098888b0281056694c80132c2e042c17581470056024400e88fd090a20bc23b8011070a05020a3c1f103ea00420a0c1510267074c27081868263013c2708a7b074e074a085c0130056585c8e792990c2a007a074c78d04a1004e94c8013005603a2077c16b09de061a074c0cf0c1a2aa43f78aaa80274a64009408d868e1822009c02b013a007419f84490026047c08c812120865c64b9290690d1a443c45140138056027419f808d2556410c2d082a5055e070c074811d010e004c04c974481d34aac2d0859f0b3211242e5812502625c92046c02b013a039419f401d8b1616fc2dc801d02160234015809d067e315c057408d811a16f42df80ef263a00740748141026601a40a2845b0129051666188b0826716fc00e80ef0b7a4c7404680e90266042c2c585b90282118c08a89550b1e022404381f903c24aac0e3833f173602720a0c08d0b7e007407785bd263a03a4099810b185a046c0d8413388ea01a40a08c2d06ce22ca074c08d0b7a16fc077931d003a54c4099806901d2050604a845d026b08e4292853a812b0254148829d1f1904ce07795310b7a16fc98e924901de02340ad410b811a16f42df80ef263a00742dc80cf0186042c034825d021b079c130826308e9042e27a84eb1551023607786290b7e00742dc858b021602340158141013a0cfc9ae80ae821703bc31485bd0b7e4c7400e85b90b1600ec616929d01f61484034802b0c3254c431a40fb813a4c1c266833e81df00742dc85bf0b1e162c07d80ef021604cc08f811100920432099d4a929620a8c015810d813a0cfc95580ae8217030c0f194a929620a8c150817481df00742dc85bf0b16017c30080ef018504261cc809c81f703ec17180fb003a16e42df804929623b7c0618e15013a4a3c19f40fb803a16e42df858b021203ec015809d067e02bc9ae92ab0282443c08b8d0908e903ee06780c329520a8c07d4109803a16e42df858f0b1603bc06182f7037e0be2077c02b013a0cfc057935d2556044c45140af80d205642748aa8811b023c059401d815e02c42df801d0522023419b8f97005652e200ec0af0162083429185f3053e0074130953101be0a7445f401d8b7a16fc05780b10be64c746a0829d1fa6007423a82cd1fbd0076057829d016217cc1068523053e00746a0826301be08ec7db40d5985a06c2057c5bf1bb616f4057806908760352074c199107903567eb80d501d20dcc30b8b2101320bcc6a040e981aa030c70a8c2d0d0635042c88f0705d60a7c1098d3b01bd03567f492f5053230b478340d3823e1312032c097185a0192057cddb015e16f42df95aa815f376c05785bf01861644616883d0f1e300ca9e40af8b7e030c2de802b023a02bc22084751642187482c8372815f030c08e811f015e11d45908572815f4c7401e92650a5502566d782931b9d023e1cc94b880ff372c6658dd308ea0b3203ac51f178901964578bc480af016c9058760808f033c08c811112a9006e00d809c804f40ac0478af0801f003c015802707fe077a007c02700ae033c0328a71001e5cbc519400f80ca29c402b80cf008e2adc564800f159a1adc01381df2c2221a403a80df05c25cd41c18a0902da464c03481730bb101d60ef802700ae033c17583fe80cb015c0678047156e2b240078acd0d6e009c0ef83c30382224c86f886b02122b1494b8aad11e2) (ReplayFast.packedGroup 6 0x747fc8095091a00ec8c0801501f61642052c019000e1874009877712721ab40f88014812b0074ae840078032005c003811b012a41242538441007a189c413897b0a8a112c6278561003a06e4ae84095802e001c08d8019002611d4034808f04f6029408681f50129043668c845b08c2345a052c013011e09ec23a8069124e0254050cf691eca117468d4095802600740518683019a021c3ca953d289658bc579408f88ea01a4047809506ba349a04ac45b08c23492047c475012a01a2043c47500d2021c086808f08ba34a41458cfe811f2b6c7c5408788ea01a40168acb08c22b1c1ae402d88b6117c6a0402987561f446d74007802652c400c8629000e028400c801301661a0c0038417005a11d40bc93fc800f4a6401480190026005c0f080b324fa001c047402980d2006431480131c3a029482e80870b9a117c01440959f22025469440c580fe1c7c66640af87120b3a04ac45d1f15021e2e98f9c805334b41488cd080330064014873305d100a600e8b56803302bc009802912aa35e4119801d0f32033400580c5012a00640348087028a188c49c86610415021e22d820c8033004c0148955003a1e64066800b0eea1ddc6bc823300320146311866d041500660098017005225548a5801d0f320334005856d046635e405780c5253211c42a68955015200640058233041a049c0288087013a078438282bb169903163ba8777002618bc21e868d127219b4044962e815f00a41118b668053004c41e801d005202e40c04029803a04e494c802881573b1c28788a5059100a60098ec70076031403280510211005e0098017005206c2028c0af15de0cfa014c01700520144009830280a3005c028802901720e1400b80130361014601480130176005c05c80ab00a20caa055c0170026007476382fd203a0ba2028d40b05c5005e0148013003a0504055801701721a9409694f9019a04fc02885050352551c84a4051817205045a087d705ce01c402880df002604c460f413f817253e425080312a7a512c199806f16823df44b285050a6104b600b8029094e02ac00980112a7a54c4044863500d1005e01480ab0062499409686292a7a0224009953129aa005a096c0131dbd02ae1cc8029028204fc0ad8c2d0d0602ac824806900261ab430e812c82b700a40a0813f01460334a7c80130d4a024405d812b13c20ae428281a91efa42549fe810b8216274a0a0c147189d04fe0148013027e050435280c5007600520a0c141002200a4a2581598aea54f20a0c13f0052004c062803b1c7904fe00995a4815700a400980ab094e00f4ad280c4815700a40098475015607d4051868329f204ac8ca82b5027e19d445380de827f54f4a258663043219b2055c4750052004c05587770eea3b7c0f8866d2a7902ae23a861d0052007405581f12a7a512c09f8663063904fe0bb8140825b33a408c828b19c2117c72141298516390a08cce47051639da086ceff05163e42069c45b1ce5031e722828b1ce902ae0098e3c8053004c014846281430224a8e402980260284234802907450296042951c8143004c4e540298052004c0508779025a09d43148417006a547417d8c431682259418695050251028634180290c52004c20b801d018e09c404dc7750f1a2d82014c0130435009623a8160800336f46e28d811b1e0fec00040138056004c01280290a56029400980250052043409281190076026c0f880d300d2007465180a1013a0474327837901be497c82f905d02b2095402b84851739029600980250052043409280d300d20a1c62d80ab014300a4086800303e20464069801d01864f8409f80a501420c7c317905d02b2145c4b341259ed20a1c7ef4119805200940f6410d80520094009809881a700a401280d303ce0434131801101862512086c0d303ce00a40128013003a148c295810d005a520c06180bd000609843178333093e02840fb896681a700a4012801301a6148a04cc523164214aa014c02500260494008802916420cda014c029024a026401280110d4e00b449a4099804a049400881e704c600a404c801308ea129c19b4029804a049400880990d3e1a9c0a3811903ce098c0ad802882330bac0b1809d023201a401281250022037ca9e864f2abd058e08c8025024a004459086c682330094092801101321a7c3538147003a058c08f802904c61a345d38caf0f2900a603480130232010c0ac802882c701a401281250022026400981e704c6056c08c905d1c3a40f40ae415b804a0494008815b03ce084400e813f0f1a5d2a0adc025024a004404c80132daa512c92f8161004a049400896d5005a4ff2092c12502b64ff4b6a802d024a056c00e94ff170a18a449c925f01325b540018141004a004c0b0c11900d1056e09286290e6653fc5c28939003a1e520a0c03b28960844ae84125804a004c1b9402582b6049401282a305420a7c1528013253200740a081e302c217b42f88629181622d20a0c5cf04d205d40a0820482c31a0c0fa801d16c60a6c0b085cf04d208140ba416183c63aaa0adc12503ce009434182a3054207d4009801d04c6084c30e92990cc225a449c889b063205d40f189d1116905062a18978824b049417580df053e004c0ad81411a81056e0ad8ebd04763ba20adc24704623caa0a0c11d024222d2092c0250c520a9417582710712)))) (q (q (ReplayFast.packedGroup 6 0x2740b9813b0dca09ec73441f38232129c110953119e6117475041199c7a086c1718683094e079c08c41ef815a037a094c6270233046422d812883cb0e3c5d98e7b0dd63ac2056c0ad03ca08ac0f981ef2a7207d46738291197d07d60f9822b03ca02b40f7953903ea39441488d5c83eb08ec11b8e6e83df08b40f78231046e38fa0f7c0ad0f963942079ca1901e5048e8608092815b07940f7953103ca08ac0f780ad2a72048a056c22b056a02b20f9c1ef2a6207920f7c1ef045602b207ec0fd019d07be0f282e30d06079e0fd816283cb08ac85681e51cee39bc1298ce703ce07ae314951c83cb08ac0f290ad03d6093ca9e82911ad507ae11590ad03ca54f41488d6283cf079473b8e6f047a394411580ad056e078a0f2c2931d1a093c75641e38a1e1c1404e41df820e02720eec1530bc1076e24081ba83af053426741d58b5a146a0e8c62b02710736015809c8393021409841c78c9a04c20e1c0e50015070600381bf876a003a0dec077029a01a20ddc14d099503d607a9742817b03d405e40f381ea03ca0dcc0f512d506de07a81e282bb03d40ae41b581ea0772095c0f503cd033e09580ce80fb01f406740898112033a038c071019d06ae11480ce817702ec067411f823e033a088c111019d044e08980ce82430484067411d823a033a03dc07b019d039607280ce81c3038406741a983a2033a037c06f019d068e17580ce81bb037406740e381c6033a05cc0b9019d046e08d80ce80db01b4067407980f2033a06cc0d9019d035e06b80ce822b04540674117822e033a0d0c0070751067e0038234833b001c165406580ca08320ccc6070615029e80f80a6832f56b43a741938f06122a0c2c587066502b605683a2830300ac4fa41798642081a0bbc68f0f69005e2c4801682eb07c40f94157800e055a0b9c0070bad05c60d396b68277001c09d416d800e41e20b3c00721090596003826e82c7001c88b4161800e07ba0adc0070d61056600386aa82ab001c0b34151800e0c6a02ac00700a9051e00386ae828b001c4754141800e566209fc00704f904e622b843e80d311e4034413188e201a2096c42700d1049e215806880fb01f4034410b8ce601a2083c66f00d1022604480688107020c03440ff8cc601a207dc42d00d103e62148068819b10c403440c38cbe01a204dc66900d101c6038806881030204034408b889a01a2042c44b00d101de2b6806880a314fcaa640498b3e121c17840238cea01a200ec085019d004e3b48011800e003a006c0f90017049c0674009869624f41a840078026001c00e87970ef200247a6883c8013001c009825c800f004c00e800d082e001c004868304f2002c4f394b10c52082c04d83308013004c00680b2800f001c004801105f618a401a934d0415001e004801105f618a401a820b0ef2004c0068007019e4a640248069011601dc0ae8023014a5ab2024d299001a001c067801300922b0c27a8051012312b4148827b1b39014694c8457002218a4004803504160bec3bc8013001a105c003801d2972014470e90bf005d014606792e306ae0794b56404988ae002400882fb0c5200d410587790026003420b8007019e0b7427b84ad04ea0d5c01781e51f610046024800d8012001cb538009001a051c352801102b20bea00fd53102ee3184034827b0b3a166c6378c7108b62762004c0510012004c00e801f0f2e3b1c05180cc803f0024009801d25de007c0288007003a030c250901f208a0bbc4e785350375007e02880090732001c0678013003a3b7c7a6805f069e07d43bc87950c4a030c49884a117da078ca09801e80a30024024402382ba0e8a00cc01900ea03fc19340198526041c5e240178b32097c2554009800e005c90380170732001c0678013003a0064a5c87970012033200cc01725320e6400380cf0026007401180f90f2a02a40664017802602cc00b953d007614dc0f880070026080c41e80c3094e1a7c18e86370bf201a40288474802f004c41e400d800e030a004c0a901f1001e1cc8017002602cc00b801329620064003861d0d061ab40488013002e0074a98820b22a60024005800d024e0ae414a856506861f52052c68301520b1c15c8f7d04f102564b2906700e5024600b80130166001c0488013002e105c00c868329724a64011887712d1024600b8049802652c200bc01d0032001c02481f12a7a512c0488211007602548248069002e044408d801301f62e1405c84a10c6e029482d40fb8c3a24e48e540918d3619740d54049812a005c08880070032004c048812d01f617244e9804902a903ee0098019000e024407d81fb170903ee0a080130032001c00b8111012204b430e801d048a24e407d8ff9013a042c34d819315e60ba2096d10f0c3a133434081fb0d59042e0a08091012a0064003861d0c9a007407d809d0d36064c5a48729043a1c6c0a882fe81f7006400380910c3a004c36c86ad0d063b7a048c095002e046c0888019000e1874009801d028e02e435284a101760044066809120b6042c0528677048a23f4391827e814b18fc31c8338812b001c32f8019000e187404a8147014a0c74a2540a5812a00643528091000e18740a388fd002603ec008810b072a226a04ac0130032001c30e80fb014a0254108944b190503ee0bb8244812b005c0888019000e443c821861d0026) (ReplayFast.packedGroup 6 0xe742a480e900ae0b9c71b811b062d01be003800f0d2a22cc5e283a10dda03a422a8fa08043055402f801703c6002c05d8007001e0ed412580550d1a18bc8f4883d04ee0aec19285d503a20222005c15500aa005c01081e3095e1e6c02f8955057a0aec346800b1efa01ba010c007001e0ed412581550422015400b814100ba0084251862702ce05cc4808203281e1f340cf8201082a259202ec06b02be0242010c007001e0ed404e8021033a04ec2db809880432e9c0aa89ef00aa001c00783b50496009c04e8017010e52b4a07802900ba1b8413a845b00fa01c40d5808906ae00840a180df1efa289490d83b9036501be037807b0a9101fe0478169052201fa02dc04d003a07aa026c21901be0134755808901a639da00bc0170c3a016c01581a3028221fc05485b7025d02a600b813f0c3a016c0158141034621fc0ec8173000e003c054802b013a0dcc1da8132815318740b9809d027e001c0078b21076a026419b405b802e187402d805502aa02a412181588153005c003800f00b60ed40aa8055027e17dc34e8683015216dc057803b00860672057c21103e204fc30e820b04b20b2406e80d701571bd404a40a9813a185c04cc18709e60764099405b8c3a07ec0b98ede802f02640d1805f015202e405d8099034608cc00b86232a62083c12c818500aa02ac18f91ff015e001c00783b500aa08cc15f814f07420c341a080210556037402d920b06be05f40a140ab800e003ca9883b5015202ec04c8623041e068c002809d0d2a044c5e280ab0222039418b40ab813202a405d80170c4654c41078259030a0014089809d000e003c1da818f030601540d1823301560b1431c83e907d6240405f80d1211a066c89d411380aa068c11980af84ee0d32054c099034608cc3cd84af1af22554a98925f0086003402a80a901ba0ae47be8020813302bca9c809900be047c4a94099815e54e406f805f000e003c089811f00560474af9809d076a1a5418b8d4101323c04118829f03fd02be003800f095e00143468621013a35e44a2869505460a941d68055076a57cc0574203813a189c3468173040508b6035802908b652b203ec07d024e089a114c1b71d55084e27b82130481088e384809c8443432402a421d87260d4417a41d18e72074207fc0ff010905a60c384db03a5036602a8db902d101260a682110e9a4b045a780c312ea012406c84ca843705ac26c81d2843307840564215842a037a054c9550152003210ac15d0159084e0da82168367034405f8143151a060c2ab81b306f65862104c4f90d7502860508226821b00ac0af40a1821a0282103c62702b1081615182b1040718240e586e116dd041e08381bc83f301dc09841f589be07d20fbce0b1c0e1b6c70441e982ba3aaa0cbcbf90d9e1b4c307418faac20152020c041013905a60b489ec829700740f74079a1ea00840a58079031d03860708c5900a904960138054814b03040158569020e1c2c384867d0d8a248c3ad8f3b014a2d8a07ac74903d21d8407a8076809f013c1c08124814f065c08f812b000e0ca4007805502aa0ed43d4824b014e05741888119054e45ccb7b81a72dc2060c4808a8d01a230bc1cf40a78ad2029a0fac4f515650216042806883e70ed40f3c4e503b6074a0d6d21b00a9065e0aa829f023e04ac0f296a904da028c0cb83510c3e00ac0ab82a3054a001c1948055001e57cc1da80af007d06460c883b5076e06b20c8c00703220ec459f41e588d6047a0d8c03b0179065e01c82ec82bf18a40b940db8d96036a085c53d0a9a04c2080ceab2536001c080800f0232057c94d8007001e0ed408c810102163aac015809d062e1a54276814d1d6a05ac0ed9277022604eca4e415f89f20732085d29b1d56042c04e84f3000e003c08cc3b5030d042e0158101809a39fa07ec16b09a6074a079c0e3019d0296313813080971b6402580070a5e4f3c752404b814a0a8c6f580a5053e0a947538c1718323954063868320b600ac1508387028e05b40b181571d260e547228ea326363aa41968e810e1a012a063cea50ae62c8475186db0399029673a804d83de013406380a51c7a086c1718683094e028c07e82bd0202079c043817f0112020c0794101829a57ba07ec0a51c7a086c02681ef01fa02240418128814b031c02681ef023202941d184a702160224087827b1cc604046f3410b8046089a052c007279e042c002822702fe00d417d808902520c8c1b180a48253028c05e4119809a07bc23181b10076028c08c82bd01fa02f4044411983ca078c06ac10b0139031e02681ef0232031c06a8462818f07bc0268119018e001c1ba81f50746042c194808901fa089c04f9076823338f410d82e301461a0c0a3815b0216189c043803129e20222026c1ef009a031c08c8e3d05c61a0c0a3815b0cce04a208cc04d018e07bc08c8463045e057c01d820313d1046602680c7000e0dd431483a3007627a413d8e6108b61174732953119c9031e00380c7052609ec75283751cc5013600381ef009a306460b80c7052609ec14881f11d4a398c6b48629279e416c01d944b095212841c89561032e3a4c61883fd0601013608c804d02be00141c5809c82bf0a4c6818e9d2a621174677404d823207c40f781f5000a1a740f98ba706460e8c15a82bd05724da40aa815f0402013405241f58c52)) (q (ReplayFast.packedGroup 6 0xa5c6f88ee91d7a3bcca75832f06b20fec3db4001866a000200fc005039a002c27b8019003e009c2f98683032d009e00281cd001613dc011c0a71d55007e0028019053e0a8415181cd001604ac1158ef91932326c7028fc31e660a6414b94eb1fa6372c3f9868302ae05a41ca847b1faa3eac19d835b29e900665b7852b094e3be41408f62800b002cbae8027036e008c097800d00460064002801f044e009c0ba818b00165d740db83970392013408784d101da12bc054811e804f007c00c8005001a089c011821f03dd008e00f801100320014bae800d001605747558119076a01dc029401f82aa004400c975d000a00340058023011e04641da84f5049608a400f80d903d1008ebae800d00160b5416c80df0496061c27a8229009e3aac0ae812f01ce00bc0c6401f806a00c4035401980160b7401184f70032007c04b803b025201d2011c0190016008c01e81290032008c00f800b05ba001c03a80c7007a002c04f81da8047007c00582dd063e47fc01380751d8e139401185390a9605340c8800d2a220162013c01f00160b74006808f25a204a400c401f8032002c16e800d094e023c0188129003e3b7a011c00d03f1007e00c800b05ba0034253808f00621284254816d030a007c33f8ff90179006600680070016003c00c81e3041a25541da84f7057a079a00cc007001e002c02e84f7003204eca0782bd03e5006600584f703110056720800a801b002c006975d002a00640db80ad0102037a00cc00d03990056006811d00fe003400c801503e22e4c64f80bb0a260c7c0e6818e802b009c011801900fe173c00681cd00de005404c9531005612a4250953d00f6034a015d75d001607d469f4027801a188c30f861d0c4206040be831f095e00e40b14023801a025431c80890466008c45c80aa8047003404a80230c460052011c095011208cc090817100be097402b84528033077c006c0a10032003401180a3022600ac0054023801a006400584f7014e0a9410b81d90411003600c8113001613dc257812d08de0034011812a801b002c16e8135001a041415e8db50dba36da00cc00b09ee001c00c8027027e07640634027928a2554131812a8033002c0c980271d8e00eca9882bf0032027e04f80bc804f04ac1318026832b2e941da81948327002c27b813f0313076400380c7801e0ed40c440a180160b740508c7318e2031c2f48075012200ec254816d032602f2063c0a10226031c10641138c3a05ca063c0a3001602840d880968143002c095826306e6002c095826301420a94089828f0be6029c063413182a604c2052c6d916a1008636c8020802f1b6400b405d8db2017204ec0a50139041e083809c81b7036c04e41978db2081a02ac19700a901ce03980548327064c02a419d83420272017c02f00a90016002809c83131b640c44015802a0272060c0c10139066e8e88054831f07ec04e41578db2055a0c6c5d500a905ce36c817282e305c402a41818f9202720bec7b3013905e636c818c82ef106404e413b8db204ea0b6c6d902d905a61c38af4828f1b640a34167a0fe01520b2c6d902cd051636c814482c705e402a415f82ee02720acc6d9059d050636c8140829f1b640b2414b97620152099c26b00a904beb87805482433aec04e411f96ee027208ed3390139045eaad809c82271b640b140e98a92015206ec60f00a9035eb41805481a725dc02a40c584ca015205dd54b00a902e64b28054815f469402a40ab92020152054c31500a9028613b805481331a7404e40958dfa0272044c6f90139021e360809c810319c404e407f834e015203ec6c5013901ee32e809c80f3196404e406f8e0e0272036c6650139016e1ce805480b30e8402a4057861e0152027c3e900a901360408083042900ae05e803b00bd00a64a28027814e59fa010c17316dd005e313815f0086497c04a80548017005c003800f00160b4401581a3013a037c34a8021023e047494b805502aa0ed408c824b03aa009c03b822700d21a342538059081a0cf2010c00b0346037c015809d000e003c00b80210d1a00a402a8155076a092c013804f0c9e3c64313804c809f1a3403b806901f2016402682568053002c0d180210d1a00ac04e80df002e048408b9297005203e4202804d82ce080a010c00b0346037c015801700420484080402985a2001c007864f03aa01840e584dd054a57cc5594021974e12bc04e8007001e0ed4113864f018a0a1414b80a105460a94150815f2be63c2c3d782ce8017001c007801700165d7400280210052089c1da81c300fd00a602a800b00420d8c8fb8005095e5d7400b80290112007403d822d05f60c1c1ab805a8053037c0f594ad00d600a422d810b035609ac10c402180160014bae80170176013418f805503c61b241448007001e00841138155076a023c0278ced06ae0c040b4829305763f22026c00b000a5d7400b86a30d3a015c0f8953d2896015430781810043008408d810f0099015e005975d000a005c043811b021e008402a804d98b20132010c11b0295002e003800f002e01540aa83b50496002c05d80b9004212a42538057010e046c0878c59208a0134036807880af050410886292a7a04ec0af84150155008600580bb000e003c1da815500aa027434a801703c6017c01089ef063e47fc546806f057a0aec15b8c371efa) (q (ReplayFast.packedGroup 6 0x172494c800f01ae00142d980210aba05ec06f8067002a35044118123083a44d45464009800a1ad4000800b0ad24a6400780210b661da400481a901ca02fc006855d0032223c449882d110a21ac3c580170e3619343b092450a96060c265857d08fa116200cc00f0ed2092c00c400d800a1da42d98021049605340dd847d001a006686680118046060a006c005111e224c416886b092e005c20d81c68013001400785b3001605ec0da80f1001206ec23e802c80130014005817b036a003c3b480631a8206e47fb81830e8a1e7c449886b0051000694c8005001e002c00c81a90002007400480110b6a003c05f824b0abe011439c8149171603ec024818315fa032402a4009800a003c3b48021001605ec546871d05ea003439b8008801b0014000801d0496003406180dd000a007400c85ff090e00e40dd80250796011a006c0050002007400681bd006e007a004c005003a026c006802b019a0022005c00b1d56001400c801d0002054c072803a80470494008c3b705e9002e0028023017e092c3ce81870036002c00880050036156ca3b80210ed20494b2a82f4807717842c581ba8047038400280b5000a08840c18745000e004c0b3800f03a600842d98022801b003400e801b0002061c0a681308007029400140398206000a000c003000205e201ac001028e000a019c159000500c60018001029d00be1398002805b0b04001402b80024c72014c8e30005009e7f38002804b000c00094ec80472e3400140218d26000a00fc00120e500762748002803713b4001401989e2000a00bc6ef000500563278002801b00040b540058002001c0df816a800700140008017000603bc020821a800b000c0e6800106520012001c1c10006003407080be801b00740128187001a006400a824b003606bc005401d80020064012818702d6000c0e680ad1d56037c273801d01aa05340e24019804a061c00a8183049607340a18019017e08641cd80df02be034200cc001004a061c0a1855b004602c4125816b00060734010801f03a6038c00c816f0062036a00fcd5510a22094427882d109a20c427385ab08fe007c9a3849b01921ad434880cf11aa078a010c025030e000c01080230496000c0718019037605bc0188071039d0096001929a8047000c0e6803280430034755401f8c06262a00cc003039a03ca00ac00100064a6c084800f030e05ac0e682210d32005491b81ab21da04f49428a8d2332055200ac0010212003c08b80d10ed202fc0b5818702860864862965501890036000800c8007000c00f81cd00be005400f8018802b000400f81cd000e005c00a802102d6003c03280eb09ce041c0e94021800230b200fc003000207340a88007002e007c1ba862902b619f4059811100763a3ca9e861704462fe407e80d4803f07340c780b68033073412e4015802a005e08481be802b00540d48186802b02fc00a81870196050a00ac001035a05540e68151024a061c020809d01a2060c0e9855d07c100360b584d503a5002e06880bf030e12d40c140038236002c08481cd082e0304006807903be01b4040800300de005434181eb2951005600080c1039a05dc491860b236e066404983752a41000e03c81cd082e021c044892300062552006c0c1039a088c3ae808700fa248a005c001039a046c08a819d00020734a548955001618a4043815a80170734a5481fd059100160008007012201ac1ba820c80070adc15d8da08003002c00281cd0002000c00680a7042e00540878016802b0014011800d800a073400a81450002002c095800302fe020c130800d16de008415081570c4e2e9c05c80e900b604dc10e400d8002002c002812b000609840e6800d040a076c00a814102fe020c00c81cb0dc218240b080f501490066000800b000a04ac0018261039a003410281db002a05140bf8083043e0a840b98627021621f4109800100160014095800304c207340068205002f076c104401580160014095800304c2073400680150be63c644a282a50edd0056002800b0256000c1308839000a5aa4001c001000a0734006822701f2000c00a82a502e6126401f87150dc23fc200ac0030002003411380f9083600140e680190052129c0b2808c800700040068227024e03e4002800b0256000c0d280fe800700040068227002a12940938185000a000c0f880f9001602f4055819a802b0054000800d044e049c0c2925f000a000c0f880f9039a007c2db8153010a01a404580170962120c039401783e2005a00fc015000200140e6801f0276076419b8005039a0824005401f83da005600281cd001a0a940868015003e126200ac005021a00548f082a1000200341138127030a497c00181f101f216dc0a984b1010a159402b814a803f002c00281cd09f2139400082a303b62aca00ac001000a0a8c0ed800d044e0734003800b03ca12940ee801509ca13e40ca4015800a012c0e64001800a0734005812b001a13dc00082611a82005415182a5021a07dc07b801f0449005600281cd001604ac0008261002a13dc0068007004e148c012862924be010c09c800f076a31b40a1401f83ca012a000c005039a002c27b800d000201840538ea2800300140e6800b09ee00040118b6e80030014005812b003e00b412d841b039a13dc011800505420a8c0e6800b025608ac25781570002) (ReplayFast.packedGroup 3 0x70400081ad01a100060808007000a00040a180030bb6032c00785b30012002c0c1913b2576160441580268017001400780210b661da43c5871b27c90026007824b11064aec0084003800a061c00d803500623fa2000c005001600040bd815d03c2061c00d855b28ee213486f8003106200243ce800d0d6a133c019400d815e060c3a280130f3d002600280c901c600bc0e94003800205ec00581e10a9a04ca000c79d0002002401980050ad23fac94c800f0042119c0018fe880130024005817b001a06d4078804f28b50036004800b0352039405f84cf099a075c02885390a9a152c221858b08fa15742be81830002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35171 : (runProg 6 (evenMask 217) (s35171,get4 s35171 0) p35171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h92 h104 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R (R Z4912 u14 14) u78 78),Z923,Z923⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6238 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3868,Z182,Z182⟩,⟨(R u30 (R u22 Z1100 22) 30),(R (R Z5144 u14 14) u78 78),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨(R u109 Z1918 109),(R (R Z6490 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R (R Z7347 u16 16) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R (R Z4176 u14 14) u78 78),Z363,Z363⟩,⟨Z1255,Z5303,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6789,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7475 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4680,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1427,Z5764,Z1427,Z1427⟩,⟨(R u45 Z2310 45),(R Z6940 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),(R Z7649 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R Z5057 u14 14) u78 78),Z970,Z970⟩,⟨Z1754,(R Z6282 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7215,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3978 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1176 87),(R (R Z5163 u14 14) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1979,(R Z6658 u104 104),Z1979,Z1979⟩,⟨Z2771,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z396,Z4232,Z396,Z396⟩,⟨Z1307,Z5377,Z1307,Z1307⟩,⟨(R u43 Z2213 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2972 u60 60),(R Z7502 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4759 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z5838,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),Z6967,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u64 64),Z7683,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R (R Z5081 u14 14) u78 78),Z1000,Z1000⟩,⟨Z1782,Z6336,Z1782,Z1782⟩,⟨(R u113 Z2612 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4060,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1193 87),(R (R Z5182 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2018,Z6716,Z2018,Z2018⟩,⟨(R u87 Z2817 87),Z7407,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z483,Z4468,Z483,Z483⟩,⟨Z1341,Z5652,Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,Z7558,Z2999,Z2999⟩⟩,⟨⟨Z773,Z4836,Z773,Z773⟩,⟨Z1578,Z6034,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6997 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3352,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3799,Z158,Z158⟩,⟨Z1027,(R (R Z5126 u14 14) u78 78),Z1027,Z1027⟩,⟨Z1856,(R (R Z6446 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u124 Z2663 124),(R Z7325 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4142 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1219,Z5251,Z1219,Z1219⟩,⟨Z2057,(R Z6764 u16 16),Z2057,Z2057⟩,⟨Z2846,(R (R Z7433 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),Z4560,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,Z5688,Z1385,Z1385⟩,⟨(R u107 Z2270 107),(R Z6920 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7608,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z826 u78 78),Z4871,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1608,(R (R Z6098 u64 64) u128 128),Z1608,Z1608⟩,⟨(R Z2483 u104 104),Z7031,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3439,(R Z7834 u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z931 u86 86),(R (R Z4919 u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z6248 u16 16),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2520 113),(R Z7159 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z186,Z3878,Z186,Z186⟩,⟨(R u22 Z1105 22),(R (R Z5149 u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1931 109),(R Z6552 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4184 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1283,Z5347,Z1283,Z1283⟩,⟨Z2175,Z6794,Z2175,Z2175⟩,⟨(R (R Z2891 u104 104) u128 128),Z7479,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z592,Z4716,Z592,Z592⟩,⟨(R u30 Z1468 30),Z5772,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2314 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u30 Z3176 30),(R Z7667 u104 104),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R Z5063 u14 14) u78 78),Z986,Z986⟩,⟨Z1769,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1769,Z1769⟩,⟨(R u113 Z2555 113),(R Z7238 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4000,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1180 87),(R (R Z5167 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1989,(R (R (R Z6670 u64 64) u104 104) u128 128),Z1989,Z1989⟩,⟨Z2781,(R (R Z7386 u16 16) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z403 u104 104),Z4248,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u30 Z1313 30),Z5382,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2218 43),Z6824,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2978,(R Z7512 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4763 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1523 30),Z5954,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2330 45),Z6971,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3252,(R Z7706 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R (R Z5086 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u107 Z1815 107),Z6354,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z7303 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R u87 Z1197 87),(R (R Z5188 u14 14) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2043 u104 104),Z6724,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u87 Z2822 87),(R Z7413 u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z495,Z4484,Z495,Z495⟩,⟨(R (R Z1354 u92 92) u94 94),Z5658,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7572 u104 104),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z808,Z4848,Z808,Z808⟩,⟨Z1585,Z6044,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3384,(R Z7804 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z164,Z3826,Z164,Z164⟩,⟨(R Z1037 u92 92),(R (R Z5130 u14 14) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1863,(R Z6456 u92 92),Z1863,Z1863⟩,⟨(R u124 Z2668 124),(R Z7329 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z341,(R (R Z4150 u14 14) u78 78),Z341,Z341⟩,⟨(R u87 Z1232 87),Z5258,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2061,(R (R Z6769 u16 16) u92 92),Z2061,Z2061⟩,⟨Z2853,(R (R Z7447 u92 92) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z545 107),Z4576,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1409 u92 92),Z5710,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6926 u16 16) u104 104),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u45 Z3108 45),(R Z7618 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4879,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1612 87),Z6116,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2496 49),(R Z7056 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3464,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4940,Z936,Z936⟩,⟨Z1678,(R Z6264 u16 16),Z1678,Z1678⟩,⟨(R u49 Z2525 49),(R Z7175 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (R Z5153 u14 14) u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1955,(R Z6606 u104 104),Z1955,Z1955⟩,⟨Z2734,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z381,Z4204,Z381,Z381⟩,⟨Z1292,Z5358,Z1292,Z1292⟩,⟨Z2195,(R (R Z6805 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u113 Z2924 113),Z7484,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z613,Z4740,Z613,Z613⟩,⟨Z1506,Z5784,Z1506,Z1506⟩,⟨(R u109 Z2318 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3205 u128 128),(R Z7673 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R (R Z5069 u14 14) u78 78),Z992,Z992⟩,⟨Z1773,Z6300,Z1773,Z1773⟩,⟨Z2575,(R Z7255 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z247,Z4016,Z247,Z247⟩,⟨(R u87 Z1184 87),(R (R Z5172 u14 14) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1993 u104 104),(R (R Z6688 u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2785 u86 86),(R Z7392 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u1 Z414 1),Z4280,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1319 30),Z5402,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2224 43),(R Z6844 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2984 124),(R Z7540 u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4782,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5976,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u45 Z2335 45),(R Z6976 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3262 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R (R Z5117 u14 14) u78 78),Z1008,Z1008⟩,⟨(R u107 Z1828 107),Z6386,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2649 u60 60),(R Z7308 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z321 u23 23),Z4108,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1201,Z5196,Z1201,Z1201⟩,⟨Z2048,(R (R Z6730 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u87 Z2831 87),Z7420,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z505,Z4516,Z505,Z505⟩,⟨(R (R Z1359 u92 92) u94 94),Z5665,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2241 107),(R Z6901 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),Z7576,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z812,Z4854,Z812,Z812⟩,⟨(R u87 Z1600 87),Z6058,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2435,(R (R Z7021 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3395,(R (R Z7816 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z174,Z3832,Z174,Z174⟩,⟨(R Z1041 u92 92),(R (R Z5136 u14 14) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1884 u104 104),(R Z6470 u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u124 Z2672 124),(R Z7335 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4160 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1236 87),Z5267,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2065,(R Z6776 u16 16),Z2065,Z2065⟩,⟨(R Z2862 u64 64),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4596,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1414,Z5733,Z1414,Z1414⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6930 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u45 Z3121 45),(R (R Z7626 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4897,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1616 87),Z6156,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2508 113),(R Z7076 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R (R Z7845 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z4992,Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6272 u16 16) u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z7191,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3902 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R Z5158 u14 14) u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1965,(R Z6630 u104 104),Z1965,Z1965⟩,⟨(R u22 Z2754 22),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z387,Z4214,Z387,Z387⟩,⟨Z1302,Z5373,Z1302,Z1302⟩,⟨Z2204,(R Z6812 u104 104),Z2204,Z2204⟩,⟨Z2942,Z7489,Z2942,Z2942⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4755 u14 14) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1513 u94 94),Z5807,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),Z6963,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3209 u94 94),Z7678,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R (R Z5077 u14 14) u78 78),Z996,Z996⟩,⟨Z1778,Z6320,Z1778,Z1778⟩,⟨(R u113 Z2602 113),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z4044,Z277,Z277⟩,⟨(R u87 Z1188 87),(R (R Z5177 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2006,(R (R Z6700 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2801,Z7399,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z449 65),Z4308,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1324 30),Z5620,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2228 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2988 124),(R Z7553 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z750,Z4790,Z750,Z750⟩,⟨Z1572,Z6014,Z1572,Z1572⟩,⟨(R u109 Z2358 109),Z6980,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R (R Z7756 u92 92) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,(R (R Z5121 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1840,Z6420,Z1840,Z1840⟩,⟨(R u124 Z2659 124),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z330,(R (R Z4126 u14 14) u78 78),Z330,Z330⟩,⟨(R u22 Z1215 22),Z5207,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2053,Z6735,Z2053,Z2053⟩,⟨Z2840,Z7427,Z2840,Z2840⟩⟩,⟨⟨Z509,Z4540,Z509,Z509⟩,⟨Z1365,Z5670,Z1365,Z1365⟩,⟨(R u43 Z2247 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3080 124),(R Z7592 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z822,Z4859,Z822,Z822⟩,⟨Z1604,(R Z6078 u104 104),Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7025 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3433,Z7823,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z178,Z3848,Z178,Z178⟩,⟨(R Z1093 u86 86),(R (R Z5140 u14 14) u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1888 u104 104),Z6478,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2681,(R Z7339 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z356,(R (R Z4167 u14 14) u78 78),Z356,Z356⟩,⟨Z1246,Z5273,Z1246,Z1246⟩,⟨Z2069,Z6781,Z2069,Z2069⟩,⟨Z2867,(R Z7468 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z559,Z4624,Z559,Z559⟩,⟨Z1419,Z5746,Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z6934,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3141 109),(R (R Z7642 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z883,(R (R Z4908 u14 14) u78 78),Z883,Z883⟩,⟨Z1625,(R Z6172 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z7095,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R (R Z4915 u14 14) u78 78),Z924,Z924⟩,⟨Z1659,(R Z6240 u16 16),Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R Z7129 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3873,Z183,Z183⟩,⟨(R u22 Z1101 22),(R (R Z5146 u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1924 109),(R (R Z6492 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R Z7349 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,(R (R Z4181 u14 14) u78 78),Z365,Z365⟩,⟨Z1276,Z5306,Z1276,Z1276⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6790,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),(R Z7476 u104 104),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4692,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,Z5766,Z1430,Z1430⟩,⟨(R u45 Z2311 45),Z6941,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z35,Z3653,Z35,Z35⟩,⟨Z971,(R (R Z5060 u14 14) u78 78),Z971,Z971⟩,⟨Z1755,(R Z6284 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7223,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3980 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1177 87),(R (R Z5164 u14 14) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1986,(R Z6660 u104 104),Z1986,Z1986⟩,⟨Z2772,(R (R Z7383 u16 16) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z400,Z4236,Z400,Z400⟩,⟨(R u30 Z1308 30),Z5378,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2214 43),(R Z6819 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2973 124),(R Z7506 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4760 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,Z5843,Z1518,Z1518⟩,⟨(R u109 Z2327 109),Z6968,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3235 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R (R Z5082 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1784,Z6340,Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z7300 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4076,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1194 87),(R (R Z5183 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2020,Z6718,Z2020,Z2020⟩,⟨Z2818,Z7408,Z2818,Z2818⟩⟩,⟨⟨(R Z484 u14 14),Z4472,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1342,Z5653,Z1342,Z1342⟩,⟨(R u107 Z2234 107),Z6874,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3011 43),(R (R Z7563 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z774,Z4839,Z774,Z774⟩,⟨Z1579,(R Z6038 u16 16),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,(R Z7797 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3800,Z159,Z159⟩,⟨Z1028,(R (R Z5127 u14 14) u78 78),Z1028,Z1028⟩,⟨Z1858,(R (R Z6448 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2664,(R (R Z7326 u16 16) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z335,(R (R Z4144 u14 14) u78 78),Z335,Z335⟩,⟨Z1220,Z5253,Z1220,Z1220⟩,⟨Z2058,(R Z6765 u16 16),Z2058,Z2058⟩,⟨Z2847,(R Z7434 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z522 43),Z4564,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1386,Z5692,Z1386,Z1386⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6922 u16 16) u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7612 u104 104),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z827 u78 78),Z4872,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u87 Z1609 87),(R (R Z6100 u64 64) u128 128),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2484 u128 128),Z7032,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3460,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z932 u86 86),(R (R Z4920 u14 14) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z6252 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2521 113),(R Z7160 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z187,Z3880,Z187,Z187⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R Z5150 u14 14) u78 78),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R u109 Z1936 109),(R Z6554 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4186 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1284,Z5351,Z1284,Z1284⟩,⟨Z2176,Z6801,Z2176,Z2176⟩,⟨(R (R Z2892 u104 104) u128 128),Z7480,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z602,Z4720,Z602,Z602⟩,⟨(R u30 Z1471 30),Z5773,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2315 109),Z6946,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3179 u64 64),Z7668,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R (R Z5064 u14 14) u78 78),Z989,Z989⟩,⟨Z1770,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z7246,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4004,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1181 87),(R (R Z5168 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1990 u104 104),(R (R (R Z6672 u64 64) u104 104) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2782 u86 86),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R Z404 u104 104),Z4252,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u30 Z1314 30),Z5383,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2221 43),Z6825,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2979,(R (R Z7525 u92 92) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4764 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 (R u22 Z1524 22) 30),Z5956,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u45 Z2331 45),(R Z6972 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3258 u128 128),(R Z7712 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R (R Z5087 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u107 Z1818 107),Z6356,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R Z7305 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z309,Z4092,Z309,Z309⟩,⟨(R u87 Z1198 87),(R (R Z5189 u14 14) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2044 u104 104),(R Z6725 u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u87 Z2823 87),(R Z7417 u104 104),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z499,Z4496,Z499,Z499⟩,⟨(R (R Z1355 u92 92) u94 94),Z5659,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),(R Z6885 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7573,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z809,Z4849,Z809,Z809⟩,⟨Z1588,Z6046,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7016 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3388,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z165,Z3829,Z165,Z165⟩,⟨Z1038,(R (R Z5131 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1866,Z6462,Z1866,Z1866⟩,⟨(R u124 Z2669 124),(R Z7330 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4152 u14 14) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1233 87),Z5261,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2062,(R Z6772 u16 16),Z2062,Z2062⟩,⟨Z2856,(R Z7448 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z547 107),Z4584,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),Z5712,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2275 107),(R Z6927 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3115 45),(R Z7619 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4884,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1613 87),Z6120,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),(R (R Z7062 u16 16) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z957 u23 23),Z4941,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6266 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7176 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3884,Z191,Z191⟩,⟨(R u30 (R u22 Z1110 22) 30),(R (R Z5155 u14 14) u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1956,(R Z6608 u104 104),Z1956,Z1956⟩,⟨Z2748,(R (R Z7371 u16 16) u104 104),Z2748,Z2748⟩⟩,⟨⟨Z382,Z4206,Z382,Z382⟩,⟨Z1293,Z5363,Z1293,Z1293⟩,⟨Z2201,Z6806,Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z614 u92 92),Z4741,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1507,Z5789,Z1507,Z1507⟩,⟨(R u109 Z2319 109),Z6959,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7674 u104 104),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z5071 u14 14) u78 78),Z993,Z993⟩,⟨Z1774,Z6302,Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z251,Z4020,Z251,Z251⟩,⟨(R u87 Z1185 87),(R (R Z5173 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1994,Z6690,Z1994,Z1994⟩,⟨(R Z2786 u86 86),(R Z7393 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),Z4284,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1320 30),Z5596,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2225 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2985 124),(R Z7546 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4787,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1532 30),Z5984,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2337 45),Z6977,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,(R (R Z7742 u92 92) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1009,(R (R Z5118 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u107 Z1830 107),Z6392,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2650 u60 60),(R (R Z7310 u16 16) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z323 u23 23),Z4116,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u22 Z1212 22),Z5198,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2050,(R Z6732 u16 16),Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R (R Z7422 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z506 u78 78),Z4520,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z6904,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),(R (R Z7577 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z813,Z4855,Z813,Z813⟩,⟨Z1601,(R Z6062 u92 92),Z1601,Z1601⟩,⟨(R Z2456 u64 64),(R Z7022 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3399,(R Z7819 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z3842,Z175,Z175⟩,⟨Z1042,(R (R Z5137 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1885 u104 104),(R Z6472 u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2673,(R Z7336 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z348,(R (R Z4164 u14 14) u78 78),Z348,Z348⟩,⟨(R u87 Z1237 87),Z5269,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2066,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2066,Z2066⟩,⟨(R Z2864 u64 64),(R Z7462 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4604,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1415,Z5734,Z1415,Z1415⟩,⟨(R u45 Z2299 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3134 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4903,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,Z6160,Z1617,Z1617⟩,⟨(R u113 Z2509 113),Z7077,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,(R (R Z7847 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z967 87),Z5003,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1731,(R Z6274 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z7192 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3910,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1114 22),(R (R Z5159 u14 14) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1967,(R Z6632 u104 104),Z1967,Z1967⟩,⟨Z2762,(R (R Z7377 u16 16) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z390,Z4216,Z390,Z390⟩,⟨Z1304,Z5374,Z1304,Z1304⟩,⟨Z2205,Z6813,Z2205,Z2205⟩,⟨Z2946,Z7496,Z2946,Z2946⟩⟩,⟨⟨Z618,(R (R Z4756 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1514 u94 94),Z5818,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),Z6964,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7679,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R (R Z5078 u14 14) u78 78),Z997,Z997⟩,⟨Z1779,(R Z6328 u104 104),Z1779,Z1779⟩,⟨(R u113 Z2603 113),(R Z7293 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z286,Z4048,Z286,Z286⟩,⟨(R u87 Z1189 87),(R (R Z5178 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2012,(R (R Z6706 u64 64) u128 128),Z2012,Z2012⟩,⟨Z2804,(R Z7401 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z455,Z4312,Z455,Z455⟩,⟨(R u30 Z1325 30),Z5630,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2229 107),(R Z6869 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2990,(R Z7554 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z752,Z4829,Z752,Z752⟩,⟨Z1573,Z6020,Z1573,Z1573⟩,⟨(R u109 Z2360 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨Z1021,(R (R Z5122 u14 14) u78 78),Z1021,Z1021⟩,⟨Z1849,(R Z6428 u104 104),Z1849,Z1849⟩,⟨Z2660,(R Z7320 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z331,(R (R Z4128 u14 14) u78 78),Z331,Z331⟩,⟨(R u22 Z1216 22),Z5245,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2054,Z6743,Z2054,Z2054⟩,⟨Z2841,(R Z7428 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),Z4548,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1371,Z5671,Z1371,Z1371⟩,⟨(R u43 Z2249 43),(R Z6917 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7593 u92 92),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z823,Z4861,Z823,Z823⟩,⟨Z1605,Z6086,Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7026 u64 64) u104 104) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3434,(R (R Z7826 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,⟨(R u30 (R u22 Z1097 22) 30),(R (R Z5141 u14 14) u78 78),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R Z1889 u104 104),Z6480,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2682 49),(R Z7340 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,(R (R Z4168 u14 14) u78 78),Z357,Z357⟩,⟨Z1247,Z5276,Z1247,Z1247⟩,⟨Z2072,(R Z6783 u92 92),Z2072,Z2072⟩,⟨Z2870,Z7469,Z2870,Z2870⟩⟩,⟨⟨Z565,Z4636,Z565,Z565⟩,⟨Z1421,Z5749,Z1421,Z1421⟩,⟨(R u45 Z2307 45),(R Z6936 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3143 109),(R (R Z7646 u92 92) u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4909 u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u30 Z1626 30),Z6218,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2513 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,(R (R Z4916 u14 14) u78 78),Z929,Z929⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z6244 u16 16),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2518 113),(R Z7152 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R u30 (R u22 Z1103 22) 30),(R (R Z5147 u14 14) u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R u109 Z1925 109),Z6518,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,(R (R Z4182 u14 14) u78 78),Z366,Z366⟩,⟨Z1278,Z5340,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2889 u104 104),(R Z7477 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z590 u16 16),Z4696,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1435 u60 60),Z5767,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2312 45),Z6942,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3153,Z7663,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z979 87),(R (R Z5061 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1756,(R Z6286 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7234,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1178 87),(R (R Z5165 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1987,(R Z6662 u104 104),Z1987,Z1987⟩,⟨Z2774,(R (R Z7384 u16 16) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z401 u104 104),Z4240,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1309,Z5380,Z1309,Z1309⟩,⟨(R u43 Z2216 43),Z6822,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2975 124),Z7507,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4761 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1520 30),Z5845,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2328 109),Z6969,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3236 u64 64),(R (R Z7686 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z1002,(R (R Z5083 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R (R Z6346 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R (R Z7301 u16 16) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4080,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1195 87),(R (R Z5185 u14 14) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2021,Z6719,Z2021,Z2021⟩,⟨(R u87 Z2820 87),(R (R Z7410 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z488,Z4476,Z488,Z488⟩,⟨Z1343,Z5654,Z1343,Z1343⟩,⟨(R u107 Z2235 107),Z6875,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R Z7568 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z775,Z4844,Z775,Z775⟩,⟨Z1582,(R Z6040 u16 16),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7010 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,(R (R Z7802 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3823,Z160,Z160⟩,⟨Z1031,(R (R Z5128 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1859,Z6450,Z1859,Z1859⟩,⟨(R u124 Z2665 124),(R Z7327 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4146 u14 14) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1221,Z5254,Z1221,Z1221⟩,⟨Z2059,(R Z6766 u16 16),Z2059,Z2059⟩,⟨Z2850,Z7442,Z2850,Z2850⟩⟩,⟨⟨(R u43 Z531 43),Z4568,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),Z5698,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6924 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7613,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨Z828,Z4876,Z828,Z828⟩,⟨Z1610,(R Z6108 u16 16),Z1610,Z1610⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3462,(R Z7837 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4927,Z933,Z933⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z6254 u16 16) u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R u22 Z1107 22),(R (R Z5151 u14 14) u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1939,(R Z6560 u92 92),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4188 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1286,Z5353,Z1286,Z1286⟩,⟨Z2177,Z6802,Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z604,Z4732,Z604,Z604⟩,⟨Z1492,Z5778,Z1492,Z1492⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3189,Z7669,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R (R Z5067 u14 14) u78 78),Z990,Z990⟩,⟨Z1771,Z6296,Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1182 87),(R (R Z5170 u14 14) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1991 u104 104),Z6674,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2783 u86 86),(R Z7388 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z405 u104 104),Z4268,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1316,Z5385,Z1316,Z1316⟩,⟨(R u43 Z2222 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2982,(R Z7526 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4766 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1526 30),(R Z5966 u16 16),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2332 45),Z6974,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7722 u64 64) u104 104) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,(R (R Z5115 u14 14) u78 78),Z1006,Z1006⟩,⟨(R u107 Z1819 107),(R Z6364 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z315,Z4100,Z315,Z315⟩,⟨(R u87 Z1199 87),(R (R Z5192 u14 14) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2046 u104 104),Z6726,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u87 Z2828 87),Z7418,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z500,Z4508,Z500,Z500⟩,⟨(R (R Z1356 u92 92) u94 94),Z5662,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),(R Z6895 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7574,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z810,Z4850,Z810,Z810⟩,⟨Z1591,Z6054,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7017,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3390,(R (R Z7811 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,⟨(R Z1039 u92 92),(R (R Z5132 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1877,Z6464,Z1877,Z1877⟩,⟨Z2670,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4154 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1234 87),Z5263,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2063,(R (R Z6773 u16 16) u104 104),Z2063,Z2063⟩,⟨Z2859,(R Z7449 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z548 107),Z4588,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1411 u92 92),Z5713,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6928 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3117 45),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4885,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,Z6124,Z1614,Z1614⟩,⟨(R u113 Z2506 113),(R Z7065 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z958 u23 23),Z4942,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6268 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7184 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z3885,Z192,Z192⟩,⟨(R u22 Z1111 22),(R (R Z5156 u14 14) u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1962,Z6616,Z1962,Z1962⟩,⟨(R u22 Z2749 22),(R Z7373 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z384,Z4208,Z384,Z384⟩,⟨Z1299,Z5364,Z1299,Z1299⟩,⟨Z2202,(R Z6808 u92 92),Z2202,Z2202⟩,⟨(R u113 Z2934 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4751 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1509,Z5791,Z1509,Z1509⟩,⟨(R u109 Z2320 109),Z6960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7675 u104 104),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R (R Z5075 u14 14) u78 78),Z994,Z994⟩,⟨Z1775,Z6304,Z1775,Z1775⟩,⟨(R u49 Z2579 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4032,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1186 87),(R (R Z5174 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1995 u104 104),Z6694,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2787,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z4292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1322,Z5610,Z1322,Z1322⟩,⟨(R u107 Z2226 107),Z6856,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2986 124),(R (R Z7551 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4788,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R Z5992 u92 92),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u109 Z2356 109),Z6978,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R (R Z5119 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1833,(R (R Z6400 u64 64) u128 128),Z1833,Z1833⟩,⟨Z2651,(R (R Z7314 u16 16) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,⟨(R u22 Z1213 22),Z5199,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2051,Z6733,Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R Z7424 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z507 u78 78),Z4524,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1361,Z5667,Z1361,Z1361⟩,⟨(R u43 Z2244 43),Z6905,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),(R Z7590 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z820,Z4857,Z820,Z820⟩,⟨Z1602,Z6072,Z1602,Z1602⟩,⟨(R Z2457 u16 16),(R Z7023 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3412,(R Z7821 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z176,Z3843,Z176,Z176⟩,⟨(R u87 Z1082 87),(R (R Z5138 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1886 u104 104),Z6474,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u124 Z2674 124),(R (R Z7337 u16 16) u104 104),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z353,(R (R Z4165 u14 14) u78 78),Z353,Z353⟩,⟨Z1244,Z5270,Z1244,Z1244⟩,⟨Z2067,Z6779,Z2067,Z2067⟩,⟨(R Z2865 u64 64),Z7464,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4616,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1416,Z5737,Z1416,Z1416⟩,⟨(R u45 Z2300 45),Z6932,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3137 109),(R (R Z7631 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4904 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1618 87),(R (R Z6168 u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,(R (R Z7850 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z968 87),Z5012,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1742,(R Z6278 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z7200,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3966,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (R Z5160 u14 14) u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1975,Z6638,Z1975,Z1975⟩,⟨Z2763,(R Z7379 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z391,Z4220,Z391,Z391⟩,⟨Z1305,Z5375,Z1305,Z1305⟩,⟨Z2206,Z6814,Z2206,Z2206⟩,⟨Z2965,Z7497,Z2965,Z2965⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4757 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1515 u94 94),Z5819,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6965 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R (R Z7681 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,(R (R Z5079 u14 14) u78 78),Z998,Z998⟩,⟨Z1780,Z6332,Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z7294 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4050 u14 14) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1190 87),(R (R Z5179 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2015,(R (R Z6708 u64 64) u128 128),Z2015,Z2015⟩,⟨(R Z2810 u23 23),(R Z7405 u104 104),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨(R u30 Z1326 30),Z5633,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2230 107),(R Z6870 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2991,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z758,Z4831,Z758,Z758⟩,⟨Z1575,(R (R Z6028 u64 64) u128 128),Z1575,Z1575⟩,⟨(R u109 Z2361 109),(R (R Z6995 u92 92) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1022,(R (R Z5123 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1850,Z6434,Z1850,Z1850⟩,⟨Z2661,(R Z7321 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4138 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u22 Z1217 22),Z5247,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2055,(R (R Z6747 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2843,Z7429,Z2843,Z2843⟩⟩,⟨⟨(R Z511 u78 78),Z4552,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1383,Z5678,Z1383,Z1383⟩,⟨(R u43 Z2251 43),(R Z6918 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7594 u92 92),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z824 u78 78),Z4863,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1606 87),Z6088,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2474,Z7027,Z2474,Z2474⟩,⟨Z3436,(R (R Z7829 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,⟨(R u22 Z1098 22),(R (R Z5142 u14 14) u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1890,Z6482,Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7341 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,(R (R Z4172 u14 14) u78 78),Z359,Z359⟩,⟨(R Z1253 u86 86),Z5293,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6786,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R (R Z7473 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z579,Z4644,Z579,Z579⟩,⟨Z1424,Z5754,Z1424,Z1424⟩,⟨(R u45 Z2308 45),Z6938,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3145 109),(R Z7647 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z4910 u14 14) u78 78),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u30 Z1627 30),(R Z6234 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2514 113),(R Z7112 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z930 u86 86),(R (R Z4917 u14 14) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z6246 u16 16),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2519 113),(R Z7158 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R u30 (R u22 Z1104 22) 30),(R (R Z5148 u14 14) u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u109 Z1930 109),(R Z6540 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,(R (R Z4183 u14 14) u78 78),Z372,Z372⟩,⟨Z1281,Z5345,Z1281,Z1281⟩,⟨Z2155,Z6793,Z2155,Z2155⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R (R Z7478 u64 64) u104 104) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4708,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1466,Z5769,Z1466,Z1466⟩,⟨(R u109 Z2313 109),Z6943,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R (R Z7666 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z980 87),(R (R Z5062 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1768,(R Z6288 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3988,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1179 87),(R (R Z5166 u14 14) u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1988,(R Z6664 u104 104),Z1988,Z1988⟩,⟨Z2777,(R (R Z7385 u16 16) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z402 u104 104),Z4246,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u30 Z1312 30),Z5381,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2217 43),(R Z6823 u104 104),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2976 124),(R (R Z7511 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4762 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5846,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨Z2329,(R (R Z6970 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3237,(R (R Z7687 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,(R (R Z5084 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u43 Z1802 43),(R (R Z6348 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),(R Z7302 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4084,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1196 87),(R (R Z5186 u14 14) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2022,(R Z6721 u92 92),Z2022,Z2022⟩,⟨Z2821,Z7411,Z2821,Z2821⟩⟩,⟨⟨Z489,Z4480,Z489,Z489⟩,⟨Z1353,Z5656,Z1353,Z1353⟩,⟨(R u107 Z2236 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7571,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z776,Z4847,Z776,Z776⟩,⟨Z1584,Z6042,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7012,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3375,(R Z7803 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,⟨(R Z1036 u92 92),(R (R Z5129 u14 14) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1862,(R Z6454 u92 92),Z1862,Z1862⟩,⟨Z2667,(R Z7328 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4148 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1226 u23 23),Z5257,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2060,(R Z6767 u16 16),Z2060,Z2060⟩,⟨Z2852,(R (R Z7443 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),Z4572,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1408 u92 92),Z5701,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2273 107),(R Z6925 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3105,(R (R Z7617 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z829 u78 78),Z4878,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1611,Z6112,Z1611,Z1611⟩,⟨(R u49 Z2490 49),(R Z7055 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,(R Z7838 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z934 u86 86),Z4939,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z6256 u16 16) u92 92),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3882,Z189,Z189⟩,⟨(R u22 Z1108 22),(R (R Z5152 u14 14) u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1943,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1943,Z1943⟩,⟨Z2731,(R (R Z7360 u16 16) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z380,Z4192,Z380,Z380⟩,⟨Z1287,Z5356,Z1287,Z1287⟩,⟨Z2178,Z6803,Z2178,Z2178⟩,⟨(R u113 Z2921 113),Z7483,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4733 u14 14) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1503,Z5782,Z1503,Z1503⟩,⟨(R u109 Z2317 109),(R Z6953 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,(R (R Z7672 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R (R Z5068 u14 14) u78 78),Z991,Z991⟩,⟨Z1772,Z6298,Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R (R Z7251 u92 92) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨(R u87 Z1183 87),(R (R Z5171 u14 14) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1992 u104 104),Z6680,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R Z2784 u86 86),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z406,Z4276,Z406,Z406⟩,⟨(R u30 Z1318 30),Z5388,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2223 43),(R Z6843 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2983 124),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z724,(R (R Z4767 u14 14) u78 78),Z724,Z724⟩,⟨(R u30 (R u22 Z1528 22) 30),Z5972,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u45 Z2334 45),Z6975,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3261 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1007,(R (R Z5116 u14 14) u78 78),Z1007,Z1007⟩,⟨(R u107 Z1827 107),Z6384,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,(R Z7307 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z318,Z4104,Z318,Z318⟩,⟨(R u87 Z1200 87),Z5195,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2047 u104 104),Z6727,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u87 Z2829 87),Z7419,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z501,Z4512,Z501,Z501⟩,⟨(R Z1358 u94 94),Z5664,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2240 107),Z6897,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),Z7575,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z811,Z4852,Z811,Z811⟩,⟨Z1599,Z6056,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7018,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3392,(R (R Z7814 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z173,Z3831,Z173,Z173⟩,⟨(R Z1040 u92 92),(R (R Z5134 u14 14) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1879,Z6466,Z1879,Z1879⟩,⟨(R u124 Z2671 124),(R (R Z7333 u16 16) u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4156 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1235 87),Z5264,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2064,(R Z6775 u16 16),Z2064,Z2064⟩,⟨(R Z2861 u64 64),(R Z7451 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4592,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,Z5716,Z1412,Z1412⟩,⟨(R u107 Z2277 107),(R Z6929 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3119 45),Z7623,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4894,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1615 87),(R Z6132 u92 92),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2507 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,Z7843,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u23 23),Z4989,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6270 u16 16) u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3886,Z193,Z193⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (R Z5157 u14 14) u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1964,(R (R Z6628 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u22 Z2750 22),(R Z7374 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z385,Z4212,Z385,Z385⟩,⟨Z1301,Z5372,Z1301,Z1301⟩,⟨Z2203,Z6811,Z2203,Z2203⟩,⟨(R u113 Z2937 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4752 u14 14) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1510,Z5792,Z1510,Z1510⟩,⟨(R u109 Z2321 109),(R Z6961 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7677 u64 64) u104 104) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R (R Z5076 u14 14) u78 78),Z995,Z995⟩,⟨Z1776,(R Z6312 u92 92),Z1776,Z1776⟩,⟨(R u49 Z2588 49),(R Z7279 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z269 u14 14),Z4036,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1187 87),(R (R Z5176 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2002,(R (R Z6698 u64 64) u128 128),Z2002,Z2002⟩,⟨Z2795,Z7398,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z440 65),Z4300,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5618,Z1323,Z1323⟩,⟨(R u107 Z2227 107),Z6865,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2987 124),(R Z7552 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4789,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 (R u22 Z1537 22) 30),Z6012,(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u109 Z2357 109),Z6979,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R (R Z7755 u92 92) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R (R Z5120 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1837,Z6404,Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R Z7316 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4124 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u22 Z1214 22),Z5201,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2052,Z6734,Z2052,Z2052⟩,⟨Z2834,Z7426,Z2834,Z2834⟩⟩,⟨⟨(R Z508 u78 78),Z4532,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1362,Z5668,Z1362,Z1362⟩,⟨(R u43 Z2246 43),Z6913,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R (R Z7591 u92 92) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z821,Z4858,Z821,Z821⟩,⟨(R u87 Z1603 87),Z6074,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7024 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3432,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z177,Z3847,Z177,Z177⟩,⟨(R u87 Z1083 87),(R (R Z5139 u14 14) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,Z6476,Z1887,Z1887⟩,⟨Z2677,(R Z7338 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z354,(R (R Z4166 u14 14) u78 78),Z354,Z354⟩,⟨Z1245,Z5272,Z1245,Z1245⟩,⟨Z2068,Z6780,Z2068,Z2068⟩,⟨(R Z2866 u64 64),(R (R Z7467 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4620,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,Z5743,Z1418,Z1418⟩,⟨(R u45 Z2301 45),Z6933,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3139 109),(R Z7633 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4905 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1621,(R Z6170 u16 16),Z1621,Z1621⟩,⟨(R u113 Z2511 113),Z7087,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z969 87),Z5023,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1743,(R Z6280 u16 16),Z1743,Z1743⟩,⟨(R u113 Z2550 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3976,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1175 87),(R (R Z5161 u14 14) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1976,(R (R Z6650 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2768,(R Z7380 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z393,Z4224,Z393,Z393⟩,⟨Z1306,Z5376,Z1306,Z1306⟩,⟨(R u43 Z2212 43),Z6815,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2968 u60 60),(R (R Z7500 u64 64) u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4758 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1516 u94 94),Z5828,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),Z6966,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),Z7682,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R (R Z5080 u14 14) u78 78),Z999,Z999⟩,⟨Z1781,Z6334,Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R Z7295 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4052 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1192 87),(R (R Z5181 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2017,(R Z6715 u16 16),Z2017,Z2017⟩,⟨Z2815,Z7406,Z2815,Z2815⟩⟩,⟨⟨Z475,Z4432,Z475,Z475⟩,⟨Z1327,Z5636,Z1327,Z1327⟩,⟨(R u107 Z2232 107),(R Z6871 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2997,Z7557,Z2997,Z2997⟩⟩,⟨⟨Z772,Z4833,Z772,Z772⟩,⟨Z1576,Z6032,Z1576,Z1576⟩,⟨(R u109 Z2363 109),(R Z6996 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,(R Z7764 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z156,Z3794,Z156,Z156⟩,⟨Z1025,(R (R Z5125 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1853,Z6440,Z1853,Z1853⟩,⟨(R u124 Z2662 124),(R (R Z7322 u16 16) u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z333,(R (R Z4140 u14 14) u78 78),Z333,Z333⟩,⟨Z1218,Z5248,Z1218,Z1218⟩,⟨Z2056,(R Z6754 u92 92),Z2056,Z2056⟩,⟨Z2844,Z7430,Z2844,Z2844⟩⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨Z1384,Z5685,Z1384,Z1384⟩,⟨(R u107 Z2269 107),(R Z6919 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R (R Z7596 u64 64) u92 92) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z825 u78 78),Z4868,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1607 87),Z6094,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3437,(R Z7833 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,⟨(R u22 Z1099 22),(R (R Z5143 u14 14) u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u45 Z1892 45),Z6484,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,(R (R Z4174 u14 14) u78 78),Z360,Z360⟩,⟨Z1254,Z5297,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6788,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,(R Z7474 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R Z586 u16 16),Z4648,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,Z5756,Z1425,Z1425⟩,⟨(R u45 Z2309 45),Z6939,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3147 109),(R Z7648 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z907,(R (R Z4911 u14 14) u78 78),Z907,Z907⟩,⟨(R u30 Z1636 30),(R Z6236 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2515 113),Z7114,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35171 ok35171)
